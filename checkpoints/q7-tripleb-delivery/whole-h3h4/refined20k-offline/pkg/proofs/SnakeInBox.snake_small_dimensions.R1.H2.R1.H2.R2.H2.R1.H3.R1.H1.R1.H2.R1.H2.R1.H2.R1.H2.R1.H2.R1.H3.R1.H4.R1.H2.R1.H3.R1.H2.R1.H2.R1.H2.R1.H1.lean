import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca29451825) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f478881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1131c7)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x20220438841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1131a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x85)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb956b236)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d44c839)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1bd)) (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x13a26c4681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x11218d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5702e)) (.fork (leaf 0x14227c4d81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f44087d)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1111e3)) (.fork (leaf 0x19226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394718a5)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131ed)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca1a432845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023e478881)) (.fork (leaf 0x10f19b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1151df)) (.fork (leaf 0x12622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x10aa13) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b44682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba56d236)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10f195) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x19224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1171b9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb8569236)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11518d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3182b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846c8a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722844c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x10b133) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3344e88d)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe15c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de33c5788f)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b43582d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219422825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f470881)) (.fork (leaf 0x10d19b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0xce19431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1121df)) (.fork (leaf 0x20220430841) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x13625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb9d6c236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc35863)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1111d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161bd)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239454869)) (.fork (leaf 0x11318d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x14624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x10218428821) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da3946686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc4087f)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1a432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x79072)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5589b)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45582b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43b869) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa324628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x114195) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10d1e3)) (.fork (leaf 0x15226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x1111a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x110197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1181d9)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf616c2981b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x17a2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1131e9)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1161a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101c7)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b45588d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3345688d)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8a1d4c34907510f5656d8a970fc90f4e14487b10df61bd21e8c18709d50f3657387b1150629921e5c41d0832099a1dec1fb15b10eee47c88f304d10eae4b583aa875b26bc4d38af283db07b44a583ab92de09a21d4c34104c50e9e09c813b04cd0e8e489891704c90e864768ade83db2b844a381ed12950e761df83bb04c50e66235807f01f50e4e1c3838d04cd0dee7af8f6e85e70bcc6e6437785e6372a1bac2f31b910dce1798dc686e30bcc6e242b98572338a1b7c2b919c10da615c8cde86cf0ae466e43658572336a0c5c18b19a90d860c58cd28697062c668433f8316333a19ec18b19990b261648cb6866f0b2465a4335859232ca199c2c919610cc61648cae865f002c653432d85ca3152195c2e518a50ca61728c50864f0b94627432582ee30ca16ec2dd18450c8e16e8c2085bf0b7c60a42e785be304a168cc0505ce0b445fb432185ce2fca188cad511390c2e56a871c86132b44386430795a219ca182cad10c450c0e4468ae285ff027c246812a85fb2b643be8b830ef50bee1e2826285ef2b7c2ac831d06f10bd61368667123a196a179cdc10002370a171c1f715b10b6e56f804d070200b409742d98256007c09842d395ba0dac0148372859f0ecc20c830d08210b2665582891959062e6648ccb0313062438d818b15b506260c48ad8857732e45978cba8573335c1478cd88233326464b8b2718dd04260848c828017002c6498c830572002c16b82e5192604646228c5518ce002c17281771926046464a8c7b18fa31bc6318c5305e6310a15ccc59164a316a08ccc8318762c7461e400b85ea04641728c5705ae31241718c3905ba30a416482bb059e0b4c16c82b900163db47b58bb88017002c5e342b985722f5216cc2d917bd0b4e1698bec859f0b3c5fe42bb85763032164c2db1835046617282d702ee0b7416f8c6b18da316462d8c55188a311c61d8c351846305408c82d105922fd45fb8bf117ca06345f14119980a04645ff42f585ca0b5c0bb8c7f190231bc1778c6718aa311c179cc3318562c5461642ef98de31645918c5a85cf0b9c5f0826b17c50b9e1648be485cb312c1458c4c85af05dc1718c3682ef0b9417382d705a20b246038c0918022fd45fb8bf117ca05dc5f142e785be305a172c2dd18490b8e17182df05b63062171c2dd184d0b7e607800318210b7660e826d183d0b6e15d82d718150aee16782bb17f50b3e16982cf17d50b4e16c82d317b90b6616c82db1ed63da45db42db80162f1216cc2b917a50b5e15d82d117f10aee16782bb17d10b3e16982cf17b50b4e16982d71ed23d9c5da42d780162f0a169c2b917a10b4615d82c917cd0aee16782bb17b10b3e16782d11ece3d945d942d180162f02167c2b9179d0b2615d8bd705920b3c7b18f61175d0b3e0058bbc85930ae45e542bb85760b247b28f6317610b260058bbe85772f3415ccad31791002e5678bba801300245bd800a855300245bc800a854f00245bb800a854700245ba800a854300245b6800a800f00245a4800a800b00145818006851f001458080068517001457f80068007001457e80068003000457d80028513000457c800284db000457b800284d7000457a800284d32b545688aee84cf2b4c5678aec84cb2b4456a8aea84c72b3c5698ae884ab002c5668008849f002c56580088497002c5618008847f002c5608008847b002c55f800884772ad400542379562002a10dcaaf0015085e553800a84272a9400541f594a6002a0f9c9e9001507c6457800683df22b400341ed9156001a0f5c8a9000d07a6453800683cf21c400141e590ce002a0f1c8650015074e394800683971c9400341c98e46001a0e3c6f300050716378800283871a6c00341c18d2a001a0dfc693000d067e32c8002833b1954001419b8ca6000a0ccc6510005065e3248006832b181c00141938c0a000a0c8c6030005063e3008002831b17fc00141778bfa000a0b9c0070bf600120b8c0070bf200120b7c0070bea00120b5c0070be600120b4c0070be200120afc0030bde00020aec0030bda00020adc0030bd600020acc0030bd200020abc0030bce00020aac0030bca00020a9c0090bc6002a0a5c0090bc2002a0a4c0090bbe002a0a2c0090bba002a0a1c0090bb6002a09bc5d5001104a62e88008823f16fc004411b8b7a0022089c5bb001104462b78008821715b400440f389360022077c497001103ae199800481d30cc400240e7865e0012072c32d00090386195800481bf0ca400240dd864e001206dc32500090366191800481af0c8400240d385ce0002067c2e30001032e16f8008818f0b6c00440b585b20022059c19f000902c60ce8004815f066c00240ad83320012055c197000902a60ca8004814f064c00240a583220012051c18f0009023e0c680048103057c000407b82ba0002039c15b000101c60aa800080df02d4002406d81660012035c0b1000901a6057800480cf02b4002406581560012031c0a900090186053800480bf0294002405d81460012021c073000900b60388004805701bc002402980da0012013c06b0009009603480048047019c002402180ca001200fc063000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x5821efc3df15c10f8e1f18ae087cb0f9457043e987d22b821f3c3e715c11796147872a8bc709b403b436b86d62b72017c26b005d07f60fe8ad883430a3c0d041f983f22b6203ac00300e914c62988ae48bc30a2437a427384e62b6a13ac27515b509c61388ada85c3001c170427784ee2b6a1b6c36d15b9177e50e8ae28bbb287c57145db94422b8a2ecc8cf15b90aa61548ab28baf234c56e438387062b7a1bcc37915bd17565338ae68ba729ac57345d194c62b9a2e6ca1715c514265368ae68a0729a4573433594ca2b9a194c26d0cb50b7e281850915e1030619a80c1194232640a08c968183173419480c105be31d462e83270a76152419182e70ade0c845f78b0917e117361948c6f18e60b7c060cc590182316a2e3c81f172a208a25cc8390971170e1a6835504c517062d681870315033606880cd04c516fe1668051025516f668d87891a390fee1fd8ae28b7709ac45a863d0c1116e605f813f01f916de01682668b6b2b945af85308adf15bc601454b8a963cd22d8c54b1e650ca61948c8c8a931524617453b8a7630fa2d5c1ab035e0bea2d3cadd007a010c1b645a195b6027c166826e8b372b8444389c3128d16663ba8ad88b2f234456e459395c2117c2328add0b23221c4a7438f9c6a0e3c71b458f9ad61fdc6b6458d9d0a25c4743458991aa01022c3cadd06d6037c1b6458595b22164319877c8b071e5c1148269000a099a2bacda7059236922b8cd791af635ac6b68d5f168e355a280ce3511f638da1eac97b15e50e7e3f28ada86ff03ec59080f8865f216440e432b8d762072192c31d09e907fe0ff8ad885df25b44b48af285cb040c58380fe85af2b6c34583d485ab1b0c555862485930b5442e8ad8857705d415b81d685730dfc56f418b8aca14020bbc26b0c1104260978b1b0269041e20d841715e1035671a839f1c6d002e15d85710572062c16e8cc705920cac192800b02ee0b5c1728ca7192e32a462c82ef020e316464b80d51855041e6198c470212316464b81071875042662a8c4318a631a463d8109191d0c961928c63065e046463b432b865e04641958c7b1922002c6544571836233c215dcd051a0615c415d8cf48ae30b74661836106de0cde0d88cee85bb0cdc2b8832919220b741958c7c8ae332941948c8b1906328c64c8b29192d0ca616e8c7918ee0bbc16fc2d118bd0b76168832518c90b4619485710aea0b7416f856f05a115d62a48c308ae314ec620456f97fe0164600456d9b66001c6da456b9bda00146f745639bf6158c6fd83471bf9158e56e85631bf60d4c6fe456395be22dc6fe45559d72124475b454d8a9a2b8c7898a3b1e21153656e8f110a9a3c4a2a5cae31e6213e4797432d9e9e0aa47a840099eae00247ac432b864a31a4196853b05ae3112192c32b0a961524192454b8a76310a2a4cc2b011630b20d8cce519ce06c457245419bc20c7c6ef426f84de2b6a29fc17d040a07fa29ecad90412012c1de429f9ad60a7c6b6453b9876028461e41fb9c5e390c7228e351c6e38a45b08e1e83ef2b841d982f107d1028e56c81f7014607ea29cc317069a0ba229ac885129d14ce0a682668a5f26fc4de8af28a4f248c332865a8a4b1c7c4f388a28a433be42838efa8a3f2b8428e8ba9129914764a28ae0875f08ac57841c995b213040e48776874b0ebc1d282668a372b6442f8719098114667428e870916260c570451795ce298c5d48a6a85f70f0417d427984f22b6a12dc06f00d2096a28ac4f915c5144e20480db081d140618e84ea89ff117c56e44fd95be123427dc05306f113e6540858d15cd13de372826889d308bc118826289c320cc41b803f01f9137e0d384dd82da08140ee44db84fe05b413044d9820a00fa02dc23100ed016602d805915b1135e29b854315e11356484890f04d1134e5708887135a246c53e84ce89a3029405984f0899f251c57044cd94322b8a265c27f04ed13261378275014a131e1408266898b022407d44c392fe2614134425f84b62c4412f44c18ee62b6225fc4f5166a13ba25ec9cd13ae2bca02dc05b0c822b7a25dc3150852102a1fac93107e912e639987c1103d12de45c8264894f20e4253449b8ab2126a1fbc83907ed12d642a87b9104512ae2ac8530895320e440f44a78e5e1a9c42c8820894b2ccc0fe44a390062bca1bec37d15bd12866908d36893f35ac1428d6c893b27644d2449b863a0e12063c0b5018e095a24cc94f15c1125e38c87e4892b2b641008b350779124e37e86f4891f3c841518f2289173a1420f8e86890f09a4440894e89072a4454a840488ff2c64097447b9cb239b2150cec305423b12226cf3b089911e64438ae288e71ac4411446995be15841be42a7854e3d12226c2a71e8511264458ae2888f1a8c32d444195b215841de443d8f061e1c579443991e22e0c477443795ba233c5d388cc854f3cfc1538f40886b1f0c3e0826488672b7447b8a3311a1085e56d84070fca085c54a8af2880326dc2004431833e09921fbc72f07ed08061008ad8880f2b6c3f78b9d0fcd101647a88f715e5100e56f88e9174e239a200c9c113922b841ffc3b108ad0fee4438a7d143107b60f68ae087f313c45aa84f287ef1ee441243f5925e09921c0c38115bd0fce3dc8ae687e30a9c2e143ef95be09a41dd889711dd0236046867115c10fae56c81870ab6) (ReplayFast.packedGroup 6 0x2b844438a8d099d1d4634483288e9f2b6c2d681870b411d365708a8d0b350c0e06180c504c50c06181830115c11d2e56e8545007e0daa3a4c273166609d23a3c2650e6205da383c707145617323a2c4eb0812062405084068e870c7c4b184088dcb0eec3ff86e4835b1cf40d6881c8e8320745c988228e7f18440bb470d95b609fc0bd870c8e631cec39c82648e5706ac13147298e6a1ccc13247278c2605da392c03309891bee06186fa80b70f14061805a8e47059c0d181608e432b6c140809704e51c7e5708667151a2b8444386c28e3b21f42ff4027804e00ac080471b841e08541e547118cf618aa256c4b3095a2b8c53f8334807b082401e81da8e1f2c5c1f3470d95b609dc58f8278894b2b6425283bc89f3162c27c83348e170d0c0628034898b0adc262470585e20ba2381c033018a0694017470186360ba21ccc8371066030c1cc46fb856e01f407d46f7840a08241e542bf85620afc41146f583aa2ce40eb46f3840a0824133405b813a01f402d44f989f22b8a378c2b70ddf059c0eb4035806a06ec01746ed8d660ca2238c47113862b82375c35706b2098a374c9f113e60992372c4050ff20eea36ec9f1113217fa236c6dd136611b457046dd93722b7236cc9b3135a2b742a2803f06d91b567498e95091639e472d8e648d872b844d684ce8d731cbc41888248d5f1cec35f881c8d4b1d5c3a188248d47040c58980fc8d4316b40c284ea8d3f398473d469d9cc239d234dce3b1ca11a667078e248adb383c71545638ada158a34bcd711b0919166b88d8a8c8715346ad46419a8a356a2bacd451ac10d961b28d36836306c4689456b99f2344a2a0c1b11a190dc667c8d0c86970c9c2ba8e3c864f0c9c2b58e26864f1504193834b06e2375a2a0c5411c210c9e32083270c8a3672320c6350c86361a31ac56f0c8235ca2b7c54d0c6a35722a6c54d0ade351a2a6c3650a9a34e21b2c33d06ca348a19ec1b1067a343a0d8c331036233ea34ac49113c1160e3c782210b051a4e39d88590d6e2072223c92d0cc609b43d98689088d1a46431884c8d1f279c4f2462d93ce18b2346ca51145d1a2e52887108a972a7c4fc4549953e1c3a1bdcaad13110d86556868e85a30b441b0432185a2321c1908549193d0cc6168833106f63222247c48f0a9515562aa854a8d0b3bdc782467f9dea3c1233ccef51e0519de76c8ee88ce73b6477346719d4e0dda335ce831d3119a67408e988cc33a0c74b465d9d023a5a32dce591cdd19667188e468caf38cc72346559c663922329c3731c350bce6c882f28ca3364c179464f9ad235f2326cd671af9192e6b48d7e8c9334fc6a8400b801634ba1b7c00b1a590d86643833085a30d841688c6086c3317463a40099e8e002219bcf471e9503060608d168647030468a400b8182002c68c42dd864633f2060c649066e0dbc1b080c105ba3312324c3231a01191e1918cfe80133d2400442a79e7a0a9a2a5cf2d0a9516c679585b0891f3c3c24745559e1a123a29dcf090a750dde75a837686eb3acc1ba42a19d620a842aa8ebc85430a8476445759c4615ae2a08e0c86e737741b943699bb60da21b3cdd906cd158e6ea834a8a830dc42b1856b1ba615046f1456b8ad637c22b1c5631bfd0bce6d182f2867f368419f43339b3e0cca2b6cd9b064d0dc632283710ada36642ba8da88adb15b46db46459b06190e6b786419ab218d66a1856f9a6a153668f83659a160cf60d88cf68663327419041b18a9206c41b2833d197a326c19841b1836233a22a4cc8506f7317463842e797e20b9a196cbef05cd00261bd8009065a3d52004c0091eb90dee1bd8549065a3d4a2a4c0091eb5123e2478f1f0a9a3c5a247c48f1e4d14ee29d8f1d0a9a3c5229dc48f1e490dde1bb85551d810dde1508ecc86eb0dd42aa8ebe86eb0a84765437386e60dd42a08dea86eb15ac6fc43738ac6381a1b4c36906e615046f443738ad637da1b4c5631c090d9e1b383690a82379a1b4c56b1be90d9e2b18e0286970d2c1b385411bc90d9e2b58df28697158c70042f385e60d2c2ba8db0869715b46df433f86ee0cfc2ba8dae867f15b46de433386ea0ccc2ba8dac866715b46dd432786e60c9c2ba8daa864f15b46dc432386460da40608cc106950c8e0d88cec86430c841b3833f066632fa190c1b119d50b9e193853b0a920c8c17383210add18ce78c855d1e3514964f986ff0f621782188cead08c23aaa185c189063e0c2c29283108993132456d43d59d0a3a1c28c83d48b2711742c9463188ba2b8453e85928c5709b4330865a8c4b09b4334865a8a6b2b844bb85348c4721641954539800214e203bc26d0172026403b452784da149a310c26d0d46149a249c2890925016e136805a89972b6c0bd84ca80ff09b403f83b700ed187e136844687a32a5c54c83d115b5186e5738a7f13e2299230bc40f16aa104217ac6bd0f5a0bd2206c05f00da1032307c413163610320edc1d91656076a23fc47f026510e621c8ade816f0a2c05b460b8eee2b62304c77d15b1181e3f68ada8c0b1fa456d46038fd62b6a300c77b15b10f861f08ae08bff000443a45fd854629522fdca1b15c517e64738ade8bef253457045f592922b82174c00105d117ce0508ad50d1917c64a58ae08bdf235c56e45ed91aa2b722f5c8f115bd17a64748ade8bcf23ac56f41618512))) (q (ReplayFast.packedGroup 6 0xd4e1d18758868f0d4c1a38adf116e2b72073c0e704cd240656d8d550b1e23f66af8d7491e3156c2788b5511a11c9e63787268ebf194c6c68659067e11ec1b4865d1c2e0c4471686731c8619e472b85551cd20a9c73e87eb1d26113475185b106ea14ec432875e8ff307ec3fc453f8a7e2b623bac3a70ee9131e13f84c691df00fc15b80f881bb13ac06e84f28e4b1174062872491db099421a86bd10390b7e09e813f05be0e9a2b8cd7b0ae235546af48eb895e1c02196c32d0ef209a2474c50d15e1239e21683f091cb088c1138af08bc7026c2f145a78b0e169c13348e3809e099a470ce931dfe3a8c778837511bf219477148dd8356229246bc835146a0aa2269c08909a523565a583e491a7156c27548d18ab613ca467c6bf0d7a0992466c08901161b0a462c12b164204b2460c6bf115511260ba85cc86030c042248adc91732b841f48b1307c50e5e06f839704cd12a639484a8915705640aa88aa915322a457148af813e103a026c04d08fd22962a288a4915b11bc0018266915720c4394881e912b225456c48a98bf62e342ed48a7800610a413348a5807e075a38ec18309d500ee01d880484ef27c438e427395b609dc58c827283fb2b640fe8b0b03fd228e56e846b0e951c7645c871c820300ec235810091431cdc298489f8f5e20c42e3489d857a096244bc2c910a6225c56d483d907a20e401d80f8913703bc0858af091330b2416688170e811f1e57182650dd21f1a44bc09f04dd22560258893859a0b8a448c8530d5d20de42986b882f320c441b81d882c305e40d58160911f04bc02f812a911b144c13344318326079c218488b9c3e2b7c71f8e410a02382c34c47518b4a16cc2e941978bde065c0f782688d6b1ad43a8488982720254098488381f6019407e48799a363474110822904cd21de246870f813e10220fbc3b305e21c3c0fb44f78dc613da43ac1d701520762439c25901560972438c13d027e2bc20b2c16502f20582382c3b306361c12437c0eb04cd1c9e3e9833087bf1adc39a863b0e4d032e57083df16c60f8205ac0cb016a0ef2436c28f04d11e9e5af83fe8ed71ba438e45e795be291c47b85e68ce32b843d385f48a831ac42e343658d4e209a173c76b1a0e0b9c637854115b212843f2836485bb1dac6848ad919ea083416e8d111a490c46188867085430c4415046478ed6191a2b1c7610ac50d9e3b083668c6b1dac17386351b150da63b083688ca71d8432943238ed60c8a435c76b05b906c6173876b036103063b580c0864f1dac3b082e7064d190e3b582e70c8515be3b582e70add0d2e173876b0ec20d2c728486985ce1dac2a0476d85ce1dac31a8d848c931dac1738364867b1dac173833c86631dac173833082331dac17381188a9b1dac173854d1ac118ce00586488aab18cc2aa448f8c66123a29dc6330a7519de3b686768ce71db4339437586220dd21bbc3111d520dda433c76d1da921963b68ed690c71aac356826490c304ec01c8102830b06140b041b784c60bec18d8408836706cc0db826290bb2b84132884310f6133a42bc49f1af121360808b0501fd21262fa8b9f0be1210e490892304c9210605f8130885735ac14e8d6c8847108c2158af090332b9c3dc8a970ba1205e3dc8ada8dcf32643738c9686432b8472e848b0641205656d85ad030e09c2409c7b9096a21545c9881c90233c047758eec901f3be42378efa901b0adc07d438987120e2c578480b93a22692403c0890116133a402c0fd16220402401cae50a8a069c29847ff81060a0413047fd807e11ac26247f99c422b7c7218e450fe70e3c3f8ce291c12384a1ffc45d07fd1fbe15385b1089a1faa3f6c8b1116a09921b7c48107621022005c76b06de002c683820c80170c8c005476d95ca3b3c2598ed08ed732e40ba8cba8c6718cc57247618ec21db456e431186221dac56e47eb9e9a00222fbc5f715c11fa635a868706511f9e02f805d01fd1f962de8cf48fbf0c743ebc55909d501260248031005d11be5158a2904d1119e233846f15e11c1e3838ae28fab0c5420c860e8fa732640a08c968f8f21f426647c58336063413247b3863a1204209405380a61ec6019802e8f532a5c2d784128f4f2e1424c40478062011c017461f8d0e187a3d0ca3b15c507ae2cb81eb0bb11e7e18c82e88b3300dc01741cb839616623cec4eb09e60c5405882668ecf2b741dd8269110617ba1cac7670bdd02461ca826680f3024403c432d9ad620046b643219cca0b4673c8e8e82330b4408c832085cf0cb402082e6881b384c714402581fe03ec206802504cd1e6e77c8a2b1df51e1e07f802501f5083668d820d1a391e0e742842f1d0d1e062d6831d08122dac20a44ef89de2d4c279477f9dc23bb23becd1b0f2e34723bdcd411a911de66b588051ad9130e74284c31d0d070e24c81c3099d1dde18d84ea8bff21ec2ff45698ad22b623bac093016d179e56f85e7174a0e823b9cd1b0f1e34723b6cdcf089237423b5ceab08e23ab23b4c3a701f91d9e5bf85ec811b023433780fa8ecb178413247639cfa3a4a03cc0790bc51d866e783011ba11c0e02a87028ebf3b8c7788efe8ebb35246af475b8b2e2e7c2eb47598cce0ca2331c663065105de3068176890f2b6c38b87f30c0d065e2ec81970bdd07b657081ed075619b424345f7875609a444085f68ea7) (q (ReplayFast.packedGroup 6 0x123c3f74a63893e3552237c93f051611ba52dcd771a82190252cca7d01122b82141c5ad0505295642b8a0d10d212841064295852a2bc2322c645066526ce5738a7f12990ee61dc891b07cd12562818bad1365007e00f802b0929294e036802d01cd29464438a089497135c43a4a4595ce246c4af48178b4616b440b8ae69487387c4858e208fef3cdc2d78f388e3735942b844d58776135456f8559069e0c74240838284231c6c1088106851b1fdc1468ada853b0a7414c826690af34c411a8d328f772b6c6ab8d6310ad08d63dd823515b529062388adc947f00ac1334a3d88be286251dc8df1de128be1d684988e5706bc3954a2393622542510c6970ac5287e2088b1f0825287615b87fe94372d7c22b4a198912285e05f8456942b283464187d30679284e2e58ae49423131c13c4331941a0cc43934a0d98b2032462d4a0b9a96357c45f47ad8f2238b23d5c263013a1022373c7ab0f5a0992149c39305260e22198c33102321b9c6414a0995c226b424c4a07811602242fa49f782ea13324bfc09513ed21b6214897f10d9280e09d86a28e1f16b43874877863a16b443b4a019066171a4ffc7af0b8d0e9671a83a51c6d27e61998d751b11259e71a89671c6d27de217861687670ecc13149ef88122d8c20549eb93d617424f6c805020611b4403476187961f54207809504cd0cce3b083328ac71d842b1433f8ec20cfa328c7610ca10bce3b082f2864f1d84193434b8ec20d2a21cc31d08711da643a876893d72e6428449e995c2099c1e582f907cd1aa635489b7134921b6436826685d30ecc18682e893cf0344028802e8d4700e4351491f8e3214921dcc3b9123e2b824f2c7390c451d7e3b08d4f0c96358c179877b0ebd278e0c4871911a62b62031c41300c610224f0c5a30b5e174a4efc7ed0eb51fe671787f88fd7399473f866b126a19e42aa82a70fd611342d8853b1dfe3bc446f89451d261b544edc58d1ce11dee6bc85710b1e1dea4ebc0570211274e57387b9152a140a49fc50f0a22099a259c4b315c924f631c873e920f38d44838e36917f127c6ba48ad8a2222b2304c93f127a17322fcc8bf0c7a17e22a3c5470f422b7206ac7a3106d024671a8e3701aa0242300c6090c0201642ae83788bef05bc0b885f6939f20b441d8af2939711b44d6874a915b143c45649c9810604124e2c7d70ab225ae05384f48eeb020c3ba488595c225ac442472d82ae056c39686fd0e32269a249c9f309250a0e0c388d284fb0a0c13e8af0826b024c09a427f95b609fc0bf827285732b7c1c18b0d057121464158851104926ee71a84d51c6d26e656f856500ae0de248cc139123126ce1e385d0935f027c24284088ec3365c15e8d9481831d8406089ab1a2103060608d289357346c68e8d091686341a4d4ce4d078e392a39fc6ad0e7d269e37487649347145453e83e4933b14542b985d2830b08bc258818484b3022415b825913372d1412b499580820adc0ef499390a61cf440e40db81ae036c1f3499181d603941f3430f861e0ba24c5c8bb02ed26260d780528bf711ac01f837e8bbb2b8c2fd8ba10bb925d635986b704c9097656f805709120de2105c20b040e2bc2035c66506510196032806b04ba02da16cc48505b125ce73e8ef11d26251446f496d99ea15ac6928d27041a341c1b845f18be22124230c46115b920a6353882892d33a3c748858d1ce21a72494c08904b1221644286708433246c4944211842208641e549339ad60a646b643e995c20f9c58b83e892572b8c494ca7d0ced226642a881c8c9f173c572464b8c9e192c6b58d6d1ac6355c5a38d5490cb2b8c53f84cc901b26b448d89a48cef2b9c19a8b9d0a1119ce064881e86230c4433b437786ee19da1b3c3770ce50cce199836686470c8c6944761818234aa33bc8650ced0dce4328ee486d30da43b083731c391e561b48e188f230da470b43759d4a0dd22b4c48b15c2130c3ca879107a9159e2b38adf149615a21a9c15b06a51dae0ae876a82c70b2c44c416182c605821b2c85906c9014e05d80528c2b184430a880c8f3f120419c84568e8716bc3a146dd92561b721a4c7ad0cce1bb201ac349006916262c48adc869b0d343cf470580a224ca1a0c341095e1c1235ac9290d69259e47f83a5120e21b213bc92f04ed23a677c8efb0a4223a2424c84915c11d6e3ad8adc8cf7036407484ec8cbf1eb433d865f0dd90c1e04583068ad7191c2b54963876610524b0c3b10f65257e541850292bb2a5c2814957895e253e2588262929b1ebc19a494b8c3217b24a4ca7d15cd175637485d4928f221c56e479f895e1e7a4a2cea306e9250e31f84c08dff1c6437f493b922a2b9a37fc6ff0bc124de0988b0b026524d61888672926702ec0d287b0924b0cf432484a1041a341a09ac131161a04d212ec05d00c2097248cc08305c9219e74782a190ce3a7c15049138f6a20723a4c01b00262b6c26380930e91243e5128efa80d701a4037825c80cb0194035825c8f6b1edc3da82648eeb006c00c8013098e1dd20a3cc99028e325a27bc4f70dc1204676d8ee11de61a142aa82a70fd611342d888110a75243656f850115b9242e71a8b611c6d242624680570265241639788531049240e5728545120512de45d84b6920714c4401873d15b122de427882f1045181640e8b891049180e3018b8f0c09) (ReplayFast.packedGroup 6 0x1e547164b0b8072076a57ac2bd10c11d9639887648ddf1b3c2a04007800e2bca0c2c1ab03090d6e1d4835b0ddd04ce0778af4817302e40994b0990ea099a1a5cadd06860d2a583c37b130d2c163d788330a81240633284ce8f1b2404552478b8f161e3457940f381e62bc21b2c1190662320c637883306c92b5608c8370956738b427bce4314d5001668d8d1d0ee621e46418583000a18fc4ee86830d4e216427b47eb95aa2acc6ba84a1000a1faa485c03f08be03ea472c90b1dfd1096217842511c92c0e2e58ae496031af44678731123d04ce04d8132953f2a2c54f4abf9a8235242ba8ad4844b33d44358d1118de0cc41b88a690fa6215c6a58d410aea2b5455282b71c2638545618e09053e355448c8d1b1a3a21e404f8225062a2afc2054ac38fa633d463788571a8219044358d1106620dc45348d4b0aea2b5455282b71c263854704891915852bde73f8e928b7f03342df4a859a36089468e43898d7a2a1214fcd410ade2884531856285270a4c1488388852b35ac6b6829f05292b0e67a8a210ac61de4533cac31a351cb677c88ad1df509a668d82691a3919460af87bd0e590da6328836885e70bcc1b446538ca2194a19bc2f30ca50a9e15383368cb7299c32d4a8b94ce39aa535ca671cd10c8e1918a6a818303045354a699a4e29a23afc00b0ebd180617e860089b30af426c478f8f1e2b8249eca8b15c1125624a8ae688f31cec49e43538a8a2b742a38479086d05560aa83528433086457341f783ee2b823b5c1590ed5211e15e884693eb12cc4fa466f8cde2b82174c2ed05d10f7e45a83de82c312c40b0430982ea0c222fbc5f714b5282e5058a5a80eb00e409d8209009601d23a6c45d0e992a164d6880a908321c45428af08f9721c4420404d82760132317c7cb0f9221220bbc62f02ed01de03e807694cb0e9c097476d857a0ac440f4635813204aa0d2c3450349068e0d186f08ac71db42b141a5834a29922fbcaf714150cce31a833283db07b42fb4aff894215d22fcc9d10bf10b46168837485bb0b745344afd89021e024b6c96d14d129c67208a7095f71a9c42a8ac895f3214c3024af7942e35d257ac11b15e12b1e563841288b70ec422d845694a7294c577c3a715370c5430748cb862a099a464c31d1535023622f803f1192232c04684ce824b1214092840891cb23941334aed854a2072575c7a3113325d444c48f38d0e0d22440c88111e617b22f9c06b04c90d861b085f295d32a0c5734a178b1e355a34bc6970ac513360ef81750999241e2428a16915f121445748bf917e2b6a195c85506550dce1b98ef08d2f2ad434b45b19c6a38dc48385b092173bc41ba88de8e4f33d456c8d09041a1c9a445ca711216222a56bce290cf925864e08665099e25445b4896095ab296c24f8d7495a70324156881c9577121455d4ad19d0a3a1c567c425085a2bc2566c03903bd0cfe6c6833e95973be449f8efa95931e8c419882290db10bc4364abf884e2afa3dac8530f6a1812563c0630086039a408cd2514d11fae3be832c8f570bec3d546d58e4224fa335cedb1ce239f4335893515c6399436a8e79128a3b6c3f588df1df23bec3cd88110a221fdc4334ac5812a10bc2054ac38b06347233ece3f14e10bfe16682fe8c5719f4315472786e2128230fc1190e4e187c6414ac1808200fc2ec4abf88422bc255ece851d0e2494216842511c92aee04d840895732d1413845a195b608bc0c085a0956f12846a54ab589421902559ca5b1aea1284215887895633a14743878310d92abe70a8e2890db26144364aad8c822882555c2a11c263a3c7148e79155338fc5388e648f1f29f43c74a5b9a9635544808d5f14b52a9e73c8866954b36241994aa38942352c6af486f8826018c4374a9f9cfa19ac36a8935128a19e446f8ef11dfe14ec3f74a9b80c60e4a30cc6190b2d2a6656d809f15b609f416182709517221c53e81c288df3be42378efa912f0b24429889715b62d1404f8270950f025449b403580a202ec01a47118d661c42542c2c5025d231604f88c4931718bc4c54a8192ea29d253dc26514f31a241a44a7590b20cbc5cb882083db2e1c0f6469b8d321a6a539c96f109125365738a8312990eb61d684bc851b35ac1468d6c941b1ee448249a98126099a4d2c7bd0bc31c642f048a7910e14723a9cd070ea62b62264c51309911d4e43488a68cdf19bc3a949258f06099c47fce8508523a1a453c4a10fca215a25ec4bd13491fde7428e870f06229c261461f8cca187a3c7c887099d1696217826684d31e3c3cb8268830b059c0c2429d8b66169428441d39ad60a746b641cb83a6072a2f5c78f03b900be018802e87432b7c1d08b810bd516c647f8268889b16c42264727941a1c9a3f5c7f70fd51d7e4d487f70ebd215e42b8a0d124920463fb881085cf283442b82e68d3726a434d4635941a215c31a465b9352196a23dc9a908f506c650681b08c87283442b86428adf283442b856e90d32834434476d941a215c3b64649941a215c324433d941a0cf208cca0d0231128642b84a08a9b215c506854c8c67215c319400b90ae002c69f8d52854f1fdc153444d8fee1132538c9a91ca929ae42b8d3c94d3215c69d4a679352395a3a9c9c10ea500be022802e94cb00dc4f3434b95ba117c3a5432790ae26a450683270d36290c1a547ef8fee)))) (q (q (ReplayFast.packedGroup 6 0x29f424986770c9e27c444c47f995b61fe2097c88f0b6e04ba40dc83910510e6e027839b07091fe62e58ae712360f1c4918ba90f721584571831d0926210c51e86fd84ba2b7451c8613042a277a249c49313e627844f143d995c628e437e89f307f50f3e40d86bd1b022a9470987f91c5e0f3c32a865b0cb90f3e74d89350cf21554004844d0a763bfc77888df128a3a4c73e8a6b1cb60f3c1ec8a18964f0b3456d4b2595ce29f448a895d14f62b6a4aecae70f722572468c18711a128fe16680570ac212240668635025e223c51f82029337218c40f40e581ca266a163c2c9058e2c72591c0d3129d141e286850715e1266e06b84ec92bf2b9c3d7895e913b266c44e4b21815a095a58fc18709e12c7641c86a710412c6e1338393009e0e1214dcadd135a0a6a58cc1b9104929ee16683ea87470e8c53d49478376251a14dcadd06f20e1445988fb05350e5605380b103f90a6e1ca8adc852f0a6c14b8266962f04442858840962b083440848c580ae0b344624b0396062b72589cf070a752c0e1bc8385116623ec2f7490f921e3be2561c08302050196041806495670af441c80fa8dcf20c4373881e91fb352447e8aa494cb028c5324a9f94ca282e06b80df070904d609c81349397035c06f82b8918b12344624635837606d413180cd0c69251e0da82628e170154385421580ae122412e88fb0709083e107821504cd23b63d788310ce7207c5c58824855b0ab433948db8d62207a3f5c1190662320c57d8c6e8eb31cc439f47158f222aca148c0590805068614881a08dff1c5437c89a68d3b00fc22f80fc8d3739e470a8b1288eb116423a8a1a8abb15745724025804a156c572464398de2852317ce430cb5189672d869c8c3f28842c7829e8acf0a7c32185668c23140470545678b1e2882294c9470bb1148e15b88a48a37268440e441f95be387c280869a804b00942e58ae485cf1de42158a66804b0b9c0128ae712462b64490873112362b6c3dc83c715ca2b644298ad308be121450d42e785ce2b7c2ac8ae485cf0b9c2ac8ae485cf2b645738025124624843988add1c3e1404704891512363a6c56d87b91e52214c2b38cf510d6341c6888d550182002c5728f070b9e36043028ad318de0cc41b88a691a9e358c325877b066e0cfc32c87911c5a390c32d82e7190612143e986490f4e282c7758e5b154a29ac7098e290cfa19aa173cad90c7e146c44c42259246210c37486fe83f72b744e08611086d04de56f8e21071e2b5a012c02515b62c0c5738a970f7204dc28141cb890a1e9a09bca7d15c5023626789510762107a012cae315b62b945818ae70f723c1c291852b0a523ca42ae8cf510d6341c6888ad91aaa03040058a7d1dd6156456f8e1f0b9e0d2c6c085010cee140c4f989f103963a6c01289c118de0cc41b88a691a9e358c325877b067e0da432c808d019225d464187d3090a0b9c1ff8a0b1cb62a9423d87951c5a390c5358137056e19ac33e8e291c2638244858253114904de5618e290cfa19aa046cadb0b9e36044f887b915b2214c2e3881d0e6202fc56d87b906961404046850119ea21ac6838d11138231bc198837114d22b6c6aa80c11a9e358c3bd800b0c960cfc1b4865913860adc74d85af0f7223cc3ac8c8301421f4c24282e707fe282c72d862f154a11ec25d87950ed238b401f8e431c1229ac7098e290cfa19aa046ccf510d6341c688834b138231bc198837114d22b6c6aa80c11a9e358c3bd800b0c960cfc1b4865915b235046a48d5f0fd62a943ca8e2d1c86196c15b8e9b090a0ffc72d8a6b0cd619f47148e1315863824641890b0d0e1892012cae50aba2c0c5738f290a5214ac2918f0715b629f43dc8eeb0ab22b7c70f85cf069619dc28181cb056e3a6c2d789f113e614044438d810b8a153c09b8cf510d6341c6888ad91aaa0304005808d100e35046a68d630c96187c064897510c6242c6418c6f1c121f4c24282e7067a089419b83ff14d2196472d877b141611ec19f8aa5004a1e440fd461f99ea21ac060800b15b62b645728b0315ce14a43dc855915be173c1a58a7d0cee140c2ae852b0a46072c0468d411a9a192c6aa8d63110e3ca47838eeb1c3e201c74d85af13e214046c088531a0e344440e87310c3e0dc45348d490ef6357c19f87eb06d22a9432c87951c5a390c32d88db0e6219943a6878e91b702fc01244e38976099a012c2b71ce2242c7048e131c5219f45458edb0cd62a7c72d8ef91df60ec422e84e30a1e1444012474d87621174153c485017e286a046c9f113e6221c53e87b910a60234333874d119a1e3a046c7310dd21fb405f881d104a0a9c0c682bd1056120c2f688d9090a116c04648cd890a02fc1d88a1a8bd7218c50041cb95ce1ee453e867713e227cc1a588870b9e2b64429844b0886114422a89cb11da22cc46788eb0e620afc406826d0c56233458a890b01f600cc2c48ac104c6135446d89fb140a059c38b81cb0bd6179258ac88714fa149c33280a10f1e107c4a84b139c522aa2314c6e90ced152631485cd0a920c22476cae70f72214c10c889113e627c447641d3865a000c0e94b118136185a20fc41f0c2d0a9e41a882480130a9c0044a178c8a285c199473f8c7a1cfa13ec5370a8e09f44fb826094e7022c2cd41c38cda29ca0cbc1c3032e1262212c4290849127635d849c961b) (q (ReplayFast.packedGroup 6 0xcdc32c847b0daa173c6c08cf510d60304005820d023215ac4088d4f0c960cdc32c847b034e3b6c571855b1236172c79485c90b8a3a6c490891502ae27cc2b182251a8235246b28571067e1e447168e4314d619ac33e8e291c262a9455f872710ae1ed463746d590861fb436a8d4b1aca15c419f87911c5a390c535866b0cfa38a47098aa50e17296c04f86fd8b5a016c0c281b68dab046467a872710ae1d64637422582ae246c74d89151ce2149411281890fc207f46aa8207040a2af4474875e8c9f2b9405f8ae3078e16cc1638add08ca221c51c83d9086e184c421464586361c3a31ac73115f116ce1e380bf08be0b1a29dc53b0fdd158e2e585168a132b9c48d833489ff2b640ff80dd0de5132e02d81850dd512a61048039099912864e1845d032d001e4bd8acf1306001a249c8f91295107e2b78a16879f04e454343979aae158a1c6c2630dd6279a1c3cc830fa621a21b1c6b30e810d763fd86e4869b382420f427195c2247438f40a78166029c13843338f721742163c91b090a286a162c089056e17ea14fcc6f19061f4c14f42978662191c688881106e2128455f8d410ade0ccc531864480930d3c024422d95ba28e429441658e5223b2097c481009e015417d886e81472b9c53e80a2825312dc354410b87be0992051c6e9066901ee41c88da80d7061c56d404995c601242e5812902ca042c244805715ce29f42b0831d070a0e1c0358387063a122402b883914fa15841e38923124221dc3948adb0f72173c412899b141a04bc16484930a5a028a035c06b096612bc33b807a80d72b9c53e85c115b61ee433b888f0a0627c44f9864f0e52218c3a087d900d5042e244805715ce29f42b0891512ba2b6c0c382cd021612cc25884af066a0a7411a8749099628fc1c983130709042e5738a7d122a25740858ada82cb12042e58ae715c629f411684b302ca142433b8adb0b660cd43e18235025201242b0831d096212bc0c384ed0e420a5c163872910fe22a4287851116350a5e3908adb0e1a09bc1c9809d070a01541314165845a04a435385cb15ce01241e3891512462484394829715b60594163870d0902158418e84b1095e16b43d588c900aa0e1214bc8550f72206a116c1290d4e20e42e58ae70b822b6c32784b482cb08d411684a882532b8c2e58ae714fa012409488c515b61ee414b84b3066a117c0b24297891a158402b88c515b60c741c2838715ce1ee453e845f017e0594281888f0b5e22844e28363074e20120b2c3c712362862095c4350669042e2b08ae714fa245401a810b059a015c05f84890b9204d4026812b01320a5c24482cd00ae0c4c18c82670c6a059214bc5c5052d05960b2826282530d342598ae30b96012422f812915b612c425782c482530864094407f813601fa1a6cae30092172c1a685c115b50d3622f8ae702521aec327881282532b9c2e7812910260f1c064879e85370adc485410b95ce08d4274850306320f4207ec47b0cb902061c3838d021501265718add110e15842e58ae714fa0f6407e85cb15ce02045718a7d069a12cc19a823515ba221c45485090cee2b6c2d9852d009103f64628057091a2b6c3dc831d05360e142e285cf0b9202fc1ff80fd12461bf442140fd92ba19dc28184b313e216bc27a89c505be03a407e890913ae1ca404a816312c2099c0cd80290b362012024cadb00b615841cb84b1095e098c1818048869b02042e58ae30b9e04a42e08ada82532b9c40981290d6e18a2040cadd0b962b9c1ec808112420f1c42185cf12ea09ac4098adb00b617041a6894e85ff167c438429780ae11fc09f8b1f070a2c5c16f4293834e1bcc10142799312098a085c2970525039615e889c81a71a9c6374081869e1584072848d00ae282c08580d30966172c5738ae314fa020403d8677078e086424680d3063a12c41c280cd06ba1e7a040cae715c629f4259808115ce248c56e8ae307b2210c18e86fc810319dc19a82350e9d01ee24680570ac22b6c04f82cd05fe04b431a80cd00f6020413c82030056131a1cbcadb063a061c36a84ec81cb042c2e5839701a62b6c02d894709660c045738ae314fa22a42b085ad063a12c40c38b23058a0c0c27680e504d6012456e851104ce0f643908843046a0cd21cbc48110aa172c57387b9021612cc5718a7d066a08644918921078e1ca42e78ad31132115c1ec84fe80cb131c032826682171704085435f810602da162c05b0e16098a094c6b31025042e2b087f911420c74240882900ae0e141af8e090c9e360464181190e5e34243238d11162a2b6c6aa80c11a9e358c3bd833f0f22002c325833715ba042c77585c902521cd42e58ae70e66210c78387370f723ca41808ae31db629f43148b250a0639c42d784f5138a258463780bf0fa60b7c54f8a5512120b140b18a5b012a2b441cb88e9079d278e4e0861d086d20a63fc864f0e6a172c573873310862b6c40986b315c618a65738a7d0c511fe64148adb0ff2278a4cdc8391335278e02b8561091a282c2e5888f15c504be302881f0592032409749df83060bea447c0570ac2123418e838515ce1ee453e84930a0619dc32785af13e227141d380bf1212275c04a81631636233c56e80fd891a0e9c05f890913ae0ffc04a82c904ce18144128029057a03f453981029053172c5738adb0f721fe4571831d15ce) (ReplayFast.packedGroup 6 0x1e7c5714a3f89163a3a2ccc31d091a1052066c00f001a01640668598947b276436a4a378b962b9a3afc3a70ebe099a4d3c15f02b605d44d38ae2945f27941fa48d5890a2352494cae710862532350c31d0d4107be49481ee918b171c40f882315b20b2402b82e3035117e62fc8ade8be317c4180836a8ef300dc43a4747893e1de456d463984ca18e43a343238646346c060886b19ea2d0468e46c18b5e2a72324c0c90d810c1602083048943117c25042ef85de2b8220fc41f052d0d6e5ac835a8713245c1c442258c9208921c6c9470719200e324880286bb2314570423d847a0d7237fc6ff15c9286e53d8ad88927124c56e42c7878e0b1a39fc73b0e7d070e0e18ae0943329445704a178aba29324c4cae70ba62eac19a46038c062b6a381ca6d15cd1186042846088fb24c423e435186a21c0a03bc23100ed0d561aa89889423245c53c47e98fd217da043c08707c5005e00b801310f1283600e801910f1279e2d6840a938700fc378498395c20be420c83e892d7010407d47db8fb61d02464cae108320fa406b8410908b0f2c50f476590da261a1bcc38300460de2154ca3714ee0aa2199c33315cd1c4e56f88c9063a0e0a095c12b15cd0e0656f8381161e0e0a154c84505511be638986f90ec917ae3d785ea92c313d459b84f0929f0d3c454494b8f5e29fc2e94929869e2b7a12ecadf069e097248ec04f077909762b0825c9213264406d84f091d30c041f3402183fe008417148db90422e5c40e41f9967207e246ac0c90d62115a462c087083a0f92454c45d1431206640c8ae6914308d43dc87af09b62b6a44ec03f15b9226e06486b10ff905060a086e0911f284456d46e78f5e2304373487f95ce2196493881992ba2eb440c45e98dd22b9a0d9ca7d0a11015613181b300aa080a0f7cadf09020bda0f4c1e903de17a22c5c5150b16174a427c6a714011fa640885bd12d91efe4b584ea88fb1efc3f4413f827e11f409843eb87d607fc010879c84e72b6c139801900c920a656f855906320de2187c31d138909ce56d84c704ce097c047827285d70bac187481b8f5e1ae2401c22515491fee74882a08ff30e9c0804135859a04d23f7c78707951f6618080ca8f6b2b6413386f3014a07f229ecad9034e156c3ea853d0f411eae58582668f4b0adc49447a195b21bcc133817d03f909ee0c382cd04f51e7e38488648ebf02144264425885a109213cc5c304f105ee0bd829281ef03d407b81d88eb329fc3748a6e8e9305e40d6c1a7035a2b6239bc2c9057d1c863d085308e3f20ac42788228e1b1cc4311470b856e00e41bf42ef85de28ba37fc55b10051b56459880c8bf70af441985fa80bb01a402e840e80bf01b402f840e8c9f1e942f043e395c223541f145f78c8e2b646848d11162915c66a487bb1aca1dea286c019002602541e5840e88c3107404a8139016d0a564e18460842b16b420a41a38f3a07f2096c0950c2e01b409640b5922a0f1c5d487b915ca2d7c2ad81a31c42387c240831d034e2b8c14a88030b6a02d456e88870a8e245418e891b0902156c1e3892317521ee403189e10dd222d410a40b5816a005c00e857113c217da05acae50ab6068c70f804916be0a5440185cf122a2b8c56e8887034e16d42a3831d090238842e485c5078e2ea43dc86f3016a151c48d83c71242248c5d487b90e62214c05f8825103a286c15e846506a601040c686e9099902d62b8856313c2176c3d484bf0fbe2714286893f030604bc2548385016a226a2fbc86f097d15c656e88870a8e246c24083c712461ba445a821595ba02fc50d8465042a17ba14acae50346387c5af8703122a0c7424083c717521ee425984b1095e2784131809b0811089619886471a2220446a5854d0bee0a5a0d1cae516be1b5405f864f19ea21ac060800b041a3bac57285cf1b02246c2e58f291e0e24541e38921124608943988d091a2220446a7864b03462a9437f87270fd6350424285b31a922b747048d650ae2140419b833f0cb21e5471682948dff245448d83c715ca3c1c2e58f291dd6173c6c081a3154a193c67a886b018208344918921044a1cc46848d111022353c6a58d650ae20cfc3ca8e2d0016192c1b48655090a0a5236acadf09020c744dc451d896212bc18142959d36286c3d3845f1cb62b74704847b0a02384c7218e2914d619f433541a38c9e248c49082250e622b9457185cf16be083467a886b1a1234444088ae5034e156c48d8915078e2ea43dc84850b660b1c38287a715ba119444386d50e4e04641988c8318de215407a86a710461b4c36783530a3a14c40ed81a312fe12cc25786f313c20a541c646d5890a1c2a290c31b095e0a0a14ac09b0a25089648d891515ca0f1c23a864f19ea21ac060800b041a3bac2e78d810b963ca45af8f071d36248449187b90daa246c48a8ae5078e11d43278cf510d6030400581a7041a3b6c571855b1dd6173c6c085cb1e5217245af85c51e0e3a6c738892112462ea43dc8855113218140ab82890dfe27cc637856313c20cc42b588111a9e192c24285b30e0a1e9c56e8e091cb6140419b865908f608946a08d491aca15c419f87911c5a390c535866b0cfa38a47098aa5052a355402d809f036d0a566af8d75052a24cc29087f70ebd1b5664184850b661f4c38281190f4e2b74704856b1cb614044088d4f0c96))) (q (ReplayFast.packedGroup 6 0x353c6b1877a9117320c3e981b08d3f355456d800b0c9a192c2c78d411a99087e55e821d043e2b42339c5cb15c90ac615e82b10ce515be0f1852e872f15bc1cb434d869a2b7230cc5cf0c090b961728a4101fd0e5e30f83968aff15fc22b460782da099c1d380f48abf0eec2af861885330a64303447f8d3e25a2022c267074e011423f458995c20ec44c141f995b215940c38589059a015c0fc4865951a229a42fc301110e0d2a400c6bb14791e5e24087a685f30be42a28b088ea73974570869f147d1b8668d8d1d002e11bc3cb86cb841a2b6209bc137111619f235ac52113391aa639e85b48d33008c016847e8c7319f45388a430d31162656c80570aca1622018c03104c50b5e56d885f0e320b5a2f1cae7125a2062249c07d05350f264e08492877f0efc1e4894915c1169643e82648aef0c7c141444180ae110229cc1a7003a006400a855b0f41136615b84da88d3255c3ef4411890a04c21b7c485017e0f3a142c801050a2b6a18bce8512f63a1a13ecae7122a257a0ecc1af03b108ae11584228133026451b8ae481ef04ec07ac039020903c618085d881330dbc1e38099017e1b2c242883905ba216457287a708ea0a9c570892112461cc435186cf15c21b4c365845f15ba2ea449189151242118c0788839106612141e380bf0dae0af411a87c114be1ee421a88a10bc6160c31c8adb04d60d1c2e480f5110e2b8a07ac09f15be03c428f80f515be1cac295852d062e14e41bc8a1f1396169207ac27d01ea03dc378842504c60c5c208436f81322b9405f86d70d9e12143d3812915c50ab631f86e082532b843c78a7d0559026636986cb0dae0dbc23480990b9e2b9204ccb0515ca15dc26c847915ca1b3c3548adf09120d5435a86a915be0d54244815f02ba1d4c094809913aa1bf23a9c001030a098a35aca5b086a219435a80a10df911e645d847889b302fc56e834b0b0e00dc22f830109b202244038ae10ea5136615e84d909b60e9a432c7c30dd915de498892f133e173c4a1870c893b04e44e4446990720b721b7cae515b61b2c23486cf15b611f436b87b906dd11a616e85cf10250ab615684ce86df173c31a892f06de22f424e436f925e172c56f8ae310ca27c410c857715c207bc18e812306dd036656f825d069e122402b80d908d1161e56e803f0a8a117c1a1858694b710d4386439f8822183c05085af073d22fe56c8d070b7a286a449c571067d15de2d785770ba122062a7855715e11d4e53e8ae2810f0f2c04382668c831d4c3204579896616bc2bc87028caf21bc27a46558caa195c5218e2c86e30cc41b846e592162b72370c9dd0dc1128e4408adc847b23dc47a823d09461b9230cc61915b91d9e3588ac88dcf2b942a285308c330eec30c87668b132b640c3889288271b9c2c44245917e2a92120c241048a075a06bc0d701c2104a50dcd1110211be60ab815b02be1f0437c457b95c2126414a8a5a892b16bc1e3857b09290086010879d03fd278e16f893687e32bc428383f0928f050407f44d38116134a3e5c55d0ab62b64397860a8d47173c40e4151820e0f2c15a81510d450b0e16187ca8b372b9c5708a83128e166a4cec18504c5142e2ae85590a162b7a4a3c66701451e666b18d7889cf0de443744e58ea62ab2037cadf1c3e140456b406180c201bc20742e389ca139c17147939a3634743c9879915e5177e2ef8ae2876b0f1c1da8494908b0ec442249438f8218e214bcd0915b233d414b491d8f72174a391c51514b20f822efc17508922eb42ef4203809e082410140ab815602bc0ee418183021c8a14bc20d052d20262d7899c87c72b841e583e28a17250c56c450595b2082448e42df85be141428588708b0709943f6873e851b347468d8d6b1ada0a3440485828e4f27843b046e79742165a311c18911e1188649789310e521b9a255c17f09e501463f58726806f0144117823104c600dc2908ad880a300dc02843eb8a8a08140ed436b9a120c8c2fb8d4f0e361eec6a588130e4d0bc656c81870ab6148404b894707d50b4e25984aa806f110c11a86230e5e2b742a286bb0b8e0af434989e507ea1cf41178231075208cc22a844b05a600dc0ec81d706d6220c121830115c6293405189b10c42199453e80a10d120232169c22f0462115422885c90b8a2b7411a86230e5e151435d85c7057a1cf41d4826300021c3416985ad11d6033c4d786b50116199414d42d395ba2b8417882d307d20f2c57082f107d205b40ee821f043a041a489c5ad036d076656e80370ef2169c0ec405195b206ec0288a1a8c27214c48941bf8c0e06fc1cf422d845a2b92299c9e315b90ab6180834a845b248449187090b9e1ebc4188729055a207c16384650b662b7451c822d13e61ba42188200845b16cc56e83fa8403184c116411195b207fc587820081e700b40748533022203ca22dc48508b52ae60d385228d53276445986a894f729ec57349b38dd226ca54fcae71242028a54ecae7122a028a543c359005d29ee3748a7f131129e622e875e94ef012c084470586b21c123cfca390f3d29ce2cb855f974217b22a8c5510abe2bc23f7c7ef07c929be573891b014529b656e8545007e161a4dccadf091a0c744dc4a6395ba26b42944439863e10e252dc5f50ce2022c07d45ff8fda17fa528c0bf1009293657083b106b909be55c826e8f3f) (q (ReplayFast.packedGroup 6 0x149c332895912a11d4e493875292d327c457146b9909e216463786b919ea0cc20adcd0715b21254434815a8ce719cc28b478595b21e142c2469795b6355c24f869692c3216464147f39c122aaa3c8c4f70fe61e4247ec49f11f92386470853a92bb357c4a5c49f13f111fe6a08864854311fc150494382722b0a486c58d1ce239e2480c2c910a609d205dc3cb07621052022c0bb0089027604e826e91af26cc573422b9a363474542822b10f122fe31a8ad88fd72b7c2ac87ea917724b46a0857091570b2c4eb46d181161b44172488f904a181457a4753936e045a2b6ce150ad911fe23f875287670edc1d9487d94fa268433b89f313e2233a059c0b316411b7643e86dc902b2b6c4d4888e837b06f439e8ad88b6327043c7403d834e151401e43a59df2289c77d438f937616c456e838f15bd024604883a512191ede56f834f13710976317825d0cb5166619888bf19e9131604f8598892b341c3db448989ee1e4412eca431c510136244804c83f72b84491890082b72adc3f284aa824b1ce448f411f82b605743e1899a81df11742624053827629da014c5cb15ce09e45708029122a21dc05a8ada80532b842e58ae7034e0d3c13c8053063a09740148ae314fa217c40a81fa80530d3c0d380530092172c573827915c629f440a834f00ae15842468385056e02fc2e58ae70b8a17240d382790a62170429b8adb0f72257428185af0f521efc27a8ac714a603bc08f886f1082135c0148861024a12540ef41fb95c62b8457381a70ac21bfc29885c115ba151c56d89c103f61e3c3328628902b12cc4ab867700ee2b6a24ac24d05c109e657283b115c20f0c57383c7078a0f0440a82cd15b61ee418e8ae314fa19dc24a84b30fae060c13c481587622b841e283c107860f1c3a7831d15ce2b943dc8ae314fa19dc24a84b30fae060c13c474f95b6027c3a78b451029229e11a82c915d90cc6198881114d226ac1b848939322036c27648378f4620da445ca2110f22ad2432caff13f21cfc24f87e890bb20441064857956a083241cc4af06321f5a405c55912c110863798a9b0de61084213820a84232b6410881fc8403080456e47eb863a123427d45c38c8e1eea27dcadf0b8613ec13145ef910e26b42f743bd95b207fc1de817d00960f2a3f4cd5515691f7635d84b48527156c14947db8f5e172c53d41198232204453489ab15a91ede4ce8d1114d222fc67a8ad48d9712ac55b8cf50b7a1b2a3cfc63311251e562ba86470c9624b44b441b1933a06c23c8ce4514d51dee7228a8a8cb7391432d46558f2a19523b8c7951c5d1d663c886548e7f35dc552432386463532391c3231a9d002e191800a818303046a646478182353a2bac0c1001515ae42b85748957215c6a54331866215aa1cfc3310c8d046608c856a85e3287c1cf4087810e2b8204ec09d05e10d160de8b18814f2b6c05384aa819b0d1406645ff82ae269a20fc15f0bfd0896112841e871322cc1c446f990ca2b82220c44115b10f261e48adc8827104c56e450b8ab6142a0d9c1b315cd1bb64a58ae68dbf29f439146ad9512235a34fc79f15c5198e0ae8a9e82a7052c0a9814502862a622fbc9eb15cd14e629c8ad88aff27cc37c43d38d0e1edc3764181845e0602068c0d1150d0dae45a873e85e7320c3e9854c822f22cc4054051822e15fc1b2805107a636043d78d0906462b643e982f3022e15fc02883d30f5e2b94476873306d61ebc35387410dbe198c0b285cb0c362b8a1b5cc6f06620dac4ba85cb0c362b8a179cc83023217dc45382f3067e250c4c18a5518de284c356869f0d561f6c33146ad8d5a22aa34fc8310f5e1a7c41287dd0eb22b8a34fc7290c362b8a069c0d319050f4e08b8ae508be15fc1e983c7054d0f4e4d083d28aff173c57243d38c4201421b5cd09064617dc4538d8106d625a21b2cd811a120c8c56d8d550d3e1fac17985f70ef50146684832305ba229c6c082f3067e250c0288982822f2b944ea857f160a045c39787af017e0d0c1b286470182360435c8837113e22ec35682f3067e250c45f877113920f4c2e5892908b62b822bfc9d50f5e045c39783650c8e03046c08c6f11da20dc44588bb0fd2272a08bc9d50f5e045c4b681190662320c4278c6e822f2b9467a886b018227546c088391c16229c179833f1286260c05f8a3d10a60adc3d781170f5e213a08bc7fd15c21a4c2d9834311e6045c3d7869315c22a0c35d89e5135a208c3e4885c822f117c34e81170afe028c5714a3d90a633d464187d310ae31bc5828343017e20cc3d788230c0a1b3435686ab0d8e1ce45718a7f08b621724eac5cf15c9224e325889293970bcc4a1833e939312cc37f4969867e0bca449c89305e51dee3bd833e9287353c3dd4839907233d443580c112d2250c19b8d810b9e2b924b4c8bb066e36042e78ae4928720e44a18cf510d60304453896d0232320c1988c6f0016192c6a68afb1a81250e2e78ae49073250c06083230c8e342408c8331190631bc4b488390e5e2164353882092d3173c5724943801627244a189689393353432583371b02173c572499d8232191a4c1cd4f1a961c6a4b4cd411b020cdc45388bb0fd635043d188370bed1e6656d8d57093e1e624a1c5cf15c924b656d8d550b1e1e6245ec139010a041245dcd5715b6002c24f864c914f002c6a7864a8ef7) (ReplayFast.packedGroup 6 0x9e4570845d10320f1c43f82a682cb2b7c56e88b507de0eec0b2427995ce2a5c13e406f9c2601bc732425d8d7621543a04195912a0e5413341658c1a175a010cae50b9e0082098c2cd013e02fc24282df026104b610382b5099904262d682cd013e02fc080841080432b94010809f090a1c1437e41018b92069c2ad88d10b6a150c16f40f988be03e2014c731065d00863a78adb005220c401087dd15ca0424570845d07620a9a010c10915c22b94096846b119a2b943a785cb0f5e2b8c01488c114fe25442d7810915c2022456d812d07621214286810100420594256402182fa2b6c014883710622b942ad874f0f5e0fe40108345072904061d887d5017e0eb41d3810100a60b243b34165934218820a8ce0915ba2b7c70f85010e2904b656e8adb005220dc572874f0b96042457088310ab61ebc2e485c508ba0ec405f8485054e0f3c4608ae314fe1c244a885af0faa04b4029826702fa0084259852d04221a7a010c55b0042069a096c2c902c6209435e8278821300a456d874f15ca172c0848761102623b40b286b70e6625a4494410982122b943a785cb150600a42ad8adb0f5e00d42d984ad129a257c2d78ae30c3627cc09683430b92171424280bf103e0bec0c187d107f104b63848831118229bc467853e82132b943a785cb00522b6c3d78ae3045a186c084876102c904260148ae50092387c7048d8115be2b745718a39110e14cc6378adb106e34241cf8d11162a0e1c4d4878d1c2638a42e580bf090a14041b286590c8e24b419f87ad0c5e3c1c794838f1d361e9c72d83bc81eb099c18a865680532b9407a802915b62bec1a1810915c21bfc28e87fc821303d4572834315b61d3c3d786ff016a12b207acae501ea0424570845d07620a9a084cae516be2b7456d80290e9e172c0d3855b0f5e2a0c3b08ae3016a25344af84ad0c36274c05189f315221c844ba8aeb096a1c7c0ca818f106a1d6c20287b681eb2b943a78adb0b9600a42ad8add0f5e215407a8f071b0233d4435839b0f2a191c496833f1c121d6472e847b1ce22b84245865d0d76110457d820d16be112c2e485c508aa11445718edb02121e3470984891cfa3a4c1b3874f14fe2b847948eeb0f5e2b947388a030ad22b2c0968569034e156c18e8057070a0974498892f0e1a14e43d081510e4e03a417884b30c45097618e84ad0a0616bc4e283ac825b19e403788e082131f7457d8c6f0f5e2adc1b887c91a1211f444889e507ea235a07ac5cb0f5e2004522891b15be16bc256844b069e0c744e284f508a2139a014cae5005200d4096802901ea2b845728035007e15140d3855b0e9e1ebc1a1844b08a216d44b684ad01360e644d0861713fe0422096c343103e0f144b640f58e9e1ebc57280290a8a069c2ad85b3095a16d2014cd8119ea21ac64181190c8e24b419f87950fa62b943a785cb1e523bac56d8add1c121d6407a8e9b16be121405f87b707fe14045708e5b08f62b8c05a866f1e0e00a46378e1f09561eb43c684f71c2601bc33540f59c1236041068cf5190604643a787af05c62adc3c6886b0c8e24b419f87950eb2384c3b8825d11ca0e3c570848b1ce239742448e7d1d263b6c1b38ae31e0e2b7457285cb1e523bac22585c90b8a110c22a83cf01ea2b943a78a7f0b962b6c3d7812d064205f429c8891024a25441fa85af095a062a190c44b00ae2b942ad8b5f063a0e142288455088617142e4874f14fe172c0d38adb0f5e05443d487b312a21bb42ce86bf11220b4c39b85370722210207ac06f06420dd446f8ef10d0a14ec77f8ef915960adc04482df01e90e3e572874f0f5e246c2568adb0b96291454a8a9115ba069c2ad8b5f0f6e2b8c39088b30ebe21f42f788f7071d1d3e57285cb15cd1ae663783868a7f1d0433387cf05e914c6709806e85c7320c3218ad50d620b8a220c7a310aa0afa1cdc6b905b90b8e5008d0884f32b8c51c87330e6a1f1a0fccb270e9d04b63d7883308e60b2458286b103f22b6c25a8ae5034e1104103848d00ae156c282831d0a7e0d3c13c8385025a2b1c13382e30b3a16a41c884d70a61054618e856502a20e6c1e548e59ce219a432e8e7d0916396c24445698036006400980bf14f1146628c83170ad10e9648783a515e50ef60d48e711cfa19a47758edb126a19ac1de867c91c314ec19088e4877b3b6c571809102d211bc1de45bf813e12142df481f88be241a2b4c78b0ad10ef655888e08353387c56f8b0d1369042637b8823103e0b240d483bc803f012c00f810893970f0c1e386768ec3248c47941379c2a38a409b43ad876212143b0438f8e3e0eb2142cd6d050a35aa0b4c16902d60e3a048c013002a0242474cae70a0612b42d780dc8d3f2b8404488e90d3d272602d86b4936b13dc30884888fa313ac1fe89e28bdf17bc56e475f936a1ab239bca650e6e1d7a175c2eb04cd1f3e3e887ce868b0b241a249178cce245c42447378e6e280a170ce2913210a1e14382e093772bfc4a549b98c72399242ecd1110b926ce3d78ae692bb355c4ae8ada9353083455b49a78b9e208a0bdc17b04cd266e2e58ae6932319f43bd47538d621d4a3c8cb0d0f21122670984888c7718ec1d1495d956e25724c1cab715fd12263b8848892db2b944ab86fe91c319e4470495195ce1bb428188b192621ba22afc55f15b91b7645886dc8a4f))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c29580a682ab1d3c0108ad90f5e246c30d83cd119e27fc41a882b057a2a0c2818add0a8a00fc5828adf077a2a4c1a1845f0e960dfc180808b05de0914523895512b217e40aa80a287bb2b941ee853b15cd0f76571846b12361ebc2e58159079a233c3a7802115b227fc2358add0bf60f741a188a288d72b9423585cb15cd11ae5708add08d62b94153874f00422b64582845515c21ff456e40698fce102c217806900da0b9424c404589760112368c8750b4d182e1d386d083db2b843ad81ec85f32b741a5803f05f1130e28c87170c1618dc261475f935a045e49388cf022d1d6e4de87928ddb1bb473c474f8b9e2b9239fc8830b4d11362268b008e671dcc0f645998e6605ac04843659ce21d8c1b2878311fe39e443c85988e6f25bc2bd43cd93e60f32048ce711cb62b843b1836501222ac2342c6851dd61dfa1d4c3a90b4d1cce72d8489081a05a672d8ae10ec60d940b484c28b0b2b6426185190b090c962ac832483db1df40f682688e4f39c42458aa6817b02f4455438595ee24341c2471b928a1c6a34dce5b0d362b82018c03107191b2e244847b126a19e417f800905c61a0c3658a3a8bd72b9c3d785ea890f0dac243471b90ce0ddc1b9c3730cfe0bfc38d80088e3f1a0c171471b85c61a1476d877e8e2b1ebc42746ed8dda2aa2389c48912e61a0a384c9450e0f28ec341469b8ec60d9429f869a80170c8c00546ff8e46002a376c40d0dc7260c4a587e90e7d1b2e4a2876306ca14fc2a9467d9aae2b6c24f83448c23387c56f8aaf0c2115b62b689b88b331664554465b8cfa276c32d466b8f26260413441019c3e040231cc33b0dcd154e2b689b91cf10e2e56f855307160e0a308c9910c2218e2334c6690c2219aa353caa90c2226e20dcc1bd03720caa0e6cd4103990e6e1cf839b08f91a7e24a899d10b91a167808b1285e33bfc17846839dfe2c4a317ce150ee10bfe78382fe86eb18bc1ba465b8cb60dd223dc47b06e91976317865c8cc318bc330467d8cb619820cac1950e3519ce55b871a8c7318e43bd466b8c72399a334c67d1ccd0a36334828c839b19a40e6447f8cd211fa122c84904890bce42b864084f30bcc64187d30329003600682788cd30594365439986d20e62331c33f0f3e0e62272c72b0dcd080e0c38565040502ee46580ba828f35040a3842b09c917963c585e48caf2214134464d8f7e1c4a2f9c8630be50ebe68d8d1d150a0eba325c17f112d06960d2896c82171b7408545f18902126a122c5f10be9056e0ad824482cb059423e461789d2185a31dc03d04cd0e5656c817d072a0fe230bc4c70c2d18ce4368b0685c3384c170401f803e2b62311c279090a027c48946219ce2122c3b1447f88fe0832293cae71382245453e8887153a16fc35585268b7f2b9c2df85d08a7b2b6416685ad0a7917ae0ac85ea8c2f027c2d6827a8c1b09fc05d45bf975a140a154c9c7055116465708a7d0b2116c61dd84388b332574206448795c2210c33743b7876e2c421ffc853090d0a364dd85bd051a33d41ff42d19ce2122c16842459abe09122bac8530ecd15ae2458af6852f33d40ca8d41039a0a5a16bc2d715b50a1614289f886571ee419540919cf2024455445558f72214c30c402b805607522a6c3c7122a21da16bc7bd05ad0a16245828515c114fe6a0878311fe0a1444542e79a8211f46a48d0715b233d41b882e6850b0a1449987f68a77172c57245338142121404645318fda2362080c1011cc913fe3748672899b2b744438a390a650ab635388590d061b8c156448f82fe073a0e6c2e7091e26ec3f281cc89573bac33f448f92960b9e6aa8d5f15b627e4173886488fb0e7c2cc444d95ce24bc30d444195ce2a5c22044478e461eea220c9150a05107672d8150810b2b84042841d07cd04de24283ce820304dc080441f82fa14441fc43ff839a27e21f7cad105460f52176c2ed04cd0ef65738a8f04f90b2e16482cb1049013605f804c8737083450d41699cf205a45544165841a05921c7cee1071d00860108ae28733387c56f86590c221d62037cadd1c1201ba1c8cd1114d10e3e46f8ef2870b39fc74a43759cfa19a21b2ce7d1d290d162ba864c865f18cc32643218aea192a005c00b0c950bfe794855485e33ca424742e39e52113215ac08b06510a2e3f78ae0850f172c5724279801e16fa137c91715c108062d88ae082bb057420f41ff832a15320e7c26f15b507360ca856a82b3056433141b18f2206a20cac3310955053610382b505820534143402180422b920b2c1b1102104c623d86608213119422f820082032b747048530804300842e58ae70f5e29fc4c484b304f2170413c80210b962b9c3d78a7f1312061c2ad89f113e612cc2e78b5f15be040413e89150b5e23a4468810912ea18ec4ee8a110746069c2da80290a8e217c37f870702ca0a2c0ca41098042172c57387af14fe26242598279020209f42d788d10b8a1724098410195be2b8417181090042172c57387af14fe26242ad84b313e627c44ba81a70b6a117413c81870b9e02fc1668101039a111c044884c839b1ebc3ed8029039a02142d684fe821300842e58ae70f5e29fc4c484b304f204220e6c84d06d607fc0e781cd02090b8e01085cb15ce1ebc53f898909662d7c56e86fe8203069c2ad85b50a8614dc2e482ff020109e62e5802115b6) (q (ReplayFast.packedGroup 6 0x2b9454b85af02de151c35481db10ea155c212843f15dd05be54b8a910e7605cc020823d02de07c42a48304847b116439e82b715ca04e409e823d085210b413388750b92135a11ec463152e2a444c3898d131e1a2c3468691061208fc2318a91049e08f211fc847047e08f2003c353086e1aa44fd8a35146215642ad854f0aae171477d8edb1c3e196413b80070b2218c41d882a684ef31bc67a8d0706e2221c53e88070536382443583310c8e09b416c82b71d362a5c7388eeb04ee00cc1788cf51a0e0dc443583310c8e0b645ce8a971ce23bac22e859b087610fc72d8d410f5215c418d833f04c606146aa82e70d950bc615383b105f6396c3c781850f92355445d82e705e109de54b85af01f6040c43a843b087e017c13b435b9aaa1b2a183c0c905b22e743288a39110e056424287a70f1e066c3e2853085d7031415b85450de221d41ad830305f60baa178c33f0d9509de46587a8847b172416f8a2d0c1105ce0b58173060a18cc31342378336072c094421995c60b6453e867713e6221c4038b9d02b202ac5728853152e2a4440e88250c0a02fc14d84850f4e16443c7893d0f92066c18387c50fda19d425185ed06f623d447c8764821b3a6c704886b0662191c19083710ce6194c19f87591c3e1eb432e89350cf205443b1894514760bc4004868305c502ae16c8b9d1122043457080ab0d7a29bc57140ab888602ac397873d15ca0864041807d05f2134c5714219973a171c0868ae101560adc448873907ea2b9416c8a95152202fc13b837f12d60a6c56e88b3135a1b544e68ae3127a08645318413140a08dc4fd823d09aa1c5c2f242f9856e2b7401f8545138621d41d481da84ef043457080ab173a224439c83f515ca1bbc4d8812915c50436055872f056e2e74448873907ea1cf45728a97152216bc044810d0d621504417883f08ba1b5c36983b1017e121428680f7075a2b8c17c816d1166120c29184bd1462165a086c089021a1174385410d811202ac39782b70e7a2b941d9845d0ad20eec35d845d13b218fc4298a970b5e22cc1d6828f090a02fc13b8947021a1a042d889ee87772b7401f854506861b440ed43b3973a2244055873907ea0b6454b85af0776397457182c515ba26b44598089056e29bc35e862b08ba02fc1d680ef12d60a3c1d943bb952e122c73880ab0e5e33d44358c6f0662191c1908d81058a382419b8c830fa6065419f875901fa2b7428085af1dd60b642b483bb15ca2a5c2d78e1f063a12341aa89ef0136255c4e283ac87771eb427b8621077621ac198864719061f4c0ca833f0f5a13dc31082d115520eb42068a0d04350eee1bb8acb0cf20bfc00482e30d0628ec76d43b38776104a13bc0bf08ba03fa10dc7d3142a320c0e6880303cb008468340ab90a62e74412881d0d7a181444882d901561d5c41d882d0eaa07941628add15c622cc24186510b4a175a0f2cae114de2b8a055cae310a62e74302881d0d7a224416c86e903662b842b482d9173a2244429881d0d7a1ba40d98ae10c0a0b1456e88b30192022457280ab0a8e146c4cc845d01de13e43ec8ac081572a5c16c8ae5173a214c3028891103a1af437481b315c20b1456e83d50e4a209415e80c9140616bc0558853173a181416c8891103a1af437481b315c20b1454b8add1166209415e80c914062b942d782890e3217842ff8277008200cc1d987d504ce137c17e81e50a36266419a84130436120a13bc2bb0dea07540d782fd076608843ea826681570fd413284f9000209dc18f8089075a05b412b80ab03561cac1d98aba87ab0b645ce844c878706a4244833b1c110bd66378b1d1905035633c80d485df06a43b1894506e628ec433867f1cf20bfc0808009072e0b8c37086828483146412083d485b3172c57242ad8b5a03743bb861684eb0ab463742498b962b92120c2fd148e130a0bcc1b1148613da08ec0bf05b1029e59d81d480bb04740bc874f00ba2b9c1e38add15ca257c2d780bf0b56161c22f8545007e008456c8ae3079a17ac15b869d12161da41d38837014d05e657083b100b905566838ad908fa286c32b8c6e823b0f0c02e40eb8c42019a02ec05d15ba0d0c57240d585fe03aa02ecadd103e017408e8adb15ba2b943a7802115b2035401f88530f4615d415f8993114a117c129837e823b0474572805d15b61afc35e87a31342172c0518ae2823b2b7444d8ae080bb2b9402e8add08be0a9a07cc7630cf2251417f8a3b01d71c7c00440a7849209fa02ecae500ba21dc05385cb15cd029e571846b12221d3c3d784ad150616b40108ad9160a01742ac8add06760f7404f848d063a0c943ef84c50f0227140758189074e00fc2a28903048a172c292808b0c36233c3b680f880bb2b9402e85cb15cd017602e8ae280cf1034738859880bb2b741a1874f00422b643d7846b1236172c30d83cd119e27fc15e8add007e2c1422f837f07ba055404f889f1506140c2a285ad00ba1d3c0108ad9160a1ebc48d861b079a233c4ff82bd15ba00fc033844504920dfa033c74f013e008456c87af1236186c1e688cf113e2b742a2803f0b5a029c0d6824080bb017404f846b0b5a02fc053405d8d5e06b4051817910ea0bd43f185a70e7e0174033811d04e9029e3a7802115b227fc15e889f15ba151401f87af123612b458282c910a6117c53684e10ed2) (ReplayFast.packedGroup 6 0x16cc0ca8e09067e0da43ac80fd01aa00cc07180ed004a0c7418a815104ce1d8c4bf8061128a147c1bb83730f92219c73c836f012a02dc6a082970202341c115839681ab33d43218c6f056e396c5708e711286099c56583150c1e26bc21484271aaa147c1d787c904360582031cedb141e28ec77d80d4804b12140318abb135e099c4ab80d7004a03d20b0cedb0d95043606682b715c2221c53e80b101562b944298a97173a16bc0018039027615543518825111e201434e808b100e116421f851f14ba067c07d818d060a0b5432440fb80fa17142e48485110e29f421b8353146a28c407d81af035614ac296872b036e0c6c322877701421d14307818903c625ec10b40fb80720adc0eb82bb03b6094412685dd0446089c21283f0819b2b8407d810d019a04ec23889c1100a00e2066c651173a05bc0558ae510a61a8c482882d09060c1c4218431019904365ce885315a503ee05f865115ca214c5ce87410332001c0c980cd82120b1a058c0b1002a02ac57280fb016200540558ae5078e033439c873b03322b8422e82a6819b0f1c0558ae5019a117415340cd973a214c412881d019a02c45718ae515c2217c086816f0ca21a944168755090610c42eb410d85b22b8c5ce8ae102b202ac57288530c0a31bc40e80cd01621f4c6c08a971ce22a542d78cf5021a03347048d81173a214c3028c6f073e0cc43238321066e0b645718ae102b2396c05583c7141a1f4c74d8ae5152e39c47758221040a0bf468387190fc222646aa88bb1906086c2b3833f054e1954244856d08c6172423d8e79070a087c38d410d82c225d438c850b02da029c67a8ae110be396c1e385010032005456582b7141a0a3c6c08eeb054e119421b8353146a3b6c26f81dd0b0a341c296810d063a1efa0b0c16d014e38241cf8cf50662191c190833715c20f1c00c801515960adc5068e9b1dd6320c153819508ca0cfc1a9875909be0774683852b0a5a09e43df831d00be3b6a07dc00715c211741d882a6819b02c40b6801515ca214c5ce8173047a2b842d98006816305b45728853173a2b7411f8add15ca16cc5718a7d15ba2b9416c85af046e2b8c53e8ae501560d2c1808add007e151422f816d056e214c2d7852b0a4607840f98789016202bc10e87cb019a02fc22d881f0af60bec1fb85c502c203ec440824711cd08de11b87bf06361514354803f08be155437d84e4847f2b8411e81738e5e05ca11ec605017e1ff211bc4b30ced07ce22f885307ee16e20f8c3c7017e11d2053c041056e029c4ca41999086001a0b9c73d0a4505be41d8904820725dc4bc826880cf11f417a849480bf382470f8e711cb6054423d89350cf20bfc00482e30d0628ec4a28763050a019a003cae31db60b6453e867713e612cc5ce8007138231bc1cf810319ea0cc43238321056e2a544de8a91137e1e4c238850101563a6c5728d81152e39c477585af00be0b6453e867713e612cc5ce8159000e2704637839f020633d41988647152a26f454889bf0f2611c40558e9b15ca214c6c08a971ce23bac2d780210ab6069c6a085b50f3e15c42a2833f1c121d640b7869312ea226405185c70ede0f4c343893912823a1c72d80fd126a05040a88763128a28ec33f82ff00120b8c34183a51596078c04a84850e0a1bf4203416f98de0cc41cf8647004235043cf8571067e1d6474d8eeb0c86086c05f8485054e1c1409b87a7078a1ad45658e5b06b5017e68383710ce60cfc1b4816f138231bc1cf8cf50662191c33983211b020cfc1b48159173e11c474d88531ce21a4c4ba80a3035a09b41e988f3011624e44a08d411d0e396c371865501fa24d4242867709660adc28081731c1223bc14d803f089e017c17541739cb63a6c73884890ec6251451d83730cfe219c17f8e7900122aa4171840d0d06387c565831d017e01a20b7c21b017e121415386550f4e16ac72d8139159605bc24481a9078638242ac86e682df3bac23d89350cf20bfc00482e30d0628ec4a28763070a3a144928aa907da05b44e285231c3e1fc209cc083027203fa0b2c39f0662191c1b8867306420cfc1b4865501fa24d41cb862f09ee1d8c17789450ab20dcc31c88671c12154a0a0c31d09020c943eb8351138a277c4374103952a001c4de8a91137e1e4c4e08c6f01563a6c57288531b020b6454b8e711dd62e742d78837120a1d04397882d139e10f46a080c90906291c51985fd15c6194453e8159074a289433b889909660c9476d84850f4e396c081855b083e12fc1b788ca82070e7c06087d3190605942b8833f0cc6341c120838701fa1b8c49a81a901f1001e0558ae510a62e7400389050e8220ec4168483060e2b8a003c2d9152e2e74571888714fa056433b89f304321cec39880070be619942994007817e33d44358c6f0662191c19082d9173a2b8c0ac82190e621cec39e8a7d0cee12cc44388070a0202ac5728d81152a0a6c7048337046e171c0038a9715ca02ac5718a7d05b219dc10c873b173a056439889f3046e18ac2e38cf510d631bc19886470642360444388070536382419b84b3056e3a6c4298e711dd601044b580ef020615ec2cd8e5b0f1e35040cc8571067e1d6476d816f04aa092c29a831703e6211c13480fd109624d409c862d15960c1433c863705fe0504004821b0e260b8a0b7c46300821cf453e8887056e))) (q (ReplayFast.packedGroup 6 0x4bc0f7409b803a006410781a080eb2b8422e80ca80a71d1c134404b815e095a013c55b09621c7200fce710cd239e41c2894506ee0dcc3fd87270c49001e1ab88ea80072b942e7804b15ca000c22e83b1054d000e0038ad915c2007c0018adc803f2b941a180268007001c56c801f00962b945718ae105b22e740ac800300a6032442f8a7d034e0adc104803903b6077c2a389f714ba27cc431802480a7140453e8e5b1db6069c74d8d8100423504684820d19ea2a5c7388eeb013624940298ae5096627cc431897518de320c3e9822502c9014e05a83348007012c00f8ae5000e2b645718ae110be29f476d81a71d3636040108d411a120c8c16e8571067e1e7c10682b719ea0b6454b8eeb173a16bc0298347116a02dc0138e0900ea02e43ac89830006004c10480390952077c2598a5d0dd2112431588ad101e0c9402f40b9800e2b64025801f15ca069c5708053068e02dc2808ae310be396c76d8e9b1b0200846a08d0906460b742b8833f0f3e083467a8a971ce2382404d80750eb2249437180fd126a2a5c4928e5b15c23b6c57282d91ce23bac2d784890ec625141b98a3b10ce19fc73c82ff1552002420682e31c3e1a0c18e84811df221bc1e380d50281009e57281a70ab6009c37340b795ca156c0138720813714e4572407595aa0dc46418c6f096a1b4c36b843680a72b9400380530096007c572800715b22b8c570885f14fa069c6c080211a82342419182dd0ae20cfc3cf82b705b22a5c7758a9515222e742d7803d041200e40ef81db02ea059c2a383fb0b9a12cc52e807515c2217c53e8ad9034e156c18e848106a21704192850505f6289451582c90e8a065c2b7882280eb01d40108d410eba355402d8521071901d603a844f00620bea03ace090eb22b8476d8ae315ca3a6c02f879b16be128448340538a721404025801f15ca001c56c8ae315c2217c72d8edb034e156c74d820d05ba33d40108d411a12360416c8a971ce23bac2d7892500a6001c56c802715c1014e2da854502820c8c3cf8571067e38243ac80fd126a387c0a88763015625141e4837318de219c1b886ec80972b8c0038ad905b22a5c5ce85af0096246c0d9815915ca03544f988cf0ab6069c2da85450a8e2b7445988010daa17bc24888fb017e14e438283cf00ea03d405b82fa8097001c15b8a970b5e2b84044845d017e03dc1d6853915c9011e56e8e090a020b8200fc01f15c900c61ac81bb008d009e05a80d4803f001c56c8a97173a16bc05f84850b92007c044845d076214343ea87a704ba009c01a83410b8a00c456c855b002a05f405b8263076e026c10889e30a5a0fe2018c3ad074e035c029883d01c5009e5ce8a97090a02fc00f87a704ba0ec42d787d508ba001c56c8089019a009c0be83ad074e012c029878701720b240b182bd104a1af43948183000200c2013ca97000e121405f801f0f4e0ec42d780cd0faa11740448027057a03fc29c83a6804f001c56c8b9d152e121405f801f0f4e09742d7845d0112156c0768ad900a6009c16581bd03f903b629c83ac81c70b2423940d787621f5405f87f90759033656e88b3173a2a4403d86b1136e187445b84b90e6a10cc1fa84bd05522b8a00fc00715b22b840248d8105b22a5c2d7801f078e114474d80d5019a204c35986b70c522b8a066cd0915b200846a0800b0646320c34f8571067e0e6405f8137078a3bac06680b705f6188c01a8d551db61d74565805e803f2d7c0038ad90ab6007c0038ad9034d007e5708a97090a02fc0038ad905b22e742d78ae3016a29f40ac8335096627cc1ca80d7152e0e5424280bf15b22e742d7825d119e04dc0b1801f01e9035e22b881f0c622b74266897f110e03d401240d585b212cc49540cd87820f1424280bf0ab604ec018893703060ff427540b795b2156c2588183036a068a003cae516be001a058c3310eba2a8c6a081e506e102ae558846f01f1029e1a283210b1e350406040638d9e0802003cae50162001c56e845f00c6032415b85450b0e00fc1b680a30d8e235436683c7076204a457140a38d3a220c2db4063973a214c0038add08be02c457289930b8e1d0415e8545007e076c2d38061817e1272003c00715c5010e1cf8647067a065419f805f130607fc0f28d4080570adc01c802b1009001e0558ae5000e11741d882a6800f001c39c8ae10e76210c4438a7d05b22e7405f8199014600944e081fa804b04ec01c82b710c220142328806800f214c5ce8ad3019a33d443582b715c2221c53e8e5b0a0202c40558e9b15ca214c6c082d9152e39c47758b9d0b5e001c0128ae110a60b645ce84710d461a4c35982c70c51009640e882502b21a4c44c86b30c0a1c644f981250afe17842ff862918de272c6a087f703e20cc440f80c10f3e15c424282c71c120cfc23185c90eb203f40308485056e2b84443831d06aa1024012812310c217c404580430a3e029c07d40619c3e05443b1894506ee0dcc4338e79155210340308063086e01044a1842105fa0b9c114809f1119018667a8331056e346c05386e306a60dc40ee81a71a0d001e5708ae500c211c44e082c7000e00e409d880480c32a5c058810d124a033467a886b1906046432383210156121457088871cb61f4c74d8ae510a6360416c8e711dd62e742d785550b921714412821918de190c1e381f1058e) (q (ReplayFast.packedGroup 6 0x11740018451034e01c42c5818f1dd612cc2ad85b50a8e10dc2cb81eb060227f447c832d010a3bec33c82ff00120b8c3418a3b05a22aa420689f90eba14f46aa407986ba01d41f2830101c21bdc0368547086e2b04369845501dd01b615b81a709be1eaa01bc7b90e9e0972011c7b90006246c14385bf15c5007600e8adb15c6172c43f401d95c600741198ae7124e08d42df85af030e008c00e822f04621bac01b801d046a08cc2ad8ae7124e16fc1178231056e069c3a984d300ca1b74570845d0b8a1c94274839d12ae0f4406786df07ce0f844c4811b13e616d408b84550b9214dc43882e4806f069456e402395be0d4441c84e8803b114c2e5844b08a2110c22a8037003a00842ad8187004601b457140238b9e0adc0d38add0b0e01242a2803f0de60db40f0816d04ce028c34c8023094e1292036cae7124e0adc269875309b61e1c13380af00ca224c2bc890880cb2b9c36e88b313a220343af83890d7e1f0454e4049856e069c56e804902da2292024cadd0b0e18ea01bc02115c60adc009801b003201941408187059a024c4cd881504f615cc43f402d943222742bd402795c201b44b885930151007601082b71336249c00e80130032006c04187ff00ca1454225807915be17240c381850ac20d441a782b7034e098c4ab88390632167c14e880b07060b4c0e8854308aa110c066401d8192061456f8351133617240c3834f034e00b456f83511336249c0c38561069e2b8c065895708962b7c189801d0706009c06f867b0af2145453e83bf117100b637980370072013c10182c1005a022403e8ae104c6012441c882903b6167c23b84d6805b112c56f804f007215841a782b706fa20a401683030886041201bc02104ce13640b6803715c501e6061845100f10336079810481972b7c18981870b5a234a01bc4d3006d032656f8561009a02fc06c8057059a04d40bd403795ba00fc2c3805d056e15142e781a703c21bcc3ff8233006e2b9a038c0710b1502463108090818f2b7456f85011c3e382473887ad0cba0dd4245841c817b0f641ef8842816f040c05b897d0f2502e62e78ae4816f040c33540af9346038436f40ad95ce1ee404783b5134502a633880fe814b071c24b408f811e2b9a04ac5710cc5023e001891c81032b9c53e88430ba901ce57387b90006246c2df40638a8a270a025cae500061ee402585cb129e0f1c2df8ae280971d3c00187b900c62b942e5804b15b2224457186e9126216fa038c5150a0622c4571406380061ee42c5804b15b202240388063055e0aac439406380962b64038808900061ee42c5889100e61ce415b816d0f4a02cc03483f500c61742039c7b900962b6444880710112000c2c58853104a0af443980b300d2018c19983f50e3226940ba825701ca0a62038c7b900061d3c12485f71122174c497893107ea1f34398864e80d302940478256809700840258ae480c716042be84ee8097172c044856100aa012c3dc800300c605f403485150b2a162c2818ae3096627cc1fa818b07f216a416f80bd112214e2034c7b90ac205f403482bd055e2312034c057003a00640018ae30b7e24bc4988873052614e439888a680c701543dc8003134216fc571405595ca1ee4001834f0b9622a41e385bf15c5012e42a87b900960154572807101921e5a02ac0210112018c034804b0f7201541e3894f15c901a62b9857d10e5015600185bf15c5012e03187b9000601cc3dc885500421aec038808902fa15944978931063a012c25984d107f202b413082ab15ca1c3429c404b863a1ee442a80210d7601c4031808902fa159440480b309e22b9425884af0372018c3dc880913c2159457185a90b3a24c449783c7004202240be88730096015412e870d09ba04440b685430a6e031c083806880e7168c2df8ae280e30af4157882280d3119c4d14055854a08e402a404b8152012a031c31d004205f42b287bf09da12cc04488550f72000c2c580b3057a0abc41187dd15ca03243cb402787020de4073400380062b7c54b8481063a16bc03180270812048c0f78ae4804f0ec45708027139629f4571406395ca02042d78a9700062b7c18e8069017e12040138559069e07bc15c84fd06f2255c23483ad09ea2b8407484e700c6099c17d812100e201cc20589cb0a2a2a0c12d40818b5e2a5c0018adf063a01a45728559061e0d3c27e8956804f009c5724069878a2aea031cadf091a0b6c4448266804f173c0018adf069e16bc54b800315be12cc1878325063a018c01380ae80c716bc5ce8a970006297404080b714ae2a5456c885315be12cc192830f0ab20c74240837909ce099c1d88ae1087e018c56f84b3064a0c3c2ac831d0902139c3ef81ef087e0ec457080590312032404a828900d2064457186e903362b1442440698c3220942608601057a07d40348a1710f6221c527854b13e902561e283c10fd5018e4d3844f057a2b8c443806300d102060018adf096616bc54b8325061e0c740408ad9004e02ba040cae300062b7c56e833b096616bc54b8559173a27cc4f880810b9e264c373408180ba2b7c56e833b061e1f7c2ac831d09020e0c326838b0192218c1c983c1078a172404a891909f61714040840b056601cc038813304bd02de259800315be16bc05b832515c902de0018adf063a03a45728559069e0ae2057cadf063a) (ReplayFast.packedGroup 6 0x2b9a061c11f15cd02ee0fd8ae681671f6c57340af8bbe2b9a056c57f15cd02a64008ae68147247c573409b845a2b9a049c5b315cd02361638ae681170f6457340878f1e2b9a042c84315cd01fe2928ae680fb18c4573407b896a2b9a03cc9f115cd01de4918ae680eb2a4c573407394be2b9a038c7c315cd01b64908ae680d3246c573406593e62b9a031c39f0b861e6423e80c10042350201ac34308be00d402bc2fb120d013e2e58ae480770b5c4ba40378e8206b417c402d8f72214c40e401d8aee057200dc43515cd003e09d803a800328dc2e5800115c601cc56d8a7d001d00460a58149058500062e58ae1076200b400087b9000616fc5714001890a2b6c5718001017e0adc570845d011203dc016801100d2259400d850280032b8405f85c9056e117404480f715b601dc2e7802d0022028400e8ad9119201a426380010036118439583350b5a099c4f889f3081e233c0bf86fd0046106c20b815300661d04525402d878e02fc0168a3712361ee45308ae115b611740448485056e03dc00d402d809e02fc008819d13420f1c050801d15b2246c497892715c21cc422e84850b96173c35180370b8e0b244298411027e2b6c09e8069119200041d385ad0059013e2e58ae68023172c573801d15b2015c0088adb10a61ee4001804f0a0501363a485c68023027c02b8485017e172c573801d15b20adc2e7800f15c211741d8808901ee006c008892f124e24c439888c90a36131c230802304cd004600e8ad90b962b9c05f85cf00b6015c000872b001e2b8422e83b10022027c24283350a0606143f5874315c6098c459876b13e609ac39288cf04ca1bbc1944011856e2b8404480f715ba00fc3fe88bd13d20be44508010805b02fc15b845d011203dc24285c90762016c395809f099222bc274841b0066135c5598874804716b4325401b95c2022415b809f15ce22841e5877504ce036c10a40118e5e01ea007c00f10be2b8a007cae71236006c281801d08a60adc2e7805b00021cac0c287eb04c600cc05f87b1005e008c1a585ad013e121456c8011001e2b8c077802c8037007422982b70b9e016c000872b030a1fac1318033017e1ec40178023069609ac2d68ae71236027c2428435000e21ec026801b15c602ec016404d817e099c3ba849d085e18c4571402d805a019425d40238b5a2b9c48d80bf15b20c040118315002208d43dc87af000e09cc13383db0eea10bc2bd402395ce246c24280bf08a20c0404f870f042a0f5c4b8857a802316b4573891b013e121405f85030006003c4a189ed04ce043c247400f92361bbc4d88a2312b60232003c2350f7209fa000c2b7017e2b9c22980630002246c00787b9009a022c044801107820c040034011899e1b0c23686d913622b742c3803f0146205c13f400f87820044007805b013e121405f8ae7066a140c25985af0006244c18d8701042a09fc4ad830101c20f5c2fa860b0931000603183c100b6173c15b809f090a02fc573801d15b22b8422e808901ee01b4570800f0002249c49889a1059e1cc426380230b5a240446d406d80da22841e5877505da0f9a036c09f090a2b9c2d6850300060c6c306404d9236000415b80bf08a6007456c87c10f86228421a88cf0e62013415b809f090a02fc22e80f707961dd413382e9061a15e44b1404d80da03dc430845f15ba160c026406d92360adc24280bf00da246c1e0858715c60c344d684b713161644406886d12a6287a036c26715c61dd442f842f0059013623c804d15bd018e1e082b7013e121405f8ae708a62d14031823507820044007805b056e2b9c48d85090a0612cc2d7891306361c0420a895b06020f5c3388a0714121b92031cae108ba1714044846101ee16b403189270c89018e11a809f090a2b9c19a85030966000c18d80bb12c605fc3df841b082e054c44040578b962b9c02b806315c501a65738ae300c7145405f8a7f14b229f457082b708ba0ec412c8a4d015e181a02bc5cb15ce007456c8adb10a61ee40018ae30b7e013e497893113421cc4351404b835e03143d8401d803a28da018c0c500610076382801d15b6016c35a403790b21abc517402384c2136c0b383cb108a098c06783e8803b172c0118ae108ba02243dc800308a20adc0d380690f72000c57185bf003a00dc0118ae108ba1c1422881a7007e162455c806307d600f40438243079607dc131830300fd007656e807900462b8422e8089003a0d3c2b08481009610641dc80571415012e0118ae108a2117401b801d009612042b0834f0b9e0cac4cf89970f72000c0368547009e01c40c785d90b2e0c0447d808511c6126a027c481132e2b8422e808906ba01d41338301009e0c74581407995be0d3c240805705ed01a605f80f7026e01e44978931132e26844cf806900e2162c25985cf0ab616d444885470a8a1e8456e84190c2a03c41dc406980420adc570808908ba02fc07b85c5034e01d41f280e10836105c1e5816d016601a404d82570aa21ed439888530d4501e62df8ae280db2b8c57080890f72000c0d382d30b1602b41ae86f700d900762e787dd133e265c01b802315c21174044845100f200740118ae1091639c472e8e1f0a02382401b8cf510d600846a080c10642173c6c083370cb203f449787b912621c3416e8571067e05443b18edb06ce2b8c195899f132e)))) (q (q (ReplayFast.packedGroup 6 0x552008cae50b962b8c03a8e71009a2b7c02e85011c3e0084683813715c2050437f80510cb22ba43a789b300561f4c6418ae50e46396c6c08ad9110e01641e3807700d2026c04982a71d3633d4238801110b618140728c6f032a0cfc0a880c71dd6010c572801100422b6456f8a49026e2b8402c8069078e0a9c21d805d000608ec56d807f013e012c3a18290808703642e988b5031a14a42f68edb13f623e449a8efb0156005c02140118e9e0174572802b026e2b8402c8069078e0a9c23880f3013633d474d809300ee2b7c0108ad900ea39c44d9804d01e2140470f8d0702821bfc028865915d21f4c64187231cb63604043874f00ba2b94015813715c2016403483c7054e11c40798c830042341c04d8cf515aa172421d84630126382474d89b315be2b6403a8e71009a03c42808e1f02821bfc02886591cb636042d7800315b6111c04f88af024a0cfc008822b02a2031c1f7895d0ec610344a28aa9062239e44338eeb06e5021e06c85d31dd609ac45a836b18de065419f8151018e01fc429802d020e06343b18529128a3b6c4fd831114763bec086407f80ea04dc5708ae500b201a41e382a708762b6c04f86fc80b31d3c4d9813715c201d4738802115b201340788adf00ba140470f8d0702821bfc028865915d200ac5728e5b1b020cd44af848501c23bac0018c6f0b8a172456d8447070e027c19f801100fe17a433380e31092021c74d8213137e26f4050813715c2257c0018adb013e2b9403a8adf00ba121457489b3066a01fc2f48667109200840ac80d715b2292442d823b0146016402586fc814701d4026805d0042100c0f481c906161302050c6c10a5e02dc20283ef15420a8c4ae80fd0d1e2b3c0d4869513ce1d8c21c894511860c443f9837280ff01d409b8ae112be000c2428adb15ca027c13586fc80eb26cc0108ad9009a03c409b8ae115d22b9402e8adf127609f41de807512b603dc57180d7019a02cc3f6852f0c7a179a026c021026e2b8456c873b0e7202144af8ae515d201344ad80f701662b8a026c13715c2008456c873b0e7202144af800315b6027c5728485009a00cc37e404d826e396c3a78d810042341c56f8ae102822b6439d8739010a257c0018447067e2b940158c8300ba140470f86ff00a2196409a804d035217242e28eeb136601fc2a28ae31db6040c08281171df20b7c528407f826e00845708ae515b21cbc39d8739010a06f4494895f00062b6c04f8485017e2d7c2d78ae913662b8c08185e9020a199c12284bb056e1da2026cd5700421f4c56c805d027a31bc06a8ae280572b8c0108ad910b22b9409b8ae10b9603b4054845f01f226cc574815901462b6c015813715c20174572874f0b96028c56d89b302b2008456c885901da02a42a2803f16be17242e2869315d206f439c8731125202141d189750cce0d242598245057e013404380a1120621d446188c70aba10941d08485063e279a015c2b115a603ec485807f00ca06243a8803f11061514129852303aa00ac296852b0f3902a656f805d0a02387c0108d07026e2b840a086ff15ca1d3c2e580510cb23bac56c80a91d3617242e289b30d26396c6c08e0915c60564062840d1552028c223833f02a21eb41c2865b128a0c441b980e70e721cc404283a30cbe39c473c88670f061cb408b8eda81cf01743a78adf026e2b8457285cb01523a6c72d85011c3e38240a085c50b922b8c062840d15523bac0108ad91a0e1bfc02886591b02028c223833f02a21eb432d8385128a0c441b989b30d26039c35980b31ce239e44338e851d0e1e0c4c2872d022e3b6a051c9b302b2008456c813f014603fa028c74f1b020cdc0288e08818b00846838ad90e9e21640768cf501f231bc1b880e913661a4c5708d8102b2042c0108d0719ea0dc4574874f1366360456c80c500ca035c56d895d0ea20f1c092822b115d042e07d8975010a099409f82bf020a197c4ae8a67017e04e2074cae115d21d3c4d98d81127609f41de844101d201d4085895c828300846838ad907361a7c6378c8301f2172c572413f80422b6439c873b010a26cc00188f3010104f63a78d810042056a085c02115b21dcc085413b9366008456c8adb00060ffa085cae100422b6402e81ed137e042a09bcae500021d3209ac0011d35043633c810c82673974570848b026104be56d8d5711f9034e1b880d315a9048e3ae812282532b7405f845a824b027c2428512824727e405c8d8082430adc0b388dc823f0a0412b411b99ea21aa08cc2b704122b3208bce1f1c12031c0758935021d044633c8110821f19e408741118e0e0022087c709001104363418008804b02fc012410b8e662b82008c14502860042004c009009e0bfa083c24115b1037e14680de820b166c02e41038e9e17aa052c0a515b5037e23f80de81ff1d3c57540fb8e9e2a02025c359009503e63a7871515cd03de137805c81eb1be402e40f38d5a0172078c74f10a103b63a7881b15cd03a60e1805c81cf1d3c53a40e58e9e236a071c27100b90386337805c80a3014457340a7814e19f206fcd0715b221a40e640098012013c17140db95ce1f0c388403b80762b9a003c00715cd02f605e8ae6805b00b457340d989fe2b9a001c00315cd035e1e68ae681ab121c57340cf82162b9a066c59115cd032e2a68ae681931b7457340c5824a) (q (ReplayFast.packedGroup 6 0x2b941a780bf09621e5c57080cb06aa011a024cae30042012457080cb15ca15641a786a106aa011e0008021013e0bec0234049800202fc3cb8ae4808f2bf403e8056807b2b7422f80bf0a460adc536803f02da1274133403b86d6006c07c402d80023a6a010cae50b9e008456d8ae5000200b41a7803d078e00ec56c804711522b82023c0cd00ee01b431a403d95b62b8c066800301f500ee56d8ae500aa00b60238ae3004200b456d80cd000603ec0f3803d00762b6402f8634807b011c5718adb019a000c07d81e700922b94010800115ba00f402e88be808f2b8c56d804715b200f600080bf019a000c07d8ae5039602d4570403b819a000c07d83c715ca15140d3803b01aa023c28a803c808f012456d8ae3008e033400180818002117c48383c701f5017e01f800108be2b6c4298049056e2b8c5728021019a09b4355806100ba00da023c04915c62b94010800115ba017456f8add00420dac5718adb15ca00040668003008e057c0408ae108ba0ec4153405d817e121420081cb15c202dc42f80ba80932d7c572404795b6214c56e8ae30042033400185830e621c6405681bf008e157c36986c91041011e36686d7104d00ee259855b0b6900865718adb005a01746838ae50002355463780211a8233d44d580b1008e360438280bf13f210ac3a3886b0662191c45d833f1d360154396809501223b6c02f8adb005a01746838ae51aaa31bc67a89ab0162011c6c08d09043601544fc842b00922b7c064803b010d017e24287a71dd6017a023cadb15ca00040668ae3090a02fc02387a715c202dc07b408790a6033435180f10e76026a023c00100ba341c016808915be2b8c56d8ae5017e023476d8501090a360467a886b18de0cc432388bb067e387c58680471aaa029c1b486551d3639c404387a706ea38245708e5b126a03ac03789451cf200244338e851d0e1e0c4c2872d1dd6045a043cae5034e0334001854501f602d4043409189260d0c4b6408d95ba0124041829a811301745728d0715b6015657180cd0002000c02a80fb15c20f1c4a74055819a000c57180b501f5011e02e8d07005a2b6c0668003008e387c1a8805508be00fc19c86fb15ca069c090854504c60b4c06a809080ab011c70f8d81005a33d44358c6f0662191c45d833f000238242448e5b15ca02fc3cb40479b0200b467a886b18de0cc432388bb067e000456d81b11cb601546c0802d19ea21ac63783310c8e22ec19f81b11cb62c3405f87fd008d015656f805480bb000402e8ae115ca02fc0e54087819a000c07d83c70ab62b84044845d056e16d426f84b30a3a162c145405d95ca0174637800115b603340018ae301f60f1c0438e5b08ba0a9a043cadb019a000c06a806501f602140438693016a2b62043cadb005a3b6c06680b701ee39c4775800301f6360467a886b0662191c45d833f1aaa029c1b48371011a19546a080011d36320c3e9809305e6382424480fd00a23be477d879b0dc224d42888a290a1e1fdc30f81d30ec615b4043408d9a8200b467a83311b020b9c10686e2809b350463787d3190619040268ad880bb2b94008800115b60334001805d15c2253c1e380fb15c5017656d8003017e017422e808d01c101760008adb00422b6442980cd0006158c07080f300ee01b439880e501d201740ab80a5038a19240df83610d8901760108ad915b6000c070806d10a601dc39880e5017e023414a809301fe0174066808508620634081866d0fea180c0e080f515c5040e26a810315c503a656d8853000625d436d80a4805b2b940828ae1017e2b6c066800315c602dc2b180b301d2019403b808d010a041c394810903261edc0168ad8820f02fc0468093010a2b7445a8108820b2b9400080bf0395040e5398adc81232b841a08ae4810f0c9c4a2808680a702440b580528003000457240a38d4e18bc0bc807e80d7264405140638f32018c0608c6f133a129c641404f809e01aa06dc04f01b50236027808c8077013c01d40ff809e04ea003c04f000d0156027805515cd02f602780bc811f013c047402d809e00b2040c04f0101036602780d88007013c001401f809e007a055c04f0155017e027805e81fb013c36540cf809e033a07dc04f0b7d03e602785268197013c06540f7809e1102064c04f0191030e02780c28177013c05d40f3809e09f2078c04f0bc502be02780ae815b013c05640ed809e2a72074c04f02b1039e027812a81c7013c38140b5809e02d45734093809e024a070c04f12bd022e027808a810b013c04240d7809e17a203ec04f00f90356027851680f7013c03d401b809e006a03cc04f00f101de027807680e7013c03940cd809e0fca038c04f00e10316027893a80db013c0364065809e019205bc04f129102ce02785028153013c19a40a38cb604ca050c34d0541026e3988612809b026c0b8804c813731bc6418d07053e051c533403d834e2b84044803f07d600f41f14087854200261c784ab0d0a002203fc3850ad62b82002ccf510d6341c56c847d143612540028c6e80cf2b643978d070d3e258403340759c3e3a6c3088aaf0cc224d433c80090d0628ec4a283851552072c72d406b8b5e000c03584f280d3141c2ed40598106047a029ce710c4205a2028c47b13b604c2026cd0715b20a7c0298a2080870cc404c8c6e80572b64435833104ea) (ReplayFast.packedGroup 6 0x23403b80a5001a26440358177004a010404e80a101de044472d8089013500362dd805e80030194018897519ea173c00b8d5700062b6442c81ad0052208c136804300c6004c0018d07018a005c3cc85cf1b020cfc0608ad900621a4c00080850045000600e85af00ca25d401480db0016038415b801510b201a405f808d13220004006803b0d120ad44a3895b00f90006051826d0dd63bac15b80bf00062b6476d800700b2121401b8ae30002017201bc037036e033c0198942806f00b4023811680272b7401e845f002600da01ac017000a000c05c82b7017e2b6401a808d002e005405f804b1552038c72d404b9db6005c00a808d0006341c00580c50f32173c6c0833f01c201ac04e899100fe026c00480a3016a0164056804f04d606bc02580d1024e073c03c892501ae39e47388039019202c2027c48500b2016c0db8057007201f44ad80ae806b2b741a18007012600fc01a8001025100d6057895b016d00160018d07018a1e642e78d81067e02f406080051c1100ae56e845f0686015a00bc00315b2033404085cf0d25005603380031a0e03143cc80bf00162b6476d801519ea173c43580511b0203840718e5b002e02fc00a8cf501c6173c6c080351aae000c56c8d07007200ec0278ae300f600ac02f404f98de018c1b880df01563824069829b0ee61df4027809e815701b455740179ce2001c70480c701aa037c04e80831436005c3be8eeb0155019e56e8e0b01be00160018ad9000e117c05f82b70b9e00fc6c0849d000a020a00ac5cf0116000c56c8d8100ce039c00a8ae281cf020c0038e0901bd029e0538ae2804f009c571406f808e01ba026c01100990396571805f020e008a03ac001008e01d401140db81b6008a071c0010395015e00080568107020c09740c7808e031a047c07b011d02ae0118ae3005a02aa012c07b0049002e041800a812b011c041809481c3011c1cc40df80da103206ec08301be008206cc05f0046133457140d7805a219a06ac04702a1034e0418696819f1cb457140c995c6032402f40bb80f602ea065c047069903160418322818301b458640bd80da1eb205cc02310be2b8a05bc07b0af502d62d680208167259c02f40b180f6039a057c07b01c502b626580208127024c01140a9810615c2045c08b004502961b5805e8147061401040a188de2b8a04fc07b140d02760168934813700b44a2409987be017a02dc05b0041025e06b8ae281231634011408d8a02017a03ec07d15c5021e4e0802280f305fc0104077916a017a034c63f00bd019603c8ae280b3027c010404f8756008a022c96f004500e60628022806b008c4438ae280630194571401d80f602ca006c9dd00bd000e0fc8023001a12cc00180cd0ac500360068add0002008c57180210126029c01a85ad0b410036006801d004600840008ae300f6060402d86eb0b9201dc1e381a7110e14844e481870ab60c0c135803311e21c842e2847501ae04b4034401d80462b8c0088021001a069c15b8887030e156c2da85470a6e150c022802300422b8c443800d003a01e402c80210b92069c2ad85b50a8614dc0c385af009e037401c8031139100e6010893f098e00e4283814f012e108c1af405981f6006c13589c8808b02bc08c85c9050623c44e485ad062a00cc26381df008a1e740898058808b00840d382b713920114046401d8042004403d81a70ab616d42a382b701c612a42ed89f7009e24fc50e823501510036010800d010e02442d78003003a0b2442c809c81232b8c03d805f004600341ef80bd01c601e400d80b2810f061c010401d95c6008c02f80210116173c05e83df00aa035c00e82648077017c0118ae3019200ea040cae30046000c053807701b101ee57180b70045018e0418087024501466c08051067d011601082070de6082c04b8423008901460418d0710d603043cc857108fa1a7c1c88c6f1906034c04c807a808b053c1af400580be019c002403d95ba0d0c01e4023800202fc57081cb15c90066036805f008e00b45578101014625140508008802b017c42c8055019d001e0238087010601b40168021014a1cbc2e7800710b22c740408d57065e3604031833f07323bac76d8ae30b5a024472d8ae11ce2117c05f809f03f2003c033812f0362014449a80ab0f0a06240e78115100a00fa003c0470106021c01080811aae0cbc2e78d8100c60cfc1cc80a50e5e3bac76d85ad012239c40068d0700ce011400a80190046001c56586050d72026a022c02101222b84049809f090a02fc57180b70b5a117c15b803f10be1bf424e80450af5020657183430006033404040a581222b8457180b710be0292053c003019a03ea052c021000200fc2a282b7024216b4570834308be02fc242809f054e024c24e80570af616ac3bc80d109c5026e041805f00da00440168e5b15c2355c09780fd0362382c0288501126a1a6c08740918002117c1d882a6811b00cc0ef406381061e64031811b0181003601081870ab6027c02d82cd001a04744ab82ac81132aa403f4087893e0082041cd410023011c008406d808e387a02fcadf008d00e60a68020804f009c0418aca804f008457080b7018a0adc05f803915c202dc06282b7017e25c4013807d0ce21c2c56540398eea2b2c39680390e6d015603883628093010c05c8820808f00040108ae30092))) (q (q (ReplayFast.packedGroup 4 0x3140008c83092a02a42e78d81067e382405e8ad915ba02340068cf515aa025415b80bf0fa63b6c63780dd01be2644035809d00263b6c56e808d0006341c06280011906125405485cf1b020cfc70480bd012a003467a8ad50fa62b6463780dd01be01ac04e80b9017e00e404880a7004a3bac6ab804d00160062009ce7100a6016424280e30136004c72d8009006601bc00c89431cf2005406b88ff10f10056008829e80271bf4010400d8006000464184951a0e03142e78d81012a02a419f80b9017e1f4c56c8edb0b7a3bac00680031dd62b642de80011906125468380c50b9e360404a80b9056e02fc76d845f000e024c01f8091014e018400280830026173c0018ad90126029c22f82b7007e0184003834301461cbc05f803b0186161c015826b035e005401780b5046a09fc1334015804603b45714013804a0b1435c8027016e034c02280b300e9003656e8e0901b2023404580bd18de1ae407280dd014e009406f80d3132201ac065809d001a0064048800a801b008c016801f00bd002e72d80750ad22b2a000c00315b221642e7803500020154051809704d60264015400199ea000c683800b018a005c3cc85cf1b020cfc07080b9002a355c56c8859017e3b6c01880651dd625d4051800100e201cc00d873104d6012403180c10056) (ReplayFast.packedGroup 2 0x2401f82b708be01842a28343001a0762004c0031a0e0004641800d19ea2b5424a80c50b9e360404a80a9067e02e405f8ad91db62b74704808d001600ec05280871ce2031c071809d1cb602ec06a8097011e355c041800900da0d92004c06f0032026c73c8009002214fc011400981ae0022005c0031a0e)) (q (ReplayFast.packedGroup 1 0x464184950172173c6c08095001a33d4004845f000e024c04880a71dd6355c00280830016023401d800f058a013401380748017002400681210056) (ReplayFast.packedGroup 0 0x5728edb00062b6468380c5017e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000440000000000800000000000000080000900880000000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000440000000000800000000000000080000900880000000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000440000000000800000000000000080000900880000000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 87, 91, 100, 103, 123, 187, 230, 234, 250] 0x4000440000000000800000000000000080000900880000000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da394668ad)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148860)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f87d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca334628c3)) (.fork (leaf 0x102169) (leaf 0x11b806))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1d239c63867)) (.fork (leaf 0x1822844f821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14d693524)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x168eca592)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14b68f28a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394718c5)) (.fork (leaf 0x17e2844f89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1656c3298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x5a034))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c63857)) (.fork (leaf 0x20220438861) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x150e9a28c)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21642a849) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14f86e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15eeb6294)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15687c)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1422644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc6b877))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10d1e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c8e8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10a16d) (leaf 0x120890))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345686d)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1141a1) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14e8ec)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4294)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c691520)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14d8ea)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f851) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x15a6ad292)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 48 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xf61742d853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227c4c821) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x160eba296)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1181d9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1942682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3945686d)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x155ea4290)) (leaf 0x1762d459833)) (.fork (leaf 0x1b617c2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043f861) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1468dc)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x18e31461883)) (.fork (leaf 0xd219c32829) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1696cb594)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c698cb)) (.fork (leaf 0x14224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x181efc2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14be9051e)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea394718c5)) (.fork (leaf 0x14227c4b81f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x165ec4298)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17aeee2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 44 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1478de)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1822844f899) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16f6d729e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14b8e6)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x109145) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x1762dc59893)) (.fork (leaf 0xb614c2581b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043c861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1662ac51883) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1ca19431825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14fe9828c)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642a849) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16c6d129c)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5582b) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5294)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21742681d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1857032aa)) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ce92522)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1686c9590)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e859) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x114a27)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e31c61847)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153ea028e)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1508f0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2b81f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e29c4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1626bd296)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2d857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3946686d)) (.fork (leaf 0x1131a7) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1488e0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x104169) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x173ee02a0)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14685c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b23544a855)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1696cb29a)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15ceb2294)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 49 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14be9028a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4d81f) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x20220430841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc558a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14785e)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10c17b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21e434867) (leaf 0x11a804))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14f8ee)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15eeb656a)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1646c1580)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x87))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043e841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c629c51883) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14f69752c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16bed029c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15deb4566)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14ce9228a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1686c929a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104139) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x150870)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x160eba572)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc217c2b84f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x14c868)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3746d8d3)) (.fork (leaf 0x11218d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120810))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1566a5290)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x85))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1121a1) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14ee9628c)) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14e86c)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x16224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da374668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15d6b3564)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b859)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x15587a)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14c69128a)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8bd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x165ec4586)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842f859) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x159eac556)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x153876)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5588f) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15269d28e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f899) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16fed829e)) (leaf 0x1171b9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1606b9296)) (leaf 0x1722dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x10c145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 46 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d897) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x164ec2582)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15069928c)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c631c61883)) (.fork (leaf 0xf21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x16ced229c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2fc578ab) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d69328a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239452865)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x168eca29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14a864)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1546a128e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c63857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c48821) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x10813f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x161ebc296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110e20b85e90811110660f8bd7170e30e221fc009184a2e445fe8c3a88732f545f98422886b229420f442d91d223ac6324427939a34444e84423979a347c5e4442196062c1416e441f93ba275c177441d8d0227744dd4411894a171a200cacb158a31921ffc32f05a901fe03f8864811f023c11f43fb8ef22c143a843f7822e046417043eb87720edc16a427798ae28bc13b8a3287d3174c43243e7989a11bc03e80ec87073134237808301d90df61be838305c10f5e880911086af0d5c7a243d586ae3d0a1e6c3571e810f2e1ab8f3e87930d5c79e431d863a39621e3c31d1cad0ef618e8e5487770c7472943b5863a3942190c3211c950ece1908e4887630c8472343af864239121d6c3211c850c961928e2c87570c9471543a9864a38a21d2c3251c4d0e661928e24872f0d946e6439586ca372a1c3c3651b910e161b28dc686f70cdc6d5434b8696366a1bcc34b1b310d561aa8d8c86db0d546c543279afa0db41938d6e86ef0db46b5416f989205ba0a8cc4502a10156624805486e7283c56f8ab686e3203c66e880c86df1cec39e8c6480ef01dc16a43579e72000479d4341912a225c44c889b05de0cf64f989f518c90ace62982b30efa2222196c2f51406286c62b807d00f10bee1ce841505f6103204bc6e1012e314a192ce21061e388a190ce3f1c8205b63bf816d18a50c7e7178c911c610c7672683131c9d03e607c8df68017002c7038df7063e002c1ad83651c0e0c746de8dcd1bbe002c7048de71be10c7e6e88c8b1ba50c766fb8db318fe36d2005c36f06420d946e7835b1b820d5c6d8834b1b420d0418f8325065a0cf418e800b221e4434698400b801634fa18ec31d1a990cf619e8d56865b0cb46b24325864a35d218fc31f1b090d061a08d9286430d941ad833706960d546f18de51ba637346de8dbf1b6a36b46cd8d8d06e20c9c1908d6d1ade35a46ae81791ab50dc66be87171af10dbe6f38df486db0db46ac82f11ab50db61908d5c86cb370c1888dc486b70cdc1ab8dae866f0d6c1b28337064e0c846bf8d811af235b46b78d691aba05dc6ad436586aa363a1adc34b1b390d5e1ab8355068236421abc34b1b3d0d566c380031b110d2e6ca82f51b2d0d0618f83371b050c7e192831f1ae50c9619683251ac50cb619e832d1aa90cf619e8341221a442c6974341801634f219ec31d1a950cde18f83271ae10c7e192831f1ac10c9619683251aa50cb61968337221644246964337801634ea196c31d1a910c9e18f83211abd0c7e192831f1aa10c9619283272212441c6954327801634e2192c31d1a8d0c8618f8d4f06420c9488291031a4d0c960058d3486430c746a1431f863e0c8488391051a510c860058d36863f351418ecc491a81002e6228d328013002466a800a86370024669800a86330024668800a862f0024667800a862b0024662800a800f0024657800a800b001463a8006862700146398006862300146388006800700146378006800300046368002861f0004635800285eb0004634800285e30004633800285df312c6238c6085c331246228c5e85bb311c6258c5c85ab31146248c5a85a7002c621800885a3002c6208008859f002c61f8008859b002c61e8008859330dc00542c79832002a162cc1500150aee609800a85732bcc00542b795e2002a151c979000d0a564bb800684f725d4003427992e6001a13bc971000d09d64b7800684e725b4003427192d6001a137c969000d09b64b3800684d724bc00142699242002a133c91f0015099648d800a84c71e5c003425f8f2a001a12ec793000d096e3c8800684b31e34003424b8f16001a122c789000d090e3c3800684731e1400342378e9e000a11ac6fb000d08c637c8006845f1bdc00342278dea001a10fc6f3000d085e378800683bf1bbc00341bb8dda001a0dcc6eb000d06de3748006836b1ad400141b38d66000a0d8c6af000d06a6356800683331aac00341878d52001a0c2c6a7000d060e351800683031a84003417f8cee000a0bec675000505ee339800282f319bc00141778cda000a0bac0070cd600120aac0070cd200120a7c0070cce001209fc0070cca001209ec0070cc6001209dc0070cc2001209cc0030cbe000209bc0030cba000209ac0030cb60002099c0030cb20002090c0030cae0002088c0030caa0002087c0090ca2002a085c0090c9a002a084c0090c92002a083c0090c86002a082c63d001103f631d800881d3127c00440e789360022072c3210009038618f800481af0c7400240d1862e0012067c3150009032e1898004818f0c4400240c585aa000205fc2d3000102ee1678000815f0b3400040ab85920022054c2c70011029e0c38004814b061400240a383060012050c1810009027e0bf8004813b05f4002409b82f6001204cc1770009021609f800080ef04f4000407582720002039c137000101c609a800080df02a4002406b814e0012034c0a10009019e04f800480cb026c002406380ee0002030c0750001017e039800080bb01c4000405b80ce0012015c065000900a60318004804f0184002402580ba0012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30ea360c86518a118fe5908c588a5f0a0c62a4285850a3152224c44918a914a617a86c08913002431f43a98a5214bc631438798a6225c24443559a2a26ea05bc3a9016e385470b8e0d1c16379c626811f1bee37ec6f583551ba21c246e940b7870e37dc3728c4d1bce37ac1aa8dd1016e374a37ac339067e0b521adc5fd02d60d6a379cab71a2a2af2378ce8f10363a42236c46d18b11bbe573897f13a11bb625782d48dd7002430d863e8cf30bc44c086990cf11ba62b28cbd0ac51a2e3458d7a870f0e1c6ff44fb89f64352373c4fb21a51b961c38e008ce319c46d346698cd236da371cc53012a0ad411f46e198ae252c56a8a2e8da30c443648a810df91b3e770889d1dc51b2e2ba859b09461592362cff914c23fea35fc9bd007e313235ec82504120bbc35dc00505c11ae678f82ab1e391ade7778ef11dc23b8c76a8cab1d991ad67d489df1f551ace4438c528d5f31340768c8301d51ab6000839d0ccd1aae185851a8d53314c2fe808d047d1a9e25c86a58b321a82331c41f0cc60bba351cbd717aa3192350c56519721572172cc5905ca148c279469f8d96313407a8c7901e11a362fe823e88ab314c36f84548c8f19fc4db42ab98aa0aac4878c528993315414785b284ff3154147827f072b086c10c82d486f71b7c39343658efa20121adc5a70c8d0cde1788678864b314c3ba889711150c862648c52863f281450082dc863b105c2098c6281f33ea41c78faa81a72aec68c8ab680170c7c346831d06420d2c71e8325072a0dec005833706b60d9470e8e0b1c3e37446f380f91ba2382c6d180d3189903e66d58dbf01f2374c706870f1b6903e66e68dbb1b9637846f880f91c050dee1bd8ddb1bce37ba1cacde7072a37c4702800b1c3d1a360ce8e66863f39ec73c868d063e39aa346c34b1c720ecc1e383ab833a39921a5c3ab0d1a0e1c702834b072a37ca346ce1b070e37fc6fb8e191c1a323470543878696379c6f74355864e375a1a5c32706f63772193c3870d1a1a7c1a583550d160c9a34fc6711b511a363348db88d1735dc34e8d788d0f3cac0038f2c8d0b3d940028f668d073dcc4c58f748cef40cc57790348ceb19d462c90a91706429a33ad0a70aee42a227dc4fb21a2190c86744fb89f63162339d0f1063643ca1cbd0f9001243ea1cac37b1bc20e5c334835b1b790dee1ca86730ce20dea339c6691b7519c66d18c511b4a020c626419d9cb6067472e466f9eb20c347ab423f847e314a336c46505ba261c55b466b98a22f6c3b188648cd336cc04b8db48ccf0c1419c82d68ccb3164139826d1641198e4a289be8cc3226444b841e8cbf31443b18c5117b623b4435465d90d6314232dc9e705dd19666288bdd10cd090e843852d211106c6404824303620bba32bc1df04621ca232ac64f114e11fa329ca2d18ad19464318c508417082c6314243900a090c404464f915622bc20f464d92121ddc402464b811a0b82324cee11dc622cc62842498492314a065c4050196102a323c30b0a2119160cb857d0395096611c8259100d190e5f78c508c8305a411f463d98b215d425684ee8593148c29282e0856f0adc13382c918c918ee05c80bd05a918de26184c105a918d62b7857b18c518ce4f889f705dd18c662b894b1592280c5ec862c83731cac0dc87268c5b28bc62b462b8ba212ac2e3462796463162311d08716c6422230cca7b15020bba30ac14b08ed183e62c8525029613ca306c5651976157a27acc590a4a052c27a460998aa0ab4303c18b0891181618185230c07146c649851484af3b8412b8ee2813302641704465943211922fcc98305b900be0178c4c8be7285c4c18ab889f7433c86884fb17be315a2f5c80d19b2202a2f3c5970ac5178e74a8eaa8bbb1b4c44645db896a174e2cb855c8b9b28dc62b45c192c22e5423a45bb896a16e62cc855c8b6b314c48486d910a6126a24bcbf7092d16ce13f8c548b5f1d643a8459d8aba33242b0453d8b2e14f22c8c1b7042e1cb22c6d0bb062e42f22c4cca704fd161e4bf8abe8b033fe420d8ffa8af3251451b456d97ee300423f455b9f9a3f822abd041062a410a2a2d0db0a89155625185148aa3252c62c454f9122314a2a6c41f1379133e26790e48a8b133c871450d8a1a315a2a1cb5d16b631922a0c79b0ef2114a29dc53b0e5914fe13c8295136914ee66c872e843b314c10e853f18a10bae175853a8a7f225c448453d8946157229dc94f18b1126e24d8c5282e716b40b9450d87c232c41f14509902a206463244fd862e13f2283d0870a4e422227ec56b0a3e162c2d844fba19e176486844e797361572270c9d319ba274226dc9b71a2626d226bca6d18c9133e86f831921c11326484849a893f263c4ce89cc893b10845e2449b980a1df4443449993b62dec4dc449798023192244cc5311223414444448795ce2aea241c80519f2201a23fc9d913b6319223ccbf517fe319223bc4f3196213d2127cee1049e3b8a23ac9cb1a262722236c94b17b22c8a140c28118a909f613e8c5488d3145c65b851888cf283c56f8ac088cb285c16e445f86321822143cc55055a0a1a22ec28718a9116e251856288af0bbc20f895513a1020e04186cb18ad0ffe19983fe88ab314c603888688a70c3c42387570ea11146423844d97ba2f1a225c14b088d11261438ca90501111e20c841505c1) (ReplayFast.packedGroup 6 0x176462c481b8066069c016447388e62b5462b481586860d1416a481195fe2c0416e480d90763142402c47f113e107a3d3caff12b21c523d2d007201216047f68fcf1fb11e8e62b8ac90c59110629085e50a350c6e566831b11d611023d0cc4d01ea31ec077479d8ae60ca42b147998bfa05a42884797989a049c3cac08101e11e4e8329078879b415481483cc8f233ffc809478f9faa3fba3c6cfd51fd11e2e7d78fc4870b0e147cc47899f0a3e62343cf851f3d1a0e34386828d7b3b9c77e46b989223b42342cebb1da119de75d8ed6876b0ed4755419d833a3a1a33ace6f1d0d19ce0ce8e808cdf39bc740462f8c5e422c3d390768c5f16b43d3907a8b5b18bc2d687a520ad18be33b90668b5b0f241e687a320550f261e487a120290f261d8879d20010ec61d887991fd50ec61d887971fad0ec61d887951f8d0ec61d886b91f610ec61c286851f350e162d6838507620f247a745ad8cde3e1a1c2c5ad070a1e4c78a45ad8b1a1e4477f458d892a1e3c774449589221e34769449189221e2c75e4491876a1e2475643b5875a0ed474b43ad833a0eb4741419d87320674738407985ea02e403e820f00f10dde57784908587208410086bc82af0b0c0ab4059892a016202bc5ad00ad0bce31782f282a718bc0a94327864e37ec1bb86751c250e6619383990ce637f227dc58d09f51eb63d684fa8f6316343d847f78f5a1ec23fad085212d1fce84190968fe3421484a47efa10642523f6d05d20e51fae82e90708fd3407c33447e79fee40323f2cff520191f8e7fb900a8fbf3fd480547db9f9a3f8a3eccfa51f751f4e7d38fba8f9f3e9c7de47cd87963e421abcf0906ad1f2e78583568f933b7c77947c79dba3bca3e2cedf1de91efe7598ec68017002c75147bb80163a82193c7bb064e37623ddcdd51bd90e5e8748396878f439c1cb43b3a1d243b21d5d0e721d902de05b8e8a86f302dc744400b816e002c746434b86f239ca05bc7bb07560f1c1d980b7069638ea3ddc3791ced1ed61bc8e74872f43ac1cb44cfa1ba133a27dd0cd09f51ec686584fa8dcf432437347afa18e1b9a2c6d0a50b191eb6851858c8d17428434547aba13e1a2a338d09d0ce11ea684d86708f4f418c33bc7a520a519a6818866887ab40bc1ea4557a05a155c33b903a8aaf155c82447a58f461e948138677206d1e962ab90448f4740443d0cffd0f3b3f9c3cccfd30f2f3f0c3cacfad0d733e5c342c66f1f050f2e7aa83ca877b3d4c1de43bb9ea20eea341cf4d076119be1e486830d0a3d2c3378f5a8d0b1a147b446838d063dda1abcf1b06ad0ebe78c83ae874b3c5c1d246879e260e121e4c79307921a1c78886b91e411a1e3438f2e8f273bec3c8cee50f1f3b3c3c6ceb90f173aa43c4ce93076b39fc1d6c19d1cd90e667088376833b19d40ce83b5075a38cc7078398833b067472f46759bf219ce6ea8de886db35a41b643d79ace0db21cbc3d7072e19cc87b4397872e43fa1ebc3d70cea19cc87a4675872e43f22c6c58d217219d4857458d8b1a430a345c68b216e19d4856468b8b1a4302338c671216a19d485546718b1a42fa334c6690cee40fa334c55720990f561ea867720790f562ab904a879b0f3433b9038879b155c82343cb87960f343378f62879b1a147b843cb8d063dfa1dec3bd079619bc7b043cb8d0a3dba1dec6831ef90eee1dd83bd0cde3d7a1dec6851ed90eee3418f7a87630ec41dd866f1eb90eee3428f6a87631a0c7bc435786ae0ec435c8f2887631a1c79b43af87aa0ebc35c8f26875f1a1c79a43a5879a0e9435c8f24874b1a1c799438587960e1435c8f22870b1a1c798437986f20ef405b8e3707610de60ce8e6286ef0ddc1dd83af074a38d21bbc19d1cc10db61c286690ce20de41b683770d151d9e3b38c508f0f42c42cd90b28f0b2c043ad8847059509a647d872b04d2201a03bcc2d18aa15842b381ad00ed050618781a102ca05023c1c001130e256c49b478198aa065c264477f8bde1aaa333c0010ccd1dae18784a9028e05022d7c30f0b5d1da617a809300f1185662c85250c291d9617a807d074201e23aac30f033e059c0a0421d8422087219ac331066a0dca159c2a705650af615582bc8a7f2f6c57f8bc687f70c3c1fd435584f20a541aa853e8ea320841008e0d1c161ce435e812718991d3e2058cb708191d36032806f08111d2e2078c7d08111d2655c8ce915810a0e62a85b3193a0a0a3a3cc5110da337c4354009922200245cc8aed187511de23b8c588a832c142a040ad862202b23a2c88f18a51c864458c528e3f21a4628471d90ce314238dc88d18a51c5e4448c5287bb0f7462b4715800224da18bc31717411c465928c5886330c6460e4639863618e2078c0f118991bf618886fc8e1f28d462b470d9462315a21fcae5087d05be0b6816e85af000416b470b9466315a358c0030d6113be2778c588e0f0c3c0a043db87b6315a1efc3df18ad0f861f08c5687cb0f9462b44a1862a12821f1c3e318ad1c0e18987988dff0bd403c40eb81d6313207ac0f5189903b60768c4c81df03bc62640f381e63132016c2f100590c8e002832289ef13dc62c44ed89da3162279c4f318b113c62788c588b630c5c2d8406d800601b2165c30f0ea109061208c52800f001c1654247848e314a37dcb2718b11be65948c588def2cac62c46e58012))) (q (q (ReplayFast.packedGroup 6 0x7ca005c379001528de82784bb20a124ae717892b1c5e38c40a6492b98b21d9c718436d86da3132476c8ed1256315a494c929189928d638086d90a5124c662a80b3055a24c22b4c1970b2e15a2436c7050d2a21b2519cc4d017a0a3c01880ec94631bc47354a2f861628b62cb8510945706544fb4045808a00bc0164a2796ea2dcc17741b798a2314c44c8979036e1c6a511c46b08e2318a510cacf08c61d22304cc5501661822446c969111a0b8250fc0970dbe102250ecaef15c6103a453c8a718b1286e3828695066d1d2e18184150e95282e706811f1c15282662685250a460b241fb802f0f4111662318458940331643b089ff9282189a0dac1b502f20b724fdc7010e0a0b7248fc91f18ad235e46b8c52809f013c4fbc031005927d65678463157d05de0bc81770e4d27c639681810e4d0a5662c82ef10be251c14a89be93d7301c2ff840e91b7314c36988da84eb09ec13a870c808700bc021802c90b7314444b885a93d3314444b87610cb9279e4b08b588aef2e0c2bb8c5893cb0c1c16b4035806a00b239bc8130ee6201a2f0c245100d021e164846880f7021c03d45c98bc217242e347358e6e1cd463249e398aa0a3c0cb828093c3065c2ba855e9397144428c8303014a0b824e3c8130ee20dc248ec41f12391f9e7e48fdf1fe21f9a4e0c41f05de251c4df49b39366314a4dacaf9179126ce602889e9237246c4df49af8b3627321c4c38905c126b62f885c6934f268c4d38978935315ac63148fd98aa0a9447e49a7837608bc394471f97ba1c7a1f7c81305dd0fb61f783ed0c05269684087f511de141c84849a3842e06dc394499f82c2149423448a39dc2228c771445f8a42175422f499998a222643648978932b175c31c498f9fb225ee7f6900292f3314438e8ced0e3d1776629841f0cc21772193cde7064d25de3e1866a92eb137c28c43d78252001a1b6c3d7007e0db24b9cf891f3925c60c5896492df03c4076874d004e0b824b6d08716ea42224b5c0f1004e03b24b4cc570102106428641f39d1e07cc74849679ff210ac7fd496585c220ac01b888e92c7145465a851892bb41a483e49559d1e209474849539d6e3afa49dc93b18a5253e1568280862f0c5c63241df83be153a30ccff90c323fea0efc1df036e1c2a10fc235043e1c2a4a4cc510eba23a432e42278b9a089c316493d8612144249dc771070d24e6106820f05a90a861508280811302240564937939a343c4e749358d222732499c6811712237a498cc55051e062c140492f9d1e2084748492da0ea141c3f7907f212223ba495cf4705d63d22494d02308e64092476cf47129a3d22290c52111d9249e4a58b2c924b3b844568ee292470a4c1468c628ea71d4c16548f1980e1b7c22a82450e351f9e3f387a50fd2406c3f583d511e1248604b840492072254481491f928a26fc13d85cc923b0bbc33189451237335c4de491995de1a6c4e649178ec22d8431f489f98a6225c44f49158d8e0b72489c08301d9049e7068e0b024e04b4170490f85960b72483c3090c05241612d865c8b4b0abc2d284889207226c63249019fe2401a03dc07b0dfd23fe19d88ba91fb069413e48f58b2e159a479c41f05de25544e948f18fde416c477906d20fe4242477c7f70f56133c3d783ab0a8a0f1a304c60918a923b628f8c628307060c0d487288c130a3c30448b98422314c4678ce51171239e44c82ee91cb0abc63148e38f361e7c16e48e19d7e3b5246fc9b91a1226ea45fc599117d237634d85c091b7226438d48d98d9228e22c9c51f0b26146246bc8990dae1c6a46acaeb0dbe1a6c39348d38c4e096c37b48d198aa09f464c852e919f314c3b888970e892336131824b0e89232e3988ce30e5523264a58187936e061c4df48c7832e23162ba860c9173084445c8c529187315c4a58bed0c59230636d8528917f06942ae48bd98aa0a3414f8448917706942d0855c91731dc410e46e398a617f40b586e28bb32fc42ec8c5690c7315c3648862916f1b0410f865c916b3164426885e8b53109c2d4484f909e314a370cc5717da1b82459c99d132e1bda32dc65b115a22c445a465b915222c445988ad0cb6319245ac9e905dd22be62987450e361dc4369841e914f1d845ba863e914317bc2ff8bc4913f1dd43a24891989a00dc09680ee911f072c64781d0911b315c173841507c916e60c785b89117166c2cb89c8900b107c4508804825f04c40978c6286cb2e541b2488983260b52443c097012a1c9a43bc93d12a21c5243ac485016a116240ccb8f103220220d8c9c9139a09bc0d8486d8cfe0cda435c4a9094e0b52434c1670e0d16a60b585fd06b627444e6830d0b521442433cc570d8e2fb44314865837608bc396486398ae252c3d1486185de107c4ab89d290bf316437b86f9128e1d8417742798df209e4313485d8cc2107c42dc7610e39215e57d8afd05b921564a08714909f1b4c44c854f19ee1c6a0fcc5d90ba22f2a0fac1f503f2111a0a0c20d028121365af8b6105dd212e25d84a3096a3164124cbdb178d091e629824719020922422c55f193e159a376c4ad0dd9210e62b883110560204286484185b60b5a41fc30905ad20d616f82d6906307ac0f78446905f0594383482d897e12f416a41c7838e325c0e4482b83d607bc1704829819a121422c4643935626c431345d98c86) (ReplayFast.packedGroup 6 0x2f9e1d1839b0de525365648a03158521765e38d05179d1fae31485b28e2f31540d287168053316427981cf039200a4164466990ba31422abc6690aad0eee33487ea874b0e941dd437986f23a723f6c0b71d3d155e4a687ec879b253483743cb8aae3ffc80c43c9879a23b41b6892b07910ef61de88ed07963e4a5f2c3bd1f1d2a161de8f8c8aaf155c54243d5a03a0f5214dc29b18992eae40a8baa961304f45844089803e0222595c6f505aa1bb45954a5b94b631623ddc7bb18b122e610988b8907b27e4363883c8ecf050c3b3486d8f3e21b251eca3d18a5013e058804e94272e6c251856691e323c46294919890224623d3ca130f4d2f8e5ec8af9178d206e199881a894f129c184883493cb0ce44f2418d809a0632420c32f096e21025f0ca1110792b6650b8ad88cf319fc33c4b23a10e42241218b2297bf12b41ce82df0ccd2cd659a8c54834312e40d0470b8e16315a515c0bd14552f562cf82af0dd5031e06380e10a250bb61758c4505d919d63da867497a70aac22447958f2a31325e1c62917951ace3598c52977b300c5e74bb797ba2f2a5d8c4b709720b525d5c98b15922afa5d4cc030845030e55f8281018631325d3c3ff174b15cc2af49e5896e27925d1d01b07a92c265848c588347068c5d0c05100592c2642687610e211db640b880a8ea71db43a944b390762c22258c4b109660b525c1cc5117061b023f4c7e90fd50636058818d13ed2e7e1d683b50bc607cc73e4b9da0062e5e54290170aad2e4e5b5908887df205c1f74b91803e00740938c4c971b3ea465f8faa8f231e441e645f9930a17e25c5cae717131a6c4e64b8795ce1c9a5c2c71b19e61c822ecc5d918a106560c8819505a903ce0798c4c970733fc3284b7f8a42049409582c896fb2eec5e0874896f7314c76586cf16f33b547754b518b32145c65b8b0a873331346f3839896971bd41ae805f0e9d095e01b81ef03a5093e12b824f18c502261fb8088819f144406785188ebf31643af8626968b313405981030f412d0e0d6800d066600cc592411b823604741d483f6935315c44d446b79de21adc7658ed4967f2b245018a430be60b7259bc39f0bea18aa59ac285190a09f2597ca0f15c61bca595c305073a20d2344ca030d112ca625b883e964f0b6c1ac4b2585aa18ec0164b238a66318a33cc79f0cf1190662985fd0c812c8677088ad1dc52b8614781ca840f2b8455b42038406081c6314b1f929a41b258ac16912c52c462d0879c961b16642884b0b8b321462434cc5705ce0f7a0d0c1a110d12c266038bd087cb102c65984088293051c0a487108133073c53b809887bf315c1f28c7b07bd0346068838b05c12c1e17382e0960b0c546324af795ee3162531ca6318992bce2be8af295fb289c00182e095ef1c4467786f695eb000c21282e095e700f40e4495f92be1c52578c37315be2b864c4866c95bb2b7c2e04ad995fe2b4a56acb3916592b4e4c1885495a3080c103831c93ff316416e881113fd2af65678ac907b92ae615587448ecf05740c9870689f3052c29284f8829b05343b38c5895671ad47d9427b937e061c13d82ee907b1c044604213907a084c629406981da01a40774ab198aa189406089e2955f0e6c060848108b12aae7478e91040208241704aa9891a02542024aa785d23162552c1c9013a072a551c72b19c21cba54fc16d0efa145254ec69b0e552a5608d811d18c521061ce830910812a4e07282e0952318a430f8bc6941706540e4449d980a12721ccc3270732282c6fb4a8f98ae0f6c66083dc949b0c4c17749a5971e276c49b48ef91de1e1c4d248ef98b21e1c84087f5149a23ba3f3c787125228dc7dc8fcb1f661f9a496c78712592a1e3c388ee8f5b1e1c3d645ad925228dc495836d11da16b483c47e992521fa21e6ca3712520f323d4c7870f51155e49485568f6b24ac3da468391da1a0a1ddc8ed07750ef647683bc8f9b23b43e6437992560de21a5c92b069506761b6892b033902de49580b6870b0db449588ed07091ae6495836d0d711256495836d09290ec61b688ed12560ec2339c36d125619ca2c6c36d1256163477e43b592560db41da43ad92560db41d6439992560db41cc432792560db4193449192560db42488ed68f7f002c3df47f78f0e1fda27dc78709f51ec63c387b08d171e1c34547ab8f0e1eaa3f6ca370fd91fae51b87ea87ab24a41ea4669925240843344a85946e41624a6ca3720b50bae4a682eb18ad2a0e6268119006e03d253fc1690e0d29f63808a19156d29e6184840494ef072401481ce94eb067c0d182d494e706ac0d682d494e3158c650856694db1adc75a8ebe915b22c445682ee94d70a3c0cb81c881e703cc63b80f08e171c34684870a936b30145ec89b4834f16840d3855c94d31a6c5ca89c894c7020c6284a6198aa06442644a5d98a630143be8744931f315c7e88581131d296e57c884d0df12966312862915791eee40887bb05b9295662a81a5149f0a941424a4da122424c311907520f9292e8438a272111291e2be8197148b157c666856087033154147819708b90dfe1bf838118c5290e4c2868995922ae233dc6890cf60cda520c57d031e158a51fc83b18a6084c38bc2a508b91ace38b8cff0d6520f641e8c50947b2264369872094771c243d047bb98b22f644a18626801724ac3dd800b1cfa)) (q (ReplayFast.packedGroup 6 0x3b8a671c16d090508fe11f8c5299b71ddc16548a991523192660c2ab16692bd673e8af4989720ec6284af58ce62bd261ec7e90fdd305e44e82e0973f259c17084259ff210947fd4af58bc628c43f34a879ff23fec4b38af50c3124ae410882505dd180630085f1179d19467708eea8bc306040cc880884ef2f74628425984b2194412ec25d0bc1087e13b821f05dd0a7666d82ee851724ac62a404185163152017c02f00810a2e145829d05090e161c2878a946f051c535464d8d361932496c41f189524ae145829f050924a641081ca920b3154145829f05010a8662a828b054123be2c08fce8f5f1ebc2a248ed95c62afa3f6c905079a23bc4968c3c8fcf338c6608b9e8793305c6608ce307911e1e60b89050fcd19c6482892c8c5f241454345ad982e330467187ed0b590db660b8ce319821fb43c3892b146e24a4476836d0c5e19c23c5cc170f151f6e60b87da8ab7305c2ad419d998206721c2ccc119c60e1235cccc119c61ae224accc119c612521d8cc1719c633043f683b08ce73304339458d9982338c2c643b59982338c1da43ad99820eb2193ccc1064d178e67185e28923338c66084908f7f338c3df400b99c6002c7598ec8899f24142674545920a1512686cc171f9134266718eb09a0f338c7574d01982e3f2a66dc95710c2336c4e74cff95d6195634b89c8886b195421a847e8083010401648e7912e239a0adc1470e0d00ae0ad8706804f00ac01384a099fb310c1888a2699f72d8c0a6871099f3111c62b4cf79886144a614c5fd185133d63ad8be899df1a6c0dc81b08a7b1bd429e4ceb8bee1812673c03d19cd33a65778ae3080d339e0a385850391091e04f824698372f2c6918c1a976f0c24204448b95ce2a72244c48b09112e36420863a82bb252c65a414382ba050c3834b5594062eda5a4cb8d1f29241686b85ff21b11ade76d86b683ef2d545a4842283eb07d40fb831c84c7098c482489d913a0954629482f828e20ba671cea504263a9a422c57d108929b66298ecd1db229b266ccc550c4a1e0266bc05b05c1335658f907e99a7261c4c482dc9113066c4444cd18d7a1a0a03cc093074201e23b4c2d50c760fac3b440a78136029c12347918f1a1e42640c40d1902103a667cee104a23b8a665c2551d6a3b8c75f8b7885130a9c0cb828f0166187c1444cc7854e02cc1c04cc5842631543148a548e87383470587430e823192661c5770ac10e661cc8cc19ba21c246e94cbf9d823b5461f42138426315265dcae713a908fe04a823e99732a147d04cb38c3e32ca65bc14d15e532d662b8ac90b9921b64c2886c9967065c658c57d0ac120b64168754941700c45054a4d884a29ec5264caf807e00f44de4cab989a04645034b07960e111c65582e0995b1064045874e99570b241914ca5812a326264fc3a51dd63c0264ec39d05a932662028cc1080d321e6438bc4992f111c3a5840b01160b82649c14709dd32464108806991b05a43b543a58fda0e921e4c7ed07911a0e3f68682875f1fb41d747cb8fda1f2a1abc7ed06ad0e163f683849917301c41d8bc499130c2c2704c879a062f3a641cc5705c2111c17183e298ff316416a814718f531f62fe808d0811293652682e098f7316443582c908ed31e65318529109231424d7c597135d31d6205840915de0c344e94c7398aa0a9413e4c7195ce06c2637c03704122b82636c5cf0c7131ae62a861f14a931a662989090efa1b4c3594a07989a00dc3d043a38746281c62b4c678e2209e413182ee98c3128c62fc5750ac531760b5851c80cf103c033840498b717bc2ff8bcc989f11941878b2a9897109c349886093fb2f744fe8bc898930cec623c5a10b391136501844c988b00f453546c58d8a3f924a9ceef0d6e1b3c4a94ab98502162455c48df883e198c34088de988714d429b82e08edb1a4c3b648ad915a3142620c57d032e157a52acc5514aa321447e48339d1e20cc7484925924a314261fceed1d6a1a1261ed05f20d12bf629b8afc91ab242446a4c3b93121a644e445038a0641d261cc9090efa224a07ccfa91f5603e41c448f591ea326c2ed4c2b93f60b744c28abe87f70fec61582ca986f2b246134c358d26205c4044afd8a6a2bf2619ca2d0b2e30c604d851a985f165c28e40a1814213da11fc2a7047d30ae0b68a2c921f048409a879b0eb21ddc4874c2982d62c32613cadf0b0d308e423884905b918ce7d486331f5530863ae889710261c0a60ec70517e1306e47f8bc48fdb3c3c14d8f0c816f1fb405b8c191d0902de05b8e9c98333a3c7488ca51cf9305e7e08fbf0746281c62b490f9022243a60acc590ec6252c609c63f1a42189a608c19718a91ce639c873f05dd303636f89f085fb0bf416b48f5896a23d2027c19b009d1c4662c87111a161be2605c1f103da318a604c013001e20b42f881690a292fee6288bdd107625e2258c39509621c1a572ce6b0cea3a6474d81f31cfa19ba485cc5501820a3c2c4cc550b120a02372c90b15ca302c3724715927e0c7c38a474598a6301441d889f11ce1d125fcc70908ca2ada532d003200a1b147f2878c89af299426b48ff8746280c62b41fb940623fa0fbc1f703f6111a5f8ca0f15c62ada5f7c44708112fae62a85b319120a1247fcbd910b91f2631288fe8f8b1f243e28ee11dc63b647668cab1d952fa662c8bdb0c4d) (ReplayFast.packedGroup 6 0xd0c6c74d07829a3622370c70901662352016c97f1a0e2b2401686e1189900b66cb802d18a2314c44b8d071592314c2cb897f0b362b9c5c587491212313455f87090f02084c5d788ae805b2b24683897f005a1b84626402d805a2b242cb8c510b36314c41d897f17161d244848baf0bb900b662a8197005a316425585751a0e157c1a183451b1e31326cbcc55032e00b46838d9706860d146c78c4c9b2f315462c84ab13c136564bf89450e160bbc477c41f11dd364e02f83e49b23262c2af4d8f98aa0e546ae48dd95d623726c6c69b037103d653180f49b17107c14e4d8994c619626c3c42b0e9d235e46b88f29b0b089c13d85cc805b16640164d83883e218434884269b03400c1ea490b98aa065c4854d7b95ce29a2672cbe51f4131b680283d4805b00b46268ac91a0e25fc37048ef8d26273a370cc55032e0a3c2c4890b13d10a6614c8c6c85831dc462989dd0cc210ac6bd854e81ff25fc56480fd95be360402ccc530ee2225c672402d9b0631446268d0718aa065c6ae821b0432205455880fd01820a3c2cb88ef04fe00c401680ff0dc202ac01282bd00aa016416040ff806200b407f86e09b07165c4bf8c5318a23134564859b1a0e24243a48b8b15ce198455f87090f02084c5d788ae94f300c453c4d8191e6236652f88d891e7107c4798693126d215e42b8ad305b930fe2bb857d0aea1bdc313825b04f527a63848ae7157d1abe4f4885b0536298c35743c5954a0b821dfc3bf078a102a1d5c3ab078d194661f865099cb153c67288ce903f383439c8e0a903b207440f8c649afb0c9c3374d739f42359e7db871e9ab7356c7ec4a4f98aa062c5274d099f423edc3ed87df1a11353e39c88e70d221ca26a2ce0d025e382a684cf9d0e3e35047f88d4e9a0f187c62a4cdf873e0c7420546e181ea03bc3d08a630dc1332e7f99006996b0c3430142059d1e0814748470f959232d466f870e987f3b346298d67199630fa5a1cd451d1d11260ca84489257421c57e908890133a3c4958e9089631a3c4044015802a004c258482d8432004c4164715930604e438a490f8272214448747cb8022003c5a143bd8f960ef21abc35707791f363e587cc9a030d5c3e643b3899e0eca1d5c4cf07551f6e68087da8ecb34047ef471f9a023f721bcc3791a1102de05b8d08875f3c1c1d746ff9d36341a041cc510dfe1d94041871f18ad077e0ef8c529aaf25fc6ab476992721da263ac3e518e91c2e3858c56928b251462b4d119a22315a144c211051115466268037025a03d226dc57d0aee15d42a884da9a8712ec31485649613053c58446e597321b92044c01d01110d1e4c58346931f28146a147538f361d4a3b3c4b90ecd129e1ce84a680ab1a7402a4151829a054240dc81b131d29ee0a68a7e9153323453d8a7e808f00dc08c81ef008e01b2341cd7d0d0520de347872a8f0b38347058d73024d0be617c82d68b1b163434146e38dc632fa3bdcc530ef620dc39047798ef21e12324cee11dc619244544d7f8bc619da6b5c7f51ad535f675a858c9aef1b6c29d4d0d98a6303c36f89090efa1aca4bdc97b07a931de6558446839b073c63b81cc95cb2b946834ce79f6a34320c8c28f0322339a6adcf891ab51b8e6bb8eea8853084c41d86e281d303a42144d7b812e1d3a6bcc20d14fd3546147818b0c0a259269dc37d06b1338620f8b8a9997178c0028ccb1555323e2f18d511d212a067068e0b1a76049a53dc14d0df125164a28a7b196913c662c84f7191e13c2532c78b14c91c2e3648a810e1520be0c4882e864b213c44f82ee833333841924181833206044034d778d9e3b326a8ce6b1aa11af635e86829aeb223c6b88bed18b135ce00287389ae3223c0e8814d0c4d305e62a8b35089202f41ca454391ee150a32dcee10cb63b8a128cee11dc6094460b4d679d9a3bac61f8d67164109567708ee31642095412886ba9adf0174076464f83da193a6b6c3cd20fd1af637386bc9ad742443174d6992b629a26b3c9550bc535963488aa29ac70c3464c4d61958a240a6afcc550c761322559cab31a19357662a80c10991356e7ce8d40826338340988e0a9ab3302c4474d5795ce27ec4a644298852318a6aac39b063a1d3a6a9c12916fd35462f187e70ea23a3a6a7d0071fb22e8c7f68557173a1fb26a6cf05075d29368438c43211110ae2158a4c94f317bc16a83eb14f1352e74c8d069a9306446464d478a6e2a1c5ce4d4585863a426a1c6c7107135067d98d0c9a7f2f744248bc69a7b00f45704d3b86261ce269cc36f10990e9677583a49a6f2b243a44d35807e00f44db4839907228d21d2cf9d1e020e947c44d338eea2d843b088970e0534c62f18ec08dcf178c342464b888e192a2a2c6e70a8934be7c58f9c949b2a045264d2d972e34ae7c490031f3a34a67f68d279f6634347ec4d218d1e201a68dce8f1d222aac188892a8f0f3f9476c89531e0a0ebc5428ed51dd61f4c7d08f011f6e0e946808f890fb63e743c3464b881e102c17f864a9a333c041d24d1785c20df41914a938bc63b0476a4067881e019c5494d15860a1012689c30505ad34464a58bd9044d2ca68438cfd211123be1db8b2890373f6c7f68a6511de400a327c297039502c602680b1103510d6327843483bf22640ef42718f121e2a136c27104da1732687c83710720b7244ecee1113a)))) (q (q (ReplayFast.packedGroup 6 0x1eae5f687aa8fdb2e043b1846c8f5731645c08c148f4b2f7420d478b8bfa0c2c62e478797b235aa35ccc5917021d64580846c856b05ac585408f856a023a33dc5330a5a318a338c18f18c1191e4c2864682b305140ac80148cd327e446c462f95ce334c069462d831e317a18cc31918c917b62fc827a8a7314e42d8411d823a12822f1d0990f5515b60b081e88a8f2e4c843450f8cf60b72095c12b00d9142e2f78a2e8a072d6c5ae8d388a0317b424444ff831e32c227ccac90bf22afa27bcebf09b72de468c443782c214944b1441b979634945e3440f9dd60eba203ca851ae5101636f871a8053166401443d598aa0a3c6ae80c104262ae21e7c019079d0f461a28d8e879f005c00d896487833edc3ed42c199a21b3c628427798a21ae43678cd084e315dc2be8209929626da100c4ab1189077e05989e28053280c01441b59f2a1ad413840fb8f02086410d80fa81ff017c20240f981f20c4431940fb87fe310207acebf16f500b641d89fc8053313401680f50052314c6038c4b04ee2f2a07acc2d01ea316462a8b9b0052314c2cb8ccd15be1b844f0898b13c60aac6298c4b180e314402c88d681eb2e6c0148597185a314c6258bd918a6315437089e30556252c07f8c5081d318b451c839b083500a60148c550c521894564897f0e91017669a8a6a805331540cb8ccd005201742be870b148e36445648c4d06a615f462a828f188a27a43c0807107ce0ffa02ec0290b2e4264016859b00ba03d42ba8c59189a314c4bf8ac91fca160477c8f81218a27a44f18c4b055626d473e8e6b073219bc56480e881eb00a402e9099189a3be47c08e6b069602dc0058e7d1d0a165c4bf83990cde1bfc76287c51a022b2480786b51f2a333401690c50b363b2c62989e913c6312c15580f5005a314c2cb897f159227a462589b513c60aac7f285811df23e047358e7d073219bc862859b01d103d662c90610a0e314475a86cf1d7e1e1c83a85030a16297424d84f70cc2025c1e083cf18e903a635a8f951cd60d2c05b800b1cfa3a1437f8ec50f8a34043ec8c531d963b644a98d4d150a3e847db87db0fbe25fc8078c511d6a1b3c75f8b7b1a323e247ce8d410eca3fc48038ba30aae1fb45cb881b0f161e2466886850bc63a3c748892f10461d245c58c1f0ada177202ec05d1899019e181832280bb00a462a8ccd0b2e166c629828f156203042318c4b01ea00a41cd897f1592314c62a80c118962ac41558463051e2f644a5805d0aee151c69a89bf08b221d45778c510d36252c62989131472195c334405d805a314c62a8197189626d42cb8029199a2ac484c8ef9218a166c2af8c511d6a3f942c086b51f2a3e047658e6b069602dc0058c530d9e1f1c68087d91d863b647778d4d150a3e847db87db0fbe111483a846301820a3c1cd8e7d1d0a0e6433786ff1d7e2dec68c8f891f3a35043b28ff1200e019c73e8e6b1bce0e6433785e3191e3a3c7488cab0402111c02e40678d0a33443c4878b10360f542ab8067088a0aac23180c1051e0e6c0744067a0be2c7c83f87f50c5e424484390890a0213fc29b8067081e0f444b540f598b215d44f0844518a23164155839b01d325fc629869b17162b9c3308475115e0c342ff89eb079e10541e884f912dd0176086874e805331540cb8ccd005215f43858a471b22017462640298052313202ecac906a60d442be8c55051e31144f4878100e20ffc02e80ec80533e042cb86b521323be47ca802d218a39ac1a58e7d1d0a3b2c62980b7001600a42bb857518b2417c5ec894b03be15d462c894b17b215ec2bb8c55051e16542c58ab101820aac564897f0c62057426d8d111a6a30fc53180ed01ea2c0457f8437087602ac07481b50e9e025c07d894483bf403c564897f02ba34446c28c3f0732228c4978af90cde1f1c6a58c511a023b14104402998aa3e0484c81971df233340168e6b069639f47428c530abe36440ef8ccd18aa065c2cb828f1f023f3c35a8ef91f2a00b48628fe51cfa314c55880c10556312c6288eb50052314c62a8197018231445ee8c4b15620aac6668d91051e252c564844f087a1114318815d10c6298c489896b195e0b0420f4029889e10f4222892120c231647658e6b069602dc0058c530d9e1f1c68087d90ab63b0c76c8eef1a9a2a147d08fb70e3e3fc43f28e85080e183c6258967173e2a1c014896b112e341a203c399200e19bc1dd86ff0ce23afc58f8b7b07aa346469541dfa01e0e64564866f0dfe27a44f18c4b04ee31441558ac90b2e1ad47ca90c50b363f9462987a50efa143c24d850b136630140ef8097125a2f245778b471b2a101a3d2ce6b069602dc0058ec50f8a34043ec8c531d963b644a98d4d150a3ad43d249458d362e1a3d2cc530d9e3f3c2ad8fa11f6e1c7c7f887e51d963afc5bd8d191f123e746848d411ff210947ec87a5128a346c7f68ba30bc6155c3f6868514c92486287849b0a162482532ccd1172e1e245324d6b9022217265fc0910e9d106e20d874e8e170cc462042098fb2314c3678ecb1db23bbc6a68fcf20ea3f9454282091ff2259c212870b1556178c760892b0f0d08267d08fb70e3e3fc42ad90750fbe1fa46848f891a3232fc80385e317463a3c7488955163e082483f8b291ad5153e369854e991f37dc64743b387660e5a1e1c3c301e524fe49f87a29b1f) (q (ReplayFast.packedGroup 6 0x1df44ea836513ce27642a1417f883e21343ba8b5882fb283c56f80cd046204cc626898912c2300c0bf817d06e6309c4ea8c2d132e26740d789611392297c62a41af98b206bc6298c550dae295c11a82b303bd06be57c81af083d297e25188c6846331340998c55016608c41538380846331540668c4d1312300c17881110242084c49c821114be314462c82310c522bc45aa817b18ae2e544b08adf17be2722118cc5502660a9c0ef4133819a26244b08adf1806283c0998111024230744fd8c2b0d2e30b41188b950d2e31544b08cff13aa265c4ce841f12c2300c0bb81af0946231a586cb970b02400a52fcc7518a11cbe62a893914a906be62c8b6116b208e437d417789762be44638c58819b31544c48adf141e36dc55a8b950e5e03340d78c5314be2b7c6db8ab5019a262434c817694bf1a641b28d9b18991cbe34b81970e5d06be62a82a715623132066cb9518aa2b7c312898912c205f40d789d51392277419d80cd161a053c2ce85610aee369462840cd972a05f45078adf131236dc55a8c55035e1cbc24280cd12c2272419d89d513ae27743128c0305de297c52b86d718a631344854b0d92c2222a52fca5f18ae31341cd84588e5f25844e4833b13aa275c4ee8c550c4a300c397814f111616742b085771b4a3142397c2ef04632c3436a82310e5d05de62a8625066e31344858ab11262314c15586df02ed36de5078adf1b6e2624099812113f62b0a6dbcadf1b760cec6db4dbb98aa18946268ac918ae2b7c34c8aaf0b8136e62e18bc49b6f1a642e04db58e121172252cc59094a0f72278cab715821c245678c9287bb316417082c909e1037606c80dd07b936ce0148564834f0cfc0d34db18b3212d42b24daf897215724a6cae7129936b662c85750c29324e62683f719260b826d5c05113ed36a60a581eb03991b3636186cd0a513646185879899f3007400b88ff140633e41f24ca382aa053c40f4b3996722ccc23a437595de0dd423a4c7597b62be46b54a759a1218aa1bcc3791d1e02dc1a58e6b19463a4212dc18704b5259663a8c5884fb09f462a4011802229d2248ca0312c90ed61da849091df04f44774c159b22316257dc5751829215657d885492bf2bec4af478b8b4e1e2a338c5990ce105660078158853311c414c4917922e31624f4c0c113d105760ae8c56802b003c00a4215897e085453f4d1d979a34745e34b85970a314a622c08118890ee61dc821b017201ea429ca1910a5199e1db8666809f0cfc027482d801e20b238ac1330e29010662a82110081369e00d801715550316010801d155502ee05d80c50a21302e01f80ec91fb315449c88fc8c0b17f4302486590ca164446c45e98bf617a46054c9b989a242a387c70f18ad159e2ae8c9b0acd369662c8af917b622d26d1c57314e1368657c8bbc9b3f1ed46b98e851cfa168427f4d9d9a462f1264ac51b192a145a485cc550c4a242a6a9c9dd0d6113c617384f09a9f225c6a74b7f96fe354c09182c89b370aac5584cb1831e3164251857508ee07342918cb09b33045c3ca42fd85b20bf213ec2a7127209f2069cae701a51cce20c83e0823f1c9c08f87329a7b15f469e448195de12043794d9798b21d8c5ed82789b2b2f6c5e44d918ec62f6c37c4d059a0a21f432e4d8f831e15822afc5770abd35ce6a586f115c93046608855e99c325fc6704c318982130c2e18d5e962b1bd42ed4a6f98621442533ca6714de319251ac5f11629257e4a0895e90a7214c51a4d7190da150416e4d6b842608442114d39861a25842044bd990763014211430186020b8201ccc4d007204640774491892234623afcc57159231645ec8b8102ba34443af4d2ba00a2e5a692c96b088d346e20a82ff1439342630f8c5499af31345528cd69a0f1d8c5f44cd787ee1e82666c42105ba11943c14cb1989a07ac41583f719270204079481b8dea206a647c15f10e931d638886f70aee094a520c5a10652290262fcc9318b1312e5ed881117a1094e0a68763039d09362d0862c81130224126825318c528de2bb856293db1664520494d92fe2532131c8b704c60bba097c12f152a2a8a46bc575146d23464bf88de8683235c4f683408ccf130433340eb989a0204235812501d51126626846f00d1102e62a863b11a2086c224406f80de0194205460798aa0a3c3034a7594ea2e824a9cebf14da3b6c4a9444998aa0a3c2244c458832022c08b80ac8dc7187c5e1449187321ed47428d4b1d8212443718c5098830c2425b8c28982b15dc2364b9f9bce1a0a5cdcb3d20e92e4e0f780371ae1189e0c7858f0ade158212dc6270dee096c3314b7b896e16e25bccecd0b192c3657586d514ad299625d84ab1791281625185990ac906d67c081b490cf315c5028866871b0e342d8485592b621524fec4b5161927be1d1839b0e9126d64478aa519ad265610984c892cb23fc20a83de92c7111c1ef492d842631cc4068c529243102c57789c88b07160c4ca48e5980a1b4c44948d998a22f6c38e43198d460c623d5c7ab18b1235e48189ef068108265c0820886030b24180851a871f2f641c7468d98a605ac346438f90222f1a1c4c38f071113be56485f90e91028605084ee8137029404d81e89147156c3ef4875831e20ac0f4481b809e0b523fac29f11c91d0670687411c151d7e4a58bd9041209ec33f88110ebd) (ReplayFast.packedGroup 6 0x340c1ab4dc99b920e645724dc99df239ac1a580b716f23b141ab8d4d1d6a254a6e3cec514d9371619387b4913b314c76586cf186d045e08b808101ed20ce44e8da7106610ca6d2c00b0f8a3ad47614d0b816e2de60058ec50f89222600587c510d33ad4761476b9d96314c00587c70f8a1b3c75b8ec289af075444742418332090224ac1670ed511ce2e484d68583125416040f1989a11cc07845618afa1582160c2c116f1105662b841510d1135e26b89a90ac9071e48d81c6871f22241c7457998ae0c4c00c82ef085615e2678c04f19e1258e5398b34924b2b3460f8aba89ff166427f43c598ae0e7c4b142e385c615f41e2458d8aea063c374448799a216344928486961331645ed8af91b4a0bbc6858b089b8725fc4794c499892314a6e0ce8f1d22369c4128b28966f342459b4dbf82da272a6dec5ff0bde2f226ddc97f142e21526dcc20d0c812bc616e875715e1339e68484b50b8d1e266a08ce716921e22678c48d19e1176e0d685da9b6f314c484877708a9366e38086d912892bde571837a8eb331643ac8af712820b72430c41f084e2e543498860988f063c623458795ce161a4c8c0b707321ed2462c99113422732285c6ed1189129e0b6877d096a142a1a1c343094d323649c8c8d05a933ce5d88a2e955f1894557476d986a33cc3b64c75875618a41d94331866231d26c7c77708a522b60ba88ac809304640248114802318ec16a86f500620042126c24d18b13206232849c880b301c20245b9897616e261dcc550c4a24c2143c18b050d0e8e1d18a0318763202692c3a31406103420c8c569a2b065c2c4456191121582683ce7d0de2306a681c9531a9933fe2c5859518c5183e62c84a30c1d33d65738a7c8d9b28643664af595ea1a120afc15f18a530ee20a8c5692c333d462c47d392c22e5461d46bb8d763fe23e7cecd1da90b663e787d316923e8200dcc5705b2006a67ccae712b6334c4e44cf185aa0fac68a4cdb8b4201aa337c3990cdd33061cc8ae501e932d662b8081085e11ac1f14cb18afa158a644c1170116045200dc0210036258c62b4b5996b21afa328c6511a3103d662a8ef901ea346260dce851a951bee37d8c58949f315c18e83de85af0cbc16b45bd8bfe23fc2de8c1a894b007c010801b18b21744252422f8422293a0ddc1bb045e14ea609cc1318b131d63128a4695db1a6c5768b9908e90a5e0cd8c6082530c7422382970252281a4dac0ef00d226d2624c9090dbe1aca61bced91ddd24465b48b6f18c923ee47d891118c930863b88c2086f724241bd48278e1227e461b48239d1e3a44411882718c907be23d8413190100ee0f7803b0c8930ae4c5832914d130760468cf89183168419484fe906f21944268503106d112e2ff85f51799028e348844a8097012c0f781e8813f027c05181ce85f30b6417c46fb8dee33c437d46bb94ce3fea243cccf0f0910ce66786bb164110862e88410848f2854460415f82be091a1edcc570baa10cc1ed4133884204ca122c97f090d05161868c9480570514015411b823614ac2988a94847308e412242c39d223a3c7708ee3113a22c41614be398ae2ef62e8888c8e67315c040873295c30b84415803715c12d6668589b8848b091432e4b5593a2109c65a41a983721cac0d482ee95e3238c66d4aa798ae17645ed8aa7151d22ee44e88ba88b715cc22d465794062f8a2f3c4bb0bcd18f64fd85f91575185630a863d003e324a329c6571346194a0e3ccaf137e15dc0e34a5f8b2e12d43bf44118bde10424f3c1970d95267634d865693130694624468d81261a3249ac16708d1082633f820891771b3c5908c530006333c170429d99821aca071c6f51175037e07180df151d0906427889f0bba0a72035c6f50ab900ce05e803300210196032806b048123de34d8aeb12121b7c3944617872a171a280c6170a0118e6507813281eb08446288eb501e90a4e149863889e731640a384a909e5203618184150811202e37b85771b1d201615582808ff315dc2cd85648fc315dc306477580621e82011c0230f411d162f7839f0e951c8e1cf8bc68e4320445ed8d1c8dcb118c649463d8c2a0f7212bc25705c117065c0817a891f123c37545438aea281226bc58f0b3e318a225c9dd084d10fe69283e0871f0b54376815a86e7316462b839d05be0dcc22583de86e7316416f863c86cb280c1c742b393ba24d211ac3e707fd08c61868c88810f128c04341af95d613820bfca6301d905f61098db882f7341c62c413398062ef46818bc4819b2e545078adf019a08c46298133131225846018111024205f40bd817d141e2b7c1188c4d026626246128c1f185a05fc62c8c550d32170452f417b95e22b040bd8acf159a2b1c56489d518ae27744eb82b30efa06bc21f880d0e461c844738c50835f314c3be8235189a314c62a80b315be283c3fc89db189a258460187e111ee31940d7841f100a2d943818b59029a2be4658875d18a10ace56f896113aa276c5078ac11592315c5668c55189a02cc60183650dca1df415588f7101606bc20f831304be2d641478381195613c425d8af90426007c62c81f907b908d64eb89dd0e8a31420d7c6d709ae295a0bfcc5318aa300c57c81af034a25841b98af918a631540598961180605fc36b8a57046a0acc140828e82ff27740bf43738d3227520d7c9610d32))) (q (q (ReplayFast.packedGroup 6 0x31760968c4c985b227475b8952983b16842b348899f12222260cc39f14e92ef662b85751b522ef25f2cb8113fd1a1e7c5868696f309dc0da441187d6104259fcb95026e1a6c09c46178ba2185a542c3a11939253e25d85990d4117ee62a80b3129d14e631284ab150914be34286e717222d0a0ffc1ff0a71117662a845d194214ba247c5fb091d2cde2cc8c5c8f4f25043d34a778aea29da30ec61d10292c468438b7121112bc61cc8d071cd52b9618585fd091a3292477ce7d11dd1c7e6b3871f16923e72196c03305a906b61968c550946165c5388574808b06b4022432d8b2e128c6c88c550dea0cb405c8c4c865b165c2518d9118aa0ce419d86f501260cfc49c898b189a01e41968c5715921d2461688c695c3353465c45db867e176a561c211166d2abe25185970652368a553cd31146219d240ac8150b752a1640a89e093132cf467b424d89762be4126495f8c4a2622072c0e512bd0e661cc8d4b0dfe306433748559d6a314464f88550d9e3b343734a1199a22aac3734a0d9a9607ca4d8cadb158e2b0a4c9c6e703e50c1e25b83071459249e2cb8c94813b34f404e8af28e1b2e04493465598ae2fb438641118222334c32a498d959223224c1c7e714d9257e1d480e1023925364a58ac9137d24fe56f8a1114ad0dd634d837492372b7c6e148758b3221d226dcd3109b501860308d6e85a70b4c6a586ff183235f2477cdc51d0a1bfc6838e6b1af91efe33a8d310de239aa219c7bf086504a60948c4c833b37140ce471f9f721c7a3b2cfb90ec91f6e7dc87da915b2f947d142d9950a0b62444ca851f450ebe77683ae90ab3bb468c437986f23b0a41ac3791d89002e1bc800a816f02dc76147e7816e3b123dac0b7001519de3f386768d0b1f9c34246758fce3b021ccc3990ce90c9e1cc87b485a70c9c33a4287829e0a1a167c18b15c10b3616782cd05a611fc4bf891a832b065464648339a1e2bc23acc7590e2104e609c8cf887a332f41e8476b8f36363a385ca0f1a491b3619d8aae8747283c1d146898e021b32117c22f18a917ce5078c1c8b832f745534421873e108224acd991899123e158848e87df170462c432b842636d2019c32b0065077e0ef8c54831304ec47740c983121252017c0c9066606b4017417d897605f21bac59b06e9067e4be885482b3067c0ac4357827a22b218fcc5710da0c7c49f82dc852f260c506895e850f0fbc3ae87d083cf2be45ec417b9d0a20cc6a540a198aa0a1c6fb832701421ed405b876b1d6a3b0c44e83bd1a9a3be206ccc2d11810286344870b0c4a187c31488890e1618a40f386250e12187c344894d061e02845018d3f167d0286143870b0c52079c14b8ef9017202f46428ca10d1237dc19387b5016e0c3c05080b7001626ac4d8835702f61bb475a8b111d86341c21940a1906a18a431287090be611bc19480b9017a21b42328c230e922a444c9898d0bb22f6c553817b010203642b982e90dda02841ac483595ca2de47628834929b210431d488998ae280c228cd3f08a213ba050c0a106f910ce3e28dca86af2bcc0c8814d17d10a5e05c80bd0e121a6c4bf8ae7111225344d088c518ae1bbc213859b061a21045d887990c75079e38586290c3e32843128689050e37dc19387b5016e002c77c803d051e340c2268c5708de25fc67a8de700d203bc1f38eb51d861f141ab8d4d12a62b946b9886d1a0e067438b8e0d041a224439f83ff08663bbc76c8ecd15e2000450b8b25127214fc0f3829718b1340e3da80b7107628fc6d28e7d06ae3a146a68d731b8d2e36034805b05c634ea385c9910e162b9c34d80bd01722224462859b17621a840cb488981821c244bf89e91a3e0912385c2871bee0c9c3da80b70652367c5bc8ec51df20d5c6a68eb512a51a2625d86890c4a1c2a344cd03050e37dc19387b5016e3be468a8ae712fe1a6c25d886d1b720a1c4368ae70d3612ec6fb868912fe30b468f888913d22642344cae712fe37243848bf90d120c3c5c68c569b933be419387b5016e0a3c6e489ed10d21c5a6e4cd0716f23b141ab8d4d1d6a254a6dccc5915fe2c0440889fb08ca33d42c38c2d134226bc35081969a2b2b945bc8ec506ae353475a89529a070ca425d81970afa165c2b14991851e3452444c8c513cd21a6199832f127120d61ab8eb51a050a1e434883507321ed405b8ef911120d5c6a6899101660a3c143820d041e0ffc25d89ec9323227475a8ec290d337241cc87b51cfa0de477c888906ae35346838ec51d6a254a41ac83513223be4059828f032e22242c483571a9a21a444e48359b9220d46508bdb1b9e285c50c8dd11ba63724314883517b6187c6508dcf1ba22f345018c5701660a9c75a8dcd1b7221f432f8841127211726dccdc91d6a373441a8bdb1b9e02545018c5700f20a9c4208db905a9374e629886d15e1374605982131076314c153828f08b9373e30f862901662a4442e821318a60a9c1c048359d6a20d43df8ef913223b0c3e283571a9a227415381de964f1bb45d34835816620d4109883b18a60a9c1c04835985a372430f844d18ae11bc75a8dcd18b215cc77c80b3073225fc3da80b711123b0c1ab8d4d113a254c683803d051e0a1c106820f12720ffc3768b2713be2cac62b839d188220d45ca830d15ce274a6e6cef9016239f41cc83790f6a22247618d071b97) (ReplayFast.packedGroup 6 0x1e021fac4b507e9122615784888b4b315c18e8a2307c50fd662b82790bde0fd460c8c588ae30c7423d838b09411466175890c87eb315413c8ae7034a187c2dd898b07ea0fcc31043f592ce314c41d8c55034a09e430f8b35053e0abc6d8857718ae0e7c2f78ce70b96173c53a876307de305417585190a5a19ec18e8a23196a0f8c57e8a6307e9146662a81a50c3e16642f783ed051e16ca1fac89911b10fb6483851902ce18ea13cc5ef18aa084c1088ca90432086c62986a5034a36c440a897f0aee2b9c13c8ac914062f745be89e9157e2b044cc8baf11a2225c1478ab902da1dbc4fe89fb061a1c5213ccc55195215c462b8c5519520c6c2db85c50432086c0d28ae71b6215dc25a897f102a16641088c5304261d8c5ed83ed07e60fbc37c8b1105d617ec1ef841909ca2f4c13c88cd112e25245b48baf176a125c563874884f3315c2db85c518aa32a410c83ed0436069440a84b512fe2c5457383f307de0bac1ef841917b62c442fd87631b6215dc13c86f90422084c2f78bd307ea28422b8cc59031d139662985ef18aa1c2431d8907127a2dac5b88afd02da219451e88f9175e2ed44d843f596162bf21f9cbc117762c0457f89fb156d0fb662b8c55034a36c425a85ef0ad615c427284d507be241c30183ed07e618ec1fa85a5117a337a585c9a70ffa0b42508cb0b02da0b4420f8a1105dd2c4662a828e94231a445aa49898c760112396c6d30e59164644c85908023187c10c821b01c61304008462198aa18846ae417b9d9a260c0bd8c36930f29340758b22921b2c4457e48f991f2243463248459a6a1e82205c9fb0de5079662a821b0432187c0d2884507fe32cc01e84c1164a0794205496798aa084463549378bba24da287c9fb0a1d1a960d286a4926b379c34243db98ae0ba423783da88633f4462b8b9d1a563fe47fd89670f1a10c450881b48f671ecc5c149218bb21baa05ac01d003e02d4278456d905615b4170485f86d60d7c08e44d189a20f7a3fbc1f3183506760f9819c8fe30f1c1d547b5a0d21ed23f2cf950d6a1f621e5d003079516b62d6908e8f271e4c84743cd879a1fc23e3c3cd21011f1658f87f08f6b2c7c84047b19fe640223d7cff10fc91bfe7f890088d171ed43e3400b80161f1a2a2c7b50f8914a600587c4899f43143fb445fa18a1ec21e3d0c50f5d0e5e531852886db0db41bc834b1d0a19bc37f8ebf0d6e353465c8d671fe2401c5d18b1f20fe3b5464f8f891f3a35047ec8fed20062e5c834907d21261a2c2a2800b0f8a1f3416c855b0fbe1fa43f984fb072e133c8774397872e0f1c3148c54820f041c22f46eb8836367a21fc43f18ad1a2649b89348c170f94490457f90be31622a7c5ff13110a1e0ba82868a8716543754531930e14c20c7c18f0a850b462a78c528223048408842cd85a20b3209cc13702710a4e30882928533182c14c4045867e01120ffc57f03fd19de33a867680672124344400d801a00ca33ac3990ce924764cc891c886f169c21b419d833a352a692c84d1a4a0bba14ac8d305292bae2ad87e28b0b2564575450b8b0a142a588ccb50cf52bae57589d0960b0bac1f7453195be25644ea452b8a6214ac09343db86fa0dfc04083da943b151c5888b051645032610c80c88f2b15dc2b2474d80fa320a2ebc74d0f29163e50e8a1f0e4d073627581cc8ad715ac2c785648b3f0834417448f8b3e123a149c5710bae11c414946eb8bee1baa644c48d00a632226e7cbdf103537361ca84209b971afc0344531824e14c46a243a386060e8a6e4cb53169a272259bc4a30bfa0c0c2918b369b8f002c3e28eb506f1239647388e49b872b3c23182449aff151c588836f1afd101e7c08f950d6a101a6dcc761119a18fa6dac0911931234656488d09b53421c844896d0a6e1e126d2cdf71bce0eb25dec18f079e2ef26d1c66113750a662bd82989b172f6c4ff4cbd8cb6334256dccbd03691b9656d8ac7157502d600f801d002e313405a86e4828712fc0a148b19dc23b8c1ab88b11b15358e7ca8ce51b1d273e3c2827692eb023420c83e4924334e44904935884e273c5778d62899b13344ba486b90d624f2254c4a912692ace23288a08e4723fc3914a8f9daa19d46ad8d30911f3e2c7ce8ab2870b1ad41c248438736121464b40db9086036a1abcee306ae3b8206ec15502ea18ca06dca8f01ba036c4474d9f9796212c2ff80ce9b3325a40434d8f8d6a359a2c6c59909461632044c08101111e4662b8fd10b021e422c8c5910e3935fe84390890a8e292c5b887349ae70e7c6b7c44707c9153e44c854e9ab703143c244879bce19bc62686e7090d34fe2bb8db090bf289c42f472d8e6a1cb269dc93902ca0e3a692c947165934666bf8854941b1e247ec45d59d0a2832276c5d509d9274e2cd85a113a532367668c8c9a2b0bac37d4cbd997a3342647cc8f05c133e66988cf88ecb35043b24d0388f207e221bc437060133e67668ed5197a0eba38fcf890e3d32366988c8c915b34c46bf471f915a1c7a67bcbb113d932f675a86e68d4b12d43524ca5993e356a650c2f702ae0542422c3ff10891ea62a290990f51327609e814f02ea2c2264acacf08c62b023d3c97d0f4d2a9e73e88ef0ce62a9a3e7cc511d6a20ec75f87ce991b3b5442a450b85d20d62047c08f18a5064e009800f0326142a642c5751b51)) (q (ReplayFast.packedGroup 6 0x1eb684c87ac87830f043d747db8fb61eba2adc55b0f5d1f7e1e087de8fc70f043f146b78fb61f8a33ac6750d6d243669886b68f131e247ed47bf9a823f6a275cc0b18990fd646384ea816b1efc1fa4017802e02d20e3c1c71899008600c802082f705ec629461393262bd2148c6130521241e1068d488f7f06743df43bd877a1f92219c4330fc923e668785de8cab15b4045892a8b4f05ac2d3804a8adb17bc121856d1645082e4a18654840b3a3c748820504150ec61d88581079523966118752917b20ec6ca437b8d2a0dea38bc20f0e2d223e603883b0e2906760ce822e897f0b4425f82ee90fb2a1464b486b976232c2428cbb118b636d2346cc53054a05ac2fe85990ae6128c2668a7102820ccc1ff89390d19213e843908912da351a29cc21b043214e2275c575032e15942cd891a839315d427581c890672f6c4088422905b35a46b84825832e2c5207fc06301fd205631486d6818f031c191480b95a620ca3e3c5d907b91eae57c8ba88f1f0cfc3c786f48f233f942c089008f1f01d4679477b836a1dbe7f287908e2b1c545e24737941e301c2848d9d03c1060e0c182ee8e67165c53847258b2e128c2b3408d8bfa023420c8c7d19d22f9a38acd2317951b5e25188c68d871ad46b346a594062f745e48bc302ed1a4633a8ed48c4317f419f86f502d233ca30ec7951381185e1d08cbe83cf2f6c0f3460994f61c42303c30b0b4e144a2e2c155107617122c1c5a11015085610a8b14852b12d43fc4187830e0a52230c9410ded0b0e66882c30d050a4623082910b050fd668c86f1058639ac1fa45df98a61b5c44c8b848b97172c2ef8ce68333314c41d8c05033226ca301ced51d7e067455345c99fca16044bd45c58efa242447245c38c4631622e0c725064116ee2b88ba28b5b141c82f45918f1e2c322b8c581199515b623e8cde880b101462945258d22354a010c01d004215b225ec4bd18a514666528fec8a1318a462a44c18b42069426044e59fda1ad469344e3816e1512053c0a705c1135e2cb8c60893b04d4428849c898729cc260c6f50b3912fe4128d20897b21446db4473890a03a21f6c88f1fb10f8e5ca873687c306ac6d743858ee632421b9cc0100110db683587c6864b14241b842df8c6a33fc2b2428b8b5a0db2141cf95070909e63db8c7084831df45ca869b1212120a117c32715e1032606482e083cb285c29f41e3941e322a0f0ca0f180e2f0a0ecc83514d9075616a8a85176d069e43582d4831732ac1ee415998ae020420c83e2825701f42e0411182c2153a071ca230ae1036e1e38c7481930c0c583405d90fa25e2013cc55041a31ca00dc9fb17e1004625a8c550c3e25fc0138c55051e08bc629883b00222f74501801b031636c42dd818f0aee0f4462c894b1592061c5be8749052a2ebc36988991709006e62a818b003500464bf80108037079469e8b3503b21a82008c4b518aa187c62a801b0bde01742d3830b004e00440648c5917b6036c05c818b1629036e62c8af902ce20b467d851c81a324244a240c98bde315c147818b079e174406480d10c760b7c1e2401198aa187c62a805d051e004414140d182c2149428e405d98aa187c00d8c5500ba2b9c0518027051e062c1178c5301a21c2457380bd0bde315c1cf818b0ba2105430b860305be036a068cc5915f22f6c69f88b5180a20ec6dd8a3d0d4a2d5c5a7811080bb315430f8c550c0e0a94155801b051e062c1418213109e2b9c051805d18a63014365824080bb316457c8bdb1a7e22d200dcc550c3e31540c5801b131616ea00dcc55051e08bc3048c57031603442cc829918a620ec2f7839f0256315462b8027031603442cc828f045e314c41d85ef073e182410c85b715ce017406087090c762494301830900361ccc5de8a6f05c220ac62c803717b60fcc0e8814d09ca1c4202ec5b7004e315c62a818b01a20a641cf828f117a181c157815918aa009c30382af031622f4068821904362b9c62b85b70b320a642f7839f051e2f6c69f805d1b6216ec30e856f07e6293c17580af17d21bec5c98395029a00c40e887a103aa11a407189ca82b331641e78bbd06e611ac6e685210062135c5a8412b966a1884264828b1832339c15582af017a02e438483ed18b217645738d3f07e604ac2f781e3127904ae16a882d029a2fa438885910a31038e092867a80bb315c1cf828f03160f3c2ba8bbd190a0f1456782eb09d60172068c5c3097e12f46af402798aa09e40d2861f12ce314c2e287150b42009c3d58ac912be12ac2ce81a70c1a25fc19c8577072a2cd41558c051076280c5ee831b0e9230940688ac91b9a247a068c32512660d0452e402798aa069430f876f004e13042618d5e804f315438a876f034a187c59a802704f2259c62c8af90c1a15dc3b18be912821b0a013c1a50c3e183414f82af18ae0e7c2b585d105261724239877b14460c74399847b09c60f8403e80e302b21c1c5f180d103c20754013812a8ef7315c1cf861f034a15ac2e88293149d1dbe38a8c550c3e086410d85c301c5090605182411b0511ce25584728e2b09e44b38b3f0d8716d46b846a598a63014369803311321dec16e460393ea347c6e145c598aa187c35245ab95c63032120c24118a512262d584888b671b0c4bc43f58cee327a13cc3f5140609e462a861f096a22fc4c58ac913d2) (ReplayFast.packedGroup 6 0x7c62c87370e2a314c2ff816b0135008604789310c520694059828f147e0ab401c804f070230ec83a8af11fa22b94246830b011205845ed802109762142010c1a5051e02cc15683810b32014c0108a3f126218a46448fd120ea30ec572808902c203942cc83cf094618b41808047010e111c2de81671695039682f848d0c22186c0c585e501ca39ac7e88ef9002214148438eb5016103960f48b5110ea07b40f88a2301c9062e14780b3195621f200fc04f051e166400f862d18a60ce449c41619cd63be40088c5920c2141c75a80b081370c1c49c408f8022058450780390166026c25d84a318b22f6c15a8c53011e013a04dc1610136062c629835b00710ad660388bc8317004441d87371261026e01c8c59035a026a013c0b3055a069459a8027041e336a00fc6290f92283c0298599055a0694010862d1316062c0f0801f15c613c20c5c0b31955026e0b081a5013617ec01c87c90c520ad204dc28d02c2316414980390f9202cc15681a5091a150c04d86290569026e2cc830b0882014c04d848d191218342b589a9152a288c18e84a1022a0e2c0c542b598a620ec603897f097a242422a801b0d3601642ee87ff0a61062e201830082c3069414785fb0c5200e45728c530d9a10a40b084bb10961dac50b8b1082c3069414785fb0c5200e457286cd002210a40b0803901660ab46448599133e18b41af804682c331640f2818a813716640b0809b16a1062e629890f1621011e02380c881633e0462986cf201e3b2c2c08fe506961a2c68080b7113a353416c804d11461fc2026c71f161a327a01cc59915e23f4405982ad034a00e4507804d051e24c41c08a3f0c52212c0588af3007a32c403883e707fd02c60d280b300220a3c51f8a0f126218a44258e6b06960ab41c08c3b15be3e542cc90751df23e044bf8399192a1f9c24a8cab03c2314c7668a6d02d6353475a840719720ad45ed818b149a1bac82f825101610ad6008884b051e166462c8dad07ba24844b841e18e6e07846d687c6831b25cc65c8ab8811f05ac25d84b7176224e447e808f0c5218020bec83b180e283c39b894f11790136026817c831706940b585990bfa0ad426a8a090ac602ec49c417d8022314c41d8039180e25fc56f8a0f0b3202cc15681a5051e17ec22e86290e6e07840be8c9518b2176424a899f031502c635a8f951f020d2c2718d010fb2403c1cc84f680732bc405982ad007224c41c0861b0c2202240588c410bfa24e40c68559158102c601c8e6b06963b2c62986cf0d1630ec2c08fe51f2a41d45788fd100223be47c086b5073234043ec87e7185a228c6a68eb50749022614780b3034a027423780b115e6210401d803d00e2045c16a8a850e9900e602680390946316400889310c4a18a4629890f08520794588404d9882004421480b3055a069414785fb08ba1894314861112720bc457385af091e06942cc816b055a01340f481f5012a17f405984a3133e18142c98b5107ee045423e8089141116be62c81e50b5e15640c645af92fe30a4186869b19ea2c4423a881111c61ffc2d74039926218943148011085228440d280b3162a0a3c2cc899f0ae600e42b14a1198b20794629890f16210d4e64f8a10807311bc1a9834d022e00e40644b15926218943148c53002210a458f8af1126218a43128011085241d47e88ef90a0e2c5258fcc59121e07945884b159fca160435a8f951f02314c3678ecb064e1a2c68087d91146403c75a80b7113a353420387911746155c06d9061121e0794588c97f19ea21b416e4b0d873223821d2d00f1f2a3e0435a8399197223841d2845e8c5f27ec3174b0b93f6161a583c97f0e912bc64988c3b0c522b24501897f0e912b0614780b3056a310449c811b0ee921f6517804f091a058403a887c89ef13dc55c4a5d9b02297255cc8930fd2349c2dd80da8e173e541f68d2f0ae2224c3854a15909228545e4470b8fd21c2a51ecce519a228f255bc32910d7165c4354aa7997225cc22f4a7b897629c253ac1fb0a12230252ec3bb01b733543e280da947b34bc22fc5811fca1d943c88ba30aae349c22f4993909209223f8c7e90fe11c2e3f7870a8b871ed42e147f18fde1e44385c4cf1746264c63a445f9fda2e744d985090b590f361e680db923e117c06d45c38fe2141c2e1414182820ffa045c08b0e1528466b18108873b0e741d08d3b1509272e75a8ecd11c23e54628865112e6272a2d6cd6d0fe6133c2d683b2941b155c69689b293fb10e447d49cb8d6a349a3f8c3cd0fe126ce6b687f3099e0eac2d6c3c7123e178c2d6895c9327264c1e347f1899e247c3f849b1972a2e2a4c9ccd5123d168e7f687ad173a0eac4ae85a28a531fdc294497b86f214a24b3c8350a511fde3fb88348bab175441a48ad915a2152105c20b18ad1f6e75a84e28fa72b7c3e944f789ee25ca06ecd2707da3eac06e8cbc8d8b1a1c50646b78d6e1b143ed495f993e34b21f6cf9507d9250e4558b650e0524ce2c88d6d123e1eb463a87a9211a257460c905e8b4742343d445018b4614021d6c3ad033a323477c450185521402449c5810d6d042e47382ef0ee2224a084c7911745041e0858109020d171609d85c4893b048424e47f7864e1fdc11745d591de37142ea44fba12613ea2f1d0930bc5117e848845e923f42442f147afa0d641f2267d099099d))))) (q (q (q (ReplayFast.packedGroup 6 0x6743f38a6d1a9a0a3c06c80c319ea0914156863d06563f443ad8bcd11461c4475a87e916be2e6c47080db16420d4a061c6291a3e030a06ccc5917b626ac32183ef196d01ce04480a718b2058403c801115f22f6c02881a5001a0a3c46080d9148218441808af3007634f404e814d00e6111c388832d150a2d8c18282db03de345c2f48974814f01442378089034a0ba42b98079014e2b9c4bf803d05f60ffc1ac89df084e1a743e58b250dda0e7416b8cb1061a274a06ac97f15ce20b2053c1a50b421e7400686ec80a3022448581650022014462c8af9014e3f445018450814f403c0b2808900a231640b085811fca188c0088c9d20be007c6fb8dc503e21f6c77c8f811a023b340e8900f02ca02240288c5902c216047f2862300222be45ed8c9d20be007c6fb8dc503e21f6c77c8f811a023b3415281a50b420a3c1808e6b05a61f9c5368d4d05b2228c3f481eb01aa0594044805118b22be45ed81f1034a05ac053820d09721c1c67d878a814f168403c8c5917b6069437a80a7042635ac548872317361c443ad846505e224e45d8838a814f01e437a81a5054a169c0b583810d5202f431d8bb1150a0be4053878a81ab036c5d187910e3e035410985fd0e463ad44708c9f1dc2333c1108223009635ba06acef91bee371473582d30fce29b46a6871f03e60e041d68e0b0f0a03540af43ad9bce0eb20f5c079054a29544f1820d0c761bd45bd41d19f2a2b9c4bf86b50fb2028c12b8de7114606743f487e714da3534203879117461f14267869b18ea109c1e389d7123e2c843da8b9d1fda349c4b98c9f0d220c04735415f83d6057c0e8430198b22be4180438b946e344c17586f68603150403b4165811200440288c5915f233145ed8d1f17920594044862914aa083403c82a5034a336c4f180bd17610596573897f0d363722028c08919360044028897f02ca04cc67a8ae7011206941478b951ad229a45c58d71061a277c64283cf088e2d1c5a980c9190e23fc63e42fb895e167a156ca031a6d0596314818e80a30224028807902ca2f7c106800f071d0936024884909dd04ce5978705141e2cbc380813280a302240d2807917be1bd4595863b00a227da0ffc68708bd07c600881f10c4a18a40ff8ae7049a285c47f897f19ea20ec0f38c59180a02240d282ad0626225c5348c391ae2025c14783cf088e17f469c42ad83fe07b212bcca31b06107c4018426849b3014643849d0de62c0c4fd41ff8022079c62c808903fe12bc106882e83ff0044044807903ce316437a8b2b00a228aa0f8c01103ce31640c741ed8b8a04ae5ca8ce081133434629808900a600440f38c590ae611bc0d285a106521e740068a7b0dda04ac5ec403998a620ec01c40899d6a25fc629801103ce31640cc81a503da1e140448c8483db07b4312900f18a600440f390610b0220ec31480491fa23f947c08ecb003e37dc6e286cf0d163be46808de7033a1f9c6168d4d05b2228c3f4897f18b2238464f88891b1e1e445d180df173a3fb43628cd10d0a022473541ed98a6014c00881e718b215d41478293180a20ec0d285a10d4a2f7c4638177188e064c5ec833f06d60d9c1af84c10c762a146af85d913c6241420a805f055e10344188419063a16c40ff84c504ad00e62a0803883d337dc1698a8e831b37dc3738d5b0c25062e35a8fd11a5210c20b0c01117b6283c0478cc51b410396203818c81bf1ed428383cc808f3e544bd8379201e16047f28f810d6a0c9c68087d91836228c4a987e91a9a011a024ca030f49011e06d84070211009e6298c490d3624243ff8771126d007e05982ad0022007c49883810c52009c31c8047041a083c024869b15b9011e023802680931bd412640278166007c02481a500220a3c51f8161003e009c06f897f034a321414783cf088e039447f8095172a1a6c2fe860a82c3316457c8bdb084604564bf8ae716a629a2072c1a5004e0a3c1e78c8501be30ec498862912fe2b9c59b84f081bf007c024805398a630145ca819918d23382024c0b3055a0e042d08053009e322424680df012a24e402482fb191d037e24680b3055a3224013804f051e007c0d2801118a6079c62c83cf190a2f7c2ba84470c2e31fa047cbdb0f55011e686801e804f007c0138b950022011c0f38c53012a2f6c57c87630a8202cc5c0897f011e069431485fb051d023e04781a5147e0a3a047c41b0846112c04784650d3219e43448a9b13362ce4596408f92fe0c6c5ca8541083610e4211844b08ca2ff434c86790cfe1a24546849913b210d4216865c804f007c0238af90a82009c00880770c5224c203bcbdb0ec621b45c08465132627fa013c2ad0166014c00f8011008e079c6298095091a045403c8af1034a009c26384af09961bb437a80df1741009e00f8011008e079c62986cd0a82009c31480e4808f007c2a08c59008e16843668bdf011e01e40b08cc9095e1bd403b80e482c3023c02386cd003e1504013862901cb21b42328b9512fe2b9c34d8b110e922c0c4ad87830137265c4ea408f803e25fc044403998a621b401c4089972a314c2a0819910da16d434d85c5083e0b744ad8cba808f007c49886250c5215044bf8ae71ad22c4201cc5b51901008635a8f95201e0e645d188e112be170a00fc0b3055a06940088039051e24c41c0804f147e18a40108a0f1096) (q (ReplayFast.packedGroup 6 0x2c60088c53005a31640288ef9003e37dc6e280e31cd60b4c3f38c2d1a9a018c05885810d9e3b2c83a8eb50095056e18882d102da153a088cdc50d16340416c82d31afa136c06c40f980c600b462c801118a620ec60e862901f23f44501898f089a2c0427740f980a2018c0168c591df2007c6fb8dc501c639ac16987e7185a35340088c53016216043678ecb20ea3ad402540e3802200b462c8c5310762f6c03180b101f218a40f280e281f316640d288bf148a16e41f0862716f615ec0e284230c76357c0d185ff120a2ec45428489063a364a071c90f10da27ec2328ae70de50366807808912da1e146f380d8816320ec50782b50e6e12ec45f406398a6018c37a8051061e00b462c801110762f6c19f8bb102ce28bc2ff842315fe27ec0588fd114062b242c340b180a20ca47c08c530d9e007c6fb8dc51d963be475a80b7113a35340588011005a160483a804b1cd6007c62c876317b6314c4848d9b00f503667f28dc50d16340416c88a30d22327c444808912da370407c827703fd02c600f80630dea0c3c0168c590022314c41d8bdb00a20cfc5d88167145e17fc2118aff13f6314c62487fd15ed018e75a8062814f31645ed8df71b8a1f9c1698e6b0ec601ea031c0510022314c0168c5900c601cc00f898b055a3f4417a86cf1bee37147658ef906523e045ed858120ea02dc44e8d4d009639ac3b1807b98b22e04487886d13fd012e6e2868b1a020b64169905f18b2403c4708c9f009501ce507888e80c70e8403e80b9002200b462c8bdb0616314c41d8599034a18a468f80630976152c2118dbd056a12241478781120a017c1f2880d083220c4129871100e600640884063817218a41d0830b0b3206942b2806318a6007c00882f5005a316441d8c0715c620cc382837a80e7104c20b830b088e25bc2388a230cf60e32031c78113c624142bd856f00be0abc18e840d07ca11ec2f2863480970224843908912da14dc07c8fe505a6238464f88891b8a1a2c68082d90fbe417c62c900f0112117c4b686870f0a01ea016c05106160044629883b0b3206942518bdf005a01cc0258b0100c6128c2cc899f034a262c19f86f50952059c26a84dd09b2137c5178a051a861d542ff85bd055a098438a83df189e111c43683ce80c716742b1862909aa12a428d82d50bfe0bc42328714809719c4830807318a61b3c00f8df71b8a3b2c3458ef900a22abc7c08d010b320c2c2518441133e141c1498581201e41d4008898b0dea12a40b38eb50a3e28bc05b8063113a353416c8815055a3f440258de70339012e4708c9f01120ff414980510b3212a42518167145e17dc5bf851f061611040d28a0f14423664071804a81133f94451871f0fe101ce33883a100fa0bd401680510b320c2c2518441133e2abc14981a5131601cc4088b131632205415688c70c3602241d0807d01720a4c33f864713762b3c2868969088e104c0fa838912d613f44914089851e0f3c223850d159e11ac69a8d5880e7262c03e80b918a61b3c00f8df71b8a3b2c3458ef900a22abc7c08d01094616644cf85070b02403c83a801120c201cc7f28815055a3f4475a80b7113a353414782d911461fa406d8ba30f221c7c64f88e106be379c0ce8e0d17221544064407b926a3342039c3a100fa02e402884a30b32267c149830b18a620ec5078c07102a0ab451081f90a1a10fc1f883f908260a345ea85210a35018e0938ceb1a8900b602884a306160044629883b0b32069403d8063005a41845ed84230bfe1e3c28d84d50ac500b60288c5317be01ec03180890946004441d8599034a301c01681e3084618a42ec88bf0aca130c3c784a907f201ca044c01f1bee3be4008900f102a19c4629883b089a3f447f286cf1b8a3b2c3458aaf1f023404283858120ea1bd43c7830f11423ad423280b7113a353416c88a30fd2036c5d187910e3e327c47082d310da39aa031c67100f6017c031807d00a2128c2cc899f06160044629883b034a262c044906117b6108c2ff8c070a360f9457384d509ba136420c8a05157a35443148abb0ed607944fd408980a22abc6298ef900f63ad402f85070616004441d9075011220542268fd1016239ac1b58c990ed621b4559408998a600440f1881480f72f7c02884a305260c2c0088c531076166405386290c36113403d906117b6316c3918a2f0a36059c28f84dd09b218ec527828d053e117203dc15b02be0044629883b014e18a4226861b011201442cc830b0946110414980b9074201ec06c8c5b0a3610dc5bf851f01c60e020afc6f50ce1056e25181a502ce056a071c29f01c61fd206ccfd11fca314c367801f1bee3714765868b1df201445578f811a02128c2cc899f0a0e160480790750022176420a81271d6a02dc44e8d4d05b2228c3f480db17461e4438f8c9f11c2379c0ce40a780a2166418584a308822f7c14981a500222cd42b2856b053e0abc3fa8a23063a11ec053883b00fa0e844f5850d17ba108a053c4c30952134c0d0408980a2128c149830b0022314c41d8599034a301c36f802d03c6108c31485d9166a15942b5829d053e0abc0b6831d145e145c039c3fd09a10146044890b0022014405081f11d9a0224152801f1bee37140d28ef9201e029c62c905f193a2f6c0b08af90c463f942c080731f2a2b9c4bf86b51b761f6405182571bce) (ReplayFast.packedGroup 6 0x172406d8d7f1aca292a006c03500a2003403c801f004600ec0328bb105e231040a08629034a0a3c25c863b147e212c232875b09762f6c15283811ad61564021868d007a11bc07c869b15ce05ac2cc897f0e2201a42a7830d06061bbc41580a71a79019615280f90d362b9c62089ed1852262c19983ff061a24e432089c90702025c40087090e4d00ee00f81a5001a0144152803b00f203e434d8ae718820504308861b0c523ad414785fd002200d45ed802302d6403c2cc8df71f0225fc6f38cf5055a3f4406184bb094612e45d885590a9218ec17880311456010c1c08a3f0f4235ac0f2806505ba1d6c38882bb0a9e08c40ee830d13b627744eb89d903962bb4216826281873e546e287db1df2340435a87d90b023f9445180b70bfa3b340b5859920ea00445a880cf0b5214ac4eb819d117629b4058c8e1193e353455340a7933600b458083ee807700d400682a5034a0044147803b001a01440b585990c5205045bd85fd017500ee59787050e020cac390401b99a6006a01ac051001a05ac2cc8c590526128c14782fb031e00d430d8c410bfa2d440d3863b16fe1dd2011c01f1bee3714028800d0022069401180a702fa3ad405b828f006a17f4061905f18820504308861b0c5203e47ca85811fca15f401e80a10d9e05ac807859920ea3be4058897f0d6a0ab4735803b013a193c6f387d91fa20b4c22389871146254c3f48d4d01b62e8c3c88d63193e19dc5c88131024e0b8c18183a9018d029e006828f006a008c367805102d6403c2cc9075003e37dc6e280111df23e040588e6b05a61f9c6858d01014e3f942c08c4101f23e544bf86b51bce1f640a08629055a3f444518eb512a6353465c840708be1e444b98ba3193e155c33b8e0d1c162e446d48c5d01b6021c82f4141854a278c05e872e81f317f40b581a50c4233cc05e8daa818705ac2cc81a5094613340a0845a8163008c008883b001a01440588b810ec600445ed883b00a205ac00f80790bfa06b41ad8cf30c0e12ec17880bd008a108c388876b13fe2b9c484888519fa1c044f840b195ce1a6c62080b10c5207940ad40b192fe1d8c5ed883b034a295439780bd0b120a6c32f8d050cc235ac25d85a8814f004400f8a0f0f4e0ad458089fb11a9008e006805118b20a3c338818f006a0bec30d828f09460a4c0b58599188217f45a881a70c762dfc011403581721c5a016ca7d134218f450b8748804f263c5018bdb0c522a440f28b010c5d00360088c531076166400f81a5001a2b9c4bf828f01f22f6c0588027097612e425b84230c7600b47c0803d07ce0e0c3d08bb107fe158417880351522119434e875b0e22236443c88710cc2353c13989d0805b314c008883b01f22f6c01384bb08462fdc6008c07096e12e431d80b1051e007c0068de712fe2b9c7ca8581201e069477c802d1fa2280c564898f055a2a4406180a7183e241444e8d4d1972058401e823509fd058682f8fe50d6a3e5462986cf003e37dc6e28ecb0d163be468087d90fbe1fa4008894b07de39ac15782ab17b6379c0289075034a1a6c0ed896502c2421c4b682431afe14cc3948a230da624ac20f8dca82c3036c5d187910eca25cc64f869119461d0c5bb825a804f02c482f80f9051e007c008800d1bce1ad44bf8ae71f2a1604629883b0d9e403c02885991bee069477c8161001a25fc629883b180e009a0b0cfe502c202c400880f917b60a3c4bf8ae718a620ec0288599034a280c564898f055a252c2c380c30c521c1415586a10f2a20cc4088d3504b617fc1f78b9306220b446df8d7482c33f440168f81014200f42be86a10fb218a44518a7d03ca029c44e8d4d02c2056c7354161a01e1fa40d285990d42184430d86291bce3b2c629907502b600ec69e864f03ae2d444c380db17461e446b18c9f0d2204c41d4852a805b1ad462986cf003e37dc6e28ecb0d163be468087d91fca417c0088bdb00a241d4451802d1cd61d8c0afc9091b3601ea016cecb1b8a0b4c01687e7185a2b82058c0f9002200346f386b512fe314c41d900f094619c40c78629055a07940af8f81069a02c40ad8e6a82bf004400f800d12fe01440c78629055a3f44629883b01f21cdc7f281e50ce2128c6f386b51f2a16043678df71b8a3b2c345900f20ea3be468087d91146056c735815f069a02c20afcecb1b8a0b4c3f38c2d1a9a3ad41d2415b921e2c4207cc01f002200346f3897f0b02314c3678df71b8a3b2c345900f00a2166483a8ef918b241842518507133e19c40c78629055a3f4407c8fe502b6371475a80b682b722746a683bd11461fa406d8ba30f22101c6b1834d193e3ad4031860281f325fc629883b180e009a071c7e91b8a0b4c3f38c2d1a9a3e547658c5319ca358c22f87911a5e2e8c06d896d1b82273a058cfd118a61b3c00f8df71b8a3b2c3458ef905a61f9c6168d4d077a3e542c080510b3241d40d280110a0e267c75a88e1193e33946b18aeb00c61a14668870b1a5e41840be845e80c738347058b9118ba0322016c7e91ace117c3c889731746327c06d8691210e42244b68b73103d0036031828f005a3e04237800d007a33dc05c807d01d900b61478063002200b462c8bdb0616314c41d8599034a038c07c84bb097212dc211863b01623f445018ac9131e252c53a8a910b06330c4f1896117260aac2fc815b030d))) (q (q (ReplayFast.packedGroup 6 0xa41758eb511c2327c4b980fd18b2141c830900f18a618a435a87650d6e1fa43f781970aea29142518565005202bc1478d1f159225fc4f487eb100a20ec7f28141175e16dc13f88cf09ea00c454389011746335448f87ad18ea1ea4846895d173a3fb46938fcf094a0f4c4da41419fca1d941e0806517461e4437f8fcf1a5103e63dc876c81eb014c05bc4a3118d008677c800d18b2315c05b80f50d6a3e543148fd120c23e048078e7d183e309411787f70a5234043ec802120ea141c0a081611bce08bc73e8ae70d3625fc62b8c5901f2369c062892f12aa115c18881970d9603244ef8b8a81f341d40cb8c590a0e128c35a8f951f023be42948d010fb21fdc4bf8fd118ae418480780f914da35342038cb9157225cc646828f1b5a1b2c031858882c33f942c088a300ca2e8c3c884071a9a3ad44a9414198b22b0c62b4109920e357a031cb8b0166277c6fb80630ce503e614786e10b110086830900f0d6a3e547c08ef9001a39f46f385291a021f647e8869b15ba3f9462b858111461fa462c8ac315ce25fc21389df13b627640518b95116235a453487f7045e128c5a38b57004221b407c8482804339ac14781971b5a19bc2c4806301661c2475a8df704d2254c05a86a31a9a358c5ec87911d9a008207ccc2313f903d605b862918ae031c62c40d38d6a349a067c22d045628b2065c28f032e231c0c98589095a18ea063c4a317be01e42fe830b14e614f4306820d02d229fc2698c2e816f18a405b8baf018e1ad47c0800d1cfa314c3678ecb00163be46808f950fb20c9c62c8fd118ae4184807858101963f9445187e900a641d428384210fde3ad41bc889d1a9a101c3c88ba319aa247c3d68c750f5242344ae8b9d1fda349c4b980f51a0e3302065cc531076177c62b8c5318b212ac21083f5121222e2063c0b718b2315c31480c397be176c6e640b7801a3be46128c1f0c52315c8308c590b0202dc02990750a0e065c36586b51f0239f462986cf1d96002c6808f950fb225fc41d8fd118ae403c4848b8b068208bc3fb8405185a3f946a688a3080e042403240b798b22052008c34b18363ad4470400d801a0044629890a80d32e8c032c7e901b500ee7f68022801b003462b8ac9140600ec4a5886700ca063c314806880cb0194314897f0e9101962cc800d18ae2b24501801118a60a940d289e300ca27a201dc03b0c5201a2037c847049901a60068c571592280c4bf8748807731640c740118076004419840238dfe2972008c599001a315c011894b00760304312801110762f740d28a030b1a18c4564886710c6298c1478cd900ca01a425d84b910960ad40c38ab51542330c222844f087a2eac079891309d625ac02f8b5913ba1d3c6de806f019615e417040698b3218940d286e9117e09c421e84ea8077008c008800d18ae009c0d2803b0d4e166435084b7051e00f427f8d5f07fe0d4403040279076009a01dc023001a315c501883b17ba219c01d862915222c04277403b80220034011886718ae00ec4a58599034a0194008800d0046219c62b8a03007624c46fb828f159216648078eb5034a1d244f4805080cb262c2fc8cc30b722582028cc25183e3e0477c8de7064e138c68080b710ce010c735839912a6353416c905f18ae2f74501815d10c62b244a581e720ea20ec3678fcf0b120a0476582ab11c2327c38f805109760ad421181871fca2fdc5bb855b0e861fa43428cd10d8a3fb437f8ba301b6213c4d9405198ae252c5ee85650f2a30fc6c28bad1b71010e62b8a030d7217e43af403b9592252c501883b17ba063c3148a9106ca2c4c4c28a4302f226da01ac70901a5008e62c858d001a315c01186291592280c583402398b2063a00fc70911d9003600686cd1f2a01441988f811df2007c6fb8dc5006a39ac16987e7121630b46a68cb918a61b3c765868b1a021ad43ec8ae70b022ac415782ab0b1a417c62c8625034a03044828011125a166483a8eb511c2327c4b987650fc6008c03981e50f220eec01d84bb160216e43748d5713f611142bd856f1fa2355469380970b922e1c4f880db0d2e292c01988108077014400683310d9a1ad47ca8f811df2007c6fb8dc5006a39ac16987e7121630b46a68cb918a61b3c765868b1a021f642c08eb511c2327c4b987650fc6163482f801118b2008c039879107763f940f9907503f63f4469385c91fda16b406d83cb1b521e340da8da50d79008e028800d06621b3435a8f951f023be400f8df71b8a00d473582d30fce242c6168d4d1972314c3678ecb0d1634043ec85811d6a238464f89730eca1f8c312897f15ce0e6c008858d18b22f6c55882ab20be030466c828f034a24b42cc90751a3e307c6128ab5152e008c62982b5180e16ac47884bb11b61872011c7910776008c2bb8cc316ee1e546a18445068a2ec42118dbd00be2fdc3a780cb0e5a106441882cf03960c4c01f841f16b1008e54b8ab5184a307c62c8bdb18a6008c0a6876100762eb458b85dd038d00ee62c87610d6a2b9c5ed905f08462fdc01d8c592112151c58e872d030d00ee06d85c91a4e3f444a688c90cc6276c3964023952e2ad460f86b515ce417c62c88650046349c7e8894b119211b4331863f175a233201ac00d1216007c2c68c5917b6314c3b1815e80472b9c6298c25156a2a5c432802318a616ac47889c08047) (ReplayFast.packedGroup 6 0x36f4061411f98a61dc4484807b070e06cc41c410f8b2e1aaa061cc53121e204c699813d029e3084513877110da24241c386d90bf2202c186851b0b36165c5c589c5090502c614781970f02201445c40698186142403480b3132101a601080c300d202c43b1850915c621b436a89910e1206ec29d87a7042e043a05dd0751f0202ea087cc2311b102ee36285711746155c4d98591035a06d2058c0c3017617f40588d1f00422f6c034886300f22e043b1850910da00cc4ff8811061e25843cd845305d605b44c88709017a18ec5d88cf3150a24f441f859b1316161c4cb8b8a817702c40108bdb00d22e043b18c13128200cc6b840b19a3e00845ed806910c616047f2815502762c8477c80c30a123e04807800d1cfa2b0c05880211a3e01a4019819f1ae102c683a81ad1f2a1ad41938d07106a259c68087d902ca05847e88ecd14da3ad445180b080d33be46128c1f0186003437880210a123e048078e7d0c66064c82f804300d2043c83a8179027e047c6e38d01051e065c4c880b301721c2405e8df717622b8c436881f11de17545368d4d05b205f40068509132202cc34780b9017a2ec40cb8bdb17021d8c5dd82110be20fbc59a89410556232c4f886db13fe238c18784530bc218ec0b6859b0176159a0bec17d1fa2067436d8d771bce27c46bf86730556323414288890e3e083455c8973031e3e520cec68f10da205c3408bdb17021d8c4ff8811061e211c3cd84530c76108c3e8816d0bfe2fd44748307067a246c3588b8f06dd063e2cb806a82fb2e043b187ed0d721eec3638bb9048d047e09f818f194e26440ef811e82f300840c9804300d22f6c5c0876305de251c6cb86650c7e2eb458082a306aa19fc4ff86db127d043e5ed8b8115f2300c14b8c151ad61e04059870915c635c42818d768087219c02140699fca064c82f8ef9184a307c06180210a123e04807800d1cfa160403c817920ea043c0be8681102e01a45c088d080d33f4403480c300422f6c3b18509132202cc0af40699b8e34040cb8991016602f46fb8bb111de17545368d4d05b2228c0d084070a4a1e446bf806882fb043c0bc90750b02064c82f8ef900422f6c6128c1f1a3e030c5c08763001a1bc42848f81201e39f41778a4b128e365c31f82a306aa2db45b3867f1bce204411787f70a5205f46808fd1132202cc6fb87430ce624340af8cf9191a06720d1c6830d0d068631085d2833b0b64044410f82f2030c0c98c2500422e043b1850917762efc108839f096a0fbc3f68c15135a172c17585cf032e010459a82a905be043c18a8cb50b4a2bf45318a5f11b219ac67082c7171e10b20bcc19300422f6c6128c1f1a3e030c5c08763001a2be452d8c13182a1a0440b82eb12822d745ad8179033a2d6c5ae88170d02150403c8c25183e1d8c2848bbf04220e7c2fa86670f0229cc6b8868f0a0627ec05980bd166a1ac431b82ab13e6171c398842d03660fa20cec86d0d1e140c61186b1179227cc59d8b3311f6120a0c9c0211702064c0618509033a030c0108bdb17021d8c2848af91a4a1a040638178833b06b467089e68327234462b418f85de1e04059811f8e1224242d540c38186314c010876317b6068401084a30339030e6298021121e2f6c68f8b81030e030c0c7819318a62f6c3b1807b15c6242436f868f0e0231e42d5811f016603cc4bf89f4834300cc03d419d98a6243c41d8bdb17021d8c436890900660b7416888db10222b644a085ff061a2cb42938a9e8327314c603883b17b6347c2848a6507e9063e62980211702347c5ed890f030e030c603883b184a307c3b182ef128e063c0108c531702347c5ed890f030e030c603883b0a1229941fa418f8cca18fc1aa8b67054619fc4ff86dd170a295c56b8902830f315c433815d1592252c2f640c39a3e00840c38193030e00840618c1f170214240c788170d02314c41d8bdb1702067425188c6833b33844bf841d0a4a2e3c58c873d0e76125c2114193902e1a046298bdb0ec601ec429870114c625fc0af852515ce27d4059873f01e5063e2518681000617bc2e8897f11a2107c20e869313720bac54483c5046226bc53741878042030c83a85811f02003473e8c530d9e3b2c0058ef91a02243c5ed8d1f17021d8c80782ef1496251c0c38509031e128c28488c6831f279c6704187a0be2fa431f8bbb06aa0a8c33f89ff045e1fdc6168d4d05b205f47e88089193e3ad4470417d95921b1c51c40c397b6314c5c087630a122be4692868102f205f462980c303cd05f62da807a82f325fc20f8861151226e20b5cbed1592252c33440f59212271a010c50901ea00840b2cac9132225fc0b241418d6a05020b3c827132104962dd8064815b04940564165940627a20b0c1970d96032c4c880b30e1203443698ce081fb2f743648033063d03e613d870e81eb18a40068e7d18a61b3c765800b00422b2462c8f81051e065c2ba8d1f17ba20ec77c8d01016e3e5435a897f0d960c9c4f487d9045e20143f38c2d1a9a32e407a90750946159407e8629032e31640108d1f01ea141c251907518a62f7405b8f951f023be4193800d0d9608bc3f38c2d1a9a32e41478ac912fe27a44028e7d0d9e3b2c0058d010d6a1f6441d9061201e0584629883b17ba2ebc46781b7123a03e446f41619d6a26644708c9f12e6050402c83f481fb)) (q (ReplayFast.packedGroup 6 0x8468f806d097622f45fb8047032e079c25b85090972357c5ed883b1b7a16042cb86d71df241d46128c1f0d9e3b2c7358f81001a39f46fb88ef0baa30b46a680bf11321b4c0618b7719861cd419f86f5150a017c75a83e500961b447e840c3803e00cc0068c53008e065c284828f0042079c25b84b90c76201441d82d10eee17e41858bdb1a3e12ec6de859702da144c77c8e7d1bee17544778c2d1a9a160436b90750d9e3b2c7358f81018604ec25d8197051e2b244a586fb1a6a33f46ba805b0d3628ec57381b881873f4475a804a817f25fc0068e7d18a61b3c765801f1df237dc2ea88ef185a35340238e6b1afa065c01081e700da12dc28484b91abe2f6c41d8d1f097636f436b905f0b2e41d4147841f1bce07a464f80bf1fa22b244a5894d195e330c37a836b00be0efc03040bf9f02002c68082d90b02403c04480d9003a24aa055c94b131e030a036c02118a6007c0f3830b0b02011c28486d720be165c77c907510762f6c68f81970d9e3b2c7358f81001a39f43f0855d131601b428481970042314c00f81e70b2e1574306857b0ade0a3c0598beb0542077c24682b1063a185c3c785e51446217c631406d9bee01b4010801f16022bfc284804718a6079c36b800d1cfa1b3c7658ef920ea347c7358df713f623bc2ea8c2d1a9a3ad42c08f8100963f44564858680db242447785d51b7a30b4537851b0a2235340b682d10afe2554088898d1fa1007e0cb8c53051e00842848d1f183e309441d8baf186201b44bf811f015602fc2ef8adf083e246c270859b171e007a055c509175e01b4629883b0216065c36580aa82171424023829900422ebc036828f032e2eec2f7805320ea1ad47ca8f811df2003473e8e6b073220d46168d4d1972314c3678ecb1d6a238464f89730eca1e440058d010fb216047f287df201e2e8c2ab866f186220ec82f8cd50fe6042c05982a103be1d1440282b102c20c4444c8aab0e361b9c04b8cd10ada06d448f87890b4505863a280b31f023e5473583991d6a238464f89731fca25fc14c8197051e403c20f8655123e1eb41d587a9211a25740c58ac912962534657857719ad042e82f90751f023e5462986cf07323b2c4708c9f12e639f4337897f0d6a20ec5ed900f1bee242446d8ae70d3617740558d9b135e08c46f387f9021629bc28d8fd103161e142bf895d12aa0a2a0a1cc5315ee12f44fd401f861a314c2f78a530a222e140b689030d662b1c00f8804823f314c48488ce8157314c48488db19c101b6284819718622ebc5dd8c53107600845ed828f04021f8403685df11ea165c19f8339072a305c13f8beb05561c242d58d0d0afe1dfa036c509032e30c45d7829918a60a3c1cf84a711ea0c2c2f7833f06720e5460b8d5f0b960aac0a186b3012e287c64c8d73082604141b4835d006e080c03680ab05bd042e4a5894d018725842fc40bf95be25fc62982970fa6303c47c886080d32b244a5884480c70bbc47385b2808f00845c0876300d204f40a780471a3e307c6128bdb00c6042c0108b01175a2ee45dd80bf0d6a3e547c08ef9001a39f468f8047045e259c68087d9106a1e9c0348063193a41d4021905f12da0d5c807886d1616204456486db1fa2030c7668a6d1a9a101c65c8ab912e6327c75a88e08217319c60a87a717b621b4611875316162b1c4a48910818705d40a7813d1212042a05fc06900c600845ed80c317021424436811f10da01a40318c9d0042010c5ed80c31702142425d881105ea02fa08fca0102c20bd44c8811f017a2ec2092c6870d8a224c092411f8b2e065c306806b038635e205fc5970bfa36440bc4063808e008403187a712fe01a4061811f17b6307c68f886d0d36308c4d28165008e008403187a710da308c68f897f15be01a40618c25183e14245d68b01161e20444fd8b0b10ce1b6c41e8c7913ea02fc0598990817f2b1c4bf869b134a2b7c251853b128a099447d88ab0632299c286899113c2241c05f863a82cb108c3a98b0b158e11e4452894880c7030c0108069008e018c0d6416191ca0b7208fc50917762efc10882890be21d4c43687a70d3627ec16e82f510ce1b6c3158b87076e0aac4b1406397b6347c409814f027a2e043b18af90ee6300c14b884d0e06047c5e48a1518462164471867f050d011e061802100d225b45c087630a12003473e8c1f184a2f6c0238165004201a4061811f062614240068e7d00c6008403480c3184a307c409814f027a1d8c2848773109a250c38188a5018e25fc23f89b080c741d40d68f9512fe0c9c6838de702c23f440be819713221b2c031417d8b023f9435a8f811df239f44b38d010fb2228c41a86f1201e24346a68cb908be25cc75a88ac82cb058462b4047993a010c83a8165008e32742fe80790b2e18841f08179176202f40cd828f0b11011e4bf80471fa22b244a586b90fda253431f82cd177208244ff89d9086a2dbc363842d10dd011e77c905f0de23ad402341798b2e043c03588a714e60bac356416597b6309460f8d1f029e04f45c0876317762efc6338c1514021d4c4a48911158e2c2a0b0c0c30a12059208fcbdb183e347c5c08763001a2eec5df8ac30ea6315c433815d0bf22b24386894d0412092c5b78b6905720b7456c88fb0d36270c24140c380d200845ed8d1f0ec6047c0068bdb18a620ec61084a3161e) (ReplayFast.packedGroup 6 0x37dc5d88d7d034224347ca8d4d0d6a2b9c2c387d919722b243ef8fd1009a117c4b98eb5115901a662b8ac91a3e26443848586809b14240ba813d04222b0c5dd8bbf166a1c441558b6f16d2098c15b8a9c8067003c284803318ae2b2468f89910e12161a019cfe5008e065c0078e6b004214247c0800d1cfa01e42c08d1f1df226440598709017a37dc47785d512ce3404026800f0a1200844c880b3017a1c245ed8079032e2be45d88051006601a403c8197041a35ac59e8b5300d6031c4bf8d7a80d71c443ad85f9031e35ea034cb350556013a026d075176206847ca86b512fe27a43ec8ac91bce3f44451804d02760554651804f164219d415589091a9a2cd476682111d6a0e92026c5811fca01e40cb8991017a2ec40d0897f13d22b247e888a30166379c5678ae70bfa41d46fb85d51df2403c0268ce1083e417c2cd84e704621fa453787990f0a18ec5428675015e35340ac892b16861fbc1da8eb5003d01460cb8051041a35ac5a6818f19c1014609585fd0b2e0c2c3f0806b115205a45b1851c809f2b9c6c6404d8196279c670404b861607ba00fc5811fca3e04807871f0f222e8c66a891f0f5a0eac3d4908d12ba2e747f686c51bce0b02007cc53004214240cb801f18ae2fb4007816b13f2012c62b89f902d6065c284804d18a620ec5d7811e809b02ac2bb804d032e142425a860c809b0a5448d404b856a20ec60384bb1602047c0c387e1017d003e010801f18ae252c5648bed008e065c0068e7d18a61b3c765800b1cd60d2c14785091f02403c025896d125e1d8460d8835185a1f340288c53008e012c44b80210ec2007c62b894b15922fb40cb8509009e25fc034806d0aee0c4c62b8197051e142425a8a45009a1e5401482ed05ee0bcc0ab8349068e003c0a88a0a80d314240cb8bed12960a3c69a80691776234a028c1e71a3e307c612883b20ea3be40ae811f1a9a0b145d6866f05b22bec5498a45193e262c44480c301b2314c3b888970ec2252c56484a31636014438186bf0572207206cd05f02821a1c6688eb50dcd030e57d8a45131634d45f484a300a102fe3fc891a8157315c4a58ac917da25fc6c2406d8aee314c3b884ab16361e54381802910420732034c4ab00a315d40e48db2809f080402784b50fc1013e48b88a714bd012e7f28021003e315c4a58ac917da3f3c0238197001a39f462986cf1d96002c14785091f02403c0278021003e315c4a58ac917da011c0cb8c53051e14244bf804b01661fac68f8bbb1a2212d410c821b02ba361420f804d0f2a0b5461f8069195e01b4014404f83ce347c68890751df218cc680822f0fee30b46a682d9017e008441d8d1f18ae2fb40cb828f0a121b5c2cb830b00a2013c2468beb015215dc3f08d43176236f407f40518042165c28486d71a3e065c147900f1bee02ac3f08cc3097212dc4c5863b1d6a0142055cc57159234444a58bed1b0a061c58080aa817f3e54203897f083e156c6c28caf0aee2a945438eb5120223845d18c9f141902a662b8ac91a22252c5f6818716022582036ca0b05da2a946504069895601343ca827f005200c40e4404b92fe315c4a58ac912122b9c34d8653083e25344d784b50f29007e0238197001a39f462986cf1d96002c1478e6b004214247c0900f003e079c68f883b20ea3be4680804b1f2a1ad44bf83990cde1f6441a8c2d1a9a32e40348c070bbe0ad43d38adf023e246c20f84bb07ea166c66e87f920be159422b8143129a15ec4aa80b30542077c1588fd11526101c64f8973157224ac591846b092901a60258f951f02007c77c800d1cfa011c7358399106a30b46a68cb90d6a314c3678ecb001634043ec866f0042079c83a8509201e3f942c087df00d224bc5498c9f12e61d943c88ba30aae26cc5ce8fed15b61efa034c021001a011c1478197003e314c0258069016614247358d1f1cfa3be41cc8835185a353435a8f810d9e3b2c0058d011f2a1f647f28cb90b021f7c629880503be25fc0f390751076044c081810d0f4200fc0368ac90b0e2d6438c8713083e198445786d10bfe1d3c1df83c280db3be462986cf1d963f4475a83a480d3012c35a8f81001a39f462986cf1d96002c00f8ef91a023e543ec8fe5008e39ac1cc8835185a353465c85810fbe19bc01081e720ea14248078de703d2327c4b987650f222e8c2ab89b3173a3fb43df81b519a23ad40c6404d8f2a157c05780288097007c77c800d1cfa347c0258509008e065c0108c5303ce165c15a84bb0aba262c1178835185a35347c086cf1d96307c612883b180e047c57f8b010fc201b475a88e1193e222414780b3100a077c15882a10016340416c8d430af61b5c82f90751cd6403c0818405168a01a444a81bd0cde3f4450e8e8f009a1b9c048ccd1024901b6629883b180e177c0a1890915c6312420289fb0d1e1fec3ee816d112a226c1a08abf05de11a45638b73062d012e02385090042314c00f81e70dae417c2cb8ef920ea20ec5ed81970d9e3b2c735834b051e3e040068e7d0b020c2c0258313125e1d843b8811f183617fc5d68835185a1c446a68b75021e144c25c84b702de18ec0b88173100a0a040a982bf070e025c64c848d020a37dc15e811101523f4457d8151039d012e0108c53061620ec5ed8d1f00da12ec25c84b71b7a012c246881b01223262025cc53003e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc44e87cd0fb2353465c87df001e01ac0368fd1107607940ad8e6b1d6a0e92036c08f18a501ae77c80330d6a3e547c0800d1cfa314c3678ecb00161fdc44e87cd0fb2008401c90750b023f94807806b12fe003c156406b9a9a3f4420388a30f222e8c029cc5920c2141c03240478d2228c454940339df225fc0068e7d0066353444e8eb506f100ce0078c53004200cc62c808f1fa2417c0068f811cfa1b3c765800b1a02011c059803920ea0a3c16c8053193e08bc7658eb511c1014e2c0848d0616403c0449087211214dc29a8ae7195613c40458a4c8067011c05980390042314c0cb828f0d9e3b2c0078f81001a39f414986d712fe186c0358eb506f2227411788e1193e35341568fd10b2e3184251830b088239f462986cf1d96002c68090750b023f9480782d91146222401980531cd62d24337845f0d0e334437380c5040a31dc235885e80d7065c251897f0b2e3184246830b1b5a2b9c1af8cab0192022c00b404d9cfa35f403540479f02003473e8c530d9e3b2c0058df70baa23bc61687cd004200e483a883b0b023f94007900f1df2353416c806d18b2417c0f2804d011e3f4445186b51ace1e445d1815b00ca39ac84380472111023e1568a03131e26143c3406d8b023e040068e7d18a61b3c765800b1bee17544778c2d0f9a3be46a682d91fca003c01c897f055a3f44451802120ea20ec807806d03ca013475a88e1193e00cc0298e6b169219bc22f8de70d0e01ac668406d8b023e040068e7d18a61b3c765800b1bee17544778c2d0f9a3be46a682d9001e00e44bf82ad1fa2141c0109075201e41840448c9f1d6a2382035caf5194614ba029c5811fca228c83a900f12e61ad422f404d9bee23bc73e8889193e056c6f38e6b0cde01260f4892f1525011e6e0853702210086010861f032e0a3c0ef8beb0432086c147810d022629e45a2402180723ad430f8197001e00346fb80471f02003473e8c530d9e3b2c00580391d6a0de444e87cd1bee23bc470840f05b224242f7839f0c3e41d441d81970b023f94007900f0402129c18588f518b2417c01082d113160cfc19c8e6b055a0e546be8fd111461fa40248df71bce14ba024c9090b023f948078ef90f02327c384871f0f222e8c66a87f319a21b147f68b9d12ba178c27d83b30f5242344958a4b08321a3c2c740479df2314c3678e7d06f2227476588ef11c2103c4bf82ad1fa2101c3c885811fca1ad47c0800b0f9a0b647ca8cb90fbe403c5d185571bce41d464f89731a4e3fb45ce8d6d0fe6011c2c0900f1fca3f4435a8f811f2a23bc4708c9f12e6349c7f68b9d12fe379c1cf85d10a0e1b2c20a891f17161eb44eb83b315021ea457a908d19a21dec3d7404798b2417c010895d1cd6178c27d83b30f5242343c98dc11b520f2201cc0530072123401c80b318a6011c0f3883b001e0a3c19085c10e32025c5f38c5909461d3c6d68c768073314c023883b001e00347658f811bee171447780391d6a238201ccef91cfa314c3678ecb001617544778c2d0f9a00e47358d7d00923f440f3906118b216047f2900f1a9a0b6445187e9193e1c7c3c88ba301be2e747f686c519a2379c75a852e808f011c629883b0c3e0a3c0cb80b3100a126c04b8beb0432086c2df8cf100a5011e0068c53180a187c0298177001e20ec0cb820118b22f6c5e885c5033224243be8c310fc222d4347897f172a17740c088070916061454689b88067314c41d81e502b500866298bdb0ec601ec09b815a801f003c284803300da003473e80471cd60d2c035892f1836259c41a802112da00cc00785091f02403c77c89911a0202cc3848df71afa24346a682d9011e01ac0078509132202cc0198ae30e1200845ed8c251a3e1d840cb804d184d023e0478c9d01962372047d075011e14244c880bd01722ec40cb81a0811f3e5435a882711aa32e47e88ecd191a1b0c4b988931572417c75a8487017501b662b8827132101ae019800f0a1201ac0b38c5680d700cc00780471cd614247c0900f001a39f468f8c1f184a3be44c880b30e1237dc47785d51afa259c680806b20ea01b4047800f0a12264405e80b900d62ec40cb81a0811f3e5435a897f104e235434d8c270fb226947e88ecd14da379c563864903d235343288cb9080e25cc69388930ae22e8c2ab89b30b2206d46688eb5031901b60078509008e264405e80b900d62ec483a8f811df2003473e80b31bee23bc4b38d011cd635f42ea803315c61c246128c1f1a3e065c1478021201e084414c8bbb177e01042f88b351d6a0aac15489531a9a0b640368f950d6a25fc41388d50d36309c0278a9d197226947e88ecd1396379c22b8ac707ea35fc6b38571027e255439d864920be2e8c40f82830d7624cc5758c3c80db2b8c5ed87e10c1a063c10a8a35115205340df867b10ca03ac57e406b8066008414b806b0a12065c0108bdb001e2be40198c031ad62cd41558991017202cc46e8ae30e12309460f8bbf18621f8410a8825029a20dc454406b811e03346114069810210bc0564033801e1424034800d1cfa011c735834b006624bc60d8967106a00843b08fe5032e003c2848f81201e01e42c0806b0ec205d40a7813d0a122d8468f8bdb15f22c244c880cb0e1225fc573869b172a161c213849f132e2cb2035d0751a3e30945ed8ef9132234040598709017a) (ReplayFast.packedGroup 6 0x35f42ea8a6d1a9a371c68082d90082417c0258fd1032e2f6c2c0900f00a20bc44c287050dca00cc47f8a8513de2f9c5e78acd15d22fcc4118c8d01122e6c5d8860880670144178800d1f02003c0108079000e188c00481e715f23be46fb88ef1cfa007c7358d7d0baa29b46a68dc71a020b64020905f201e16040258fd11fca228c3f48c9d032e3b345ed897500a61c7c3c88ba306162ec43e284cf07660f1c48f87b5173a3fb4362803316be2d8c40f8c2f02d21bd416a82fd15562e7a036c97f172a36ec5738cf5171629a45a98b41084622cc423863c80d32aa4182881a80672ec42cb8711029a29fc37a803305a9014e76686511bce0122028c00f000e00240258fd115f22f6c02887231b76308a028c02112ea3e040068e7d000e00240f38dc71df234046fb85d511de29b46a682d9001e007c7358d7d15f22f6c02880530eb6211c3888b3d1799014e57c89fb08ca2b645a98bce80a3417c57c8bdb03ce188c2c0900f00a204d43ad88470ef220cc3888b9b011232347488b4315561f543eb8d1b0371014657c8bdb08ca106c5e7884916a6215a025c657140601ba020d05f032e3b345ed8581201e084c1068d6b089a2f1c3918eb50dea3f44470865101122e6c2cb87110eb611941788939176200ce4f28a371a29007e3b18b810a8221b457c8bdb08ca106c5e788491846215c4a08ad48013001c0108ac3193a0a240cb861f15f208445ed807913222cd461887090556013c02840078012003473e80070fee41d4007822f00960034007800712fe08bc01082ad1fa22b9c1478009064e39f43fb85450d6a3e542fe90750b023f947c0900f1df234043ec88a300663b345368d4d1972101c22f879112e62e8c2ab85ad173a3fb400f80b319563ad447089cb193e19bc12882551cd61d2c34088170a4a1c4c5f3401f9f02001c7ca80090d6a41d44bf800f055a3f4480785811fca0c9c0068e7d0fee151477c8d010fb2228c6f3822f006629b46a68cb908be25cc7668df700823e040038f9500121ad483a802112fe003c1568fd1201e16047f28327001a39f43fb85451df234043ec88a31bce08bc0198a6d1a9a32e422f89731d9a007c3398e0d1c161cfc0968255193e3ad447040419cd619bc020404b92fe0ab47e883270a8a1ad47ca85811fca3e048078ef91a021f64451805317461e442038d4d1d6a254a020c0490ca100ce2c08021000e25fc00782ad1fa23f9435a8f951f020c9c0068e7d0fee151477c8d010fb2228c6f3822f051e00242fe9075201e1b3c41d81e502b639ac33780331bee02cc1538cab07023ad4119822512a631146a68a4d1972101c22f879112e62e8c45680651556417c18185230aa900ce73585811fca228c35a8f951f0200cc6a68cb908be25cc64f80411d1e3a443a88eb50ced010675a88ac8067243433a80c5011d007e378897f0d6a3e542c08fe51f02403c1568fd11df2228c6a68cb9080e117c3c8897317463234029883b03ca056a004c0210d362b9c004830f032e08441cf85fd19ce173c2e5861f096a264459a80411abe1c2415582a90612221c16f8413081100260068021051237dc4778eb5001200845618c5912fe0a2457383f3032e08441cf85fd19ce176430f84b5001e242400f830f0eb6357c3888991166a0c24384823b0a2a02340278afc803f00844bf800f032e084430f803300422b0c82f900f0b02001c4bf800f05120ab47e88fe50d6a3e547c08327001a39f43fb85451d6a37dc47789530f9a1f6445187e920ea0dcc62c8ae70e0a249434d8aa31afe1fbc4368e6b0cde2424443804f1bce065c108839f0bfa339c2e785cb0c3e12d477c8b3500823534154822905be04c403480b51686007a004cecd11c22b0c82f900f0b02001c4bf800f055a3f447f286b51f2a3e041938e7d0fee15144a987cd0fb2228c3f48de715ce065c62c8211073e17f467385cf0b96187c83a80330e0a21b437989251cd62ed4337804d00120ebc2038791174633543f98ecd001a0a246fb88ef0d36065c30f84b504223e547c08e7d1df22cd4020865105560aa44b980dd0e560b7c6bf813112660b0c0da403395ce2fe42644007804241d403c800f1f02403c0068e7d0c4206b45728c5920be37dc477806d015639ac6be80071d9a1ad44bf82ad1bce3f440248ef9001a39f447789670baa29b43e68ecd1afa16047f28d4d0ca20b6444480891146117c6e08da90345001e03c862100da06b462c8bdb0b2e0c2c2fe883b03ca001c0908135061e1d6c58088330e222f1c39185f3009602b425b8bb10c760114019854e815b0a3c2cb830b0bfa28bc08780cf0ace08ec29685331886186c3088c6304060f5a003cae5121201e4310806d13f602b40cb828f0b2e0c2c03c86210bfa12ec2f38a2f019e159c619856f0af608ec11e861b19322bbc2408be708ca0f942218695088e2b4418e812f000d02b65e38bcd08ca221434a8ae70e4d02ae01080790c4201b40d68c59061617f4007886d011601dc57f8b10811731643b18bdb0b2e04d4187879b1602211c165875907f62f1c0b684b7176217cc0458512811f24bc3c2408b9312310a036c19704220e7c25a861f0a02172c0258569008218d2035ca3303a900e66518b42806708ec119838080433be462986cf1f0200cc7ca86b5004200e483a85811fca003473e8ecb0016)) (q (ReplayFast.packedGroup 6 0x205c199832f002a0ffa01ccc57131e334c006869b1212206407a82410946001c2b98c710b362e6450986a106660cbc0d58a7300060052013c89511361002001c003102e203c0b683b9010d005641d8c5714062f743b48a6300fe362410f88eb1ac1003e25181970f36238c3508b3519a6166c44589af054e120c4a8899911021dc40c1400998ae001c004800f18a61d8c4c78bdd155e01ea007c00918a6315c0078d09004d003e6298c570012243c4c78ae71406003c38484f8801f314c62b8009131e1d8c5ee807b001a315c004869b18a6263c4878cd3002a280c4848039000e2b9c2518043001a315c0048c53131e243c669800715ce003a021c04318e2279a021c90f19a620ec0cb879f11c61a84408883310ee166c4d784830ee221fc0c1403995ce1a6c4d1804f133a082c4fd401598a6315c004898f0ec62f7403d8c530085003e484869b094615cc0cb8c110d420ccc197859b11160e542f78483061a05b454f84df09b200542084009800e31645578ae7001a1a6c62c8c531212315c4c7883b14062f74003800901661c244a280470a122a443718a5906e6081c5fb887f158a2b2c11b83248013001c0068c5717ba0284007800918b2314c62b80430a120112004c7e50012142402240099df239f46fb85d5113a35340cb8c5918a6242434d84a315ce3e543678ecb0de23f3c80786a113ce25fc44589cd090609bc3b887771bce3ad440f81a90ce6002457a885513f633446b18ce512b200e2023c19709461a844f3897f11162734241826f0ee206a2022c97f0559010e147800d12121a6c41d8c5717ba001c4f189e712fe040c4cc8c710d3e1edc3d940418ec6315c5ee886717c900e68308fe51f9e156c3f48c590a0e3e5462b8d2f07da05047f690750f622e545ec8ba316622d1c2e18c21173a18644bf8188801f187c0cb8c31001d00c60188c9e8067205c2584031915a00e433b402b9fca3f3c27286fe80432e2c34d859b028a1bba007c61f01f5001e0038c5714062b24007897f0e91005e41d8c5717ba2b2400b8999123a234436587b91869005e0218c58800f001c00780170266001c007861f004226443848b2e8043001c6868017a0ea3be40038a0f001e3e04807800d1cfa00841478197165e1c243828991064e08bc2948d090c361844680802b0a0e241c4bf8749055a2b347e886b500623e543ec80171076308c4c187a712b2353483081af15da101c65c89d70cb62ae44b987cf193d005e006800f000e065c77c8021165e1c244c8802b094625fc1478d090c3618444838a0f0e9228840188f811cfa379c2948d010d6a3e543ec869b134a0ab47e88acd158e141c11783270e021c1483a900f0e4241846d680171c1a2e443a088911a060f7200bc0330042001c0078b2f0e12264468487010e0a1c84830800d032e3be401584a30aea25fc147861b0c22241c5078749144200c47c08e7d0a52340435a8f950fb21a6c4d282ad1fa22b3456385070fee08bc5719075201e32ac00b8615008215d42518cab002e185416485d903f211dc5fa8bff029a0704216817f0d81010675a81e103f239ac4a98ecd17ea2ffc3378d4d1046192464686e7080e32e404840339bee00cc60388f703f21e5c44883dc806719cc7668983008e353432880e48063128c597870909ae1bd41b3807d124e2dfc078402b801e001c6848b2f0e021c145078c590e4220446118c8714a22b4a010c007141e003c629883b180e212c2ef802b03f20a4c147897f165e12f40108c49121223c451082ad0e121c14380816d07ea00c4625861b0b2e36b42348a2f16fe0ff4503888c8063314c484869b0bba1612015cc53000e283c0078c5917b612cc57f8b0100432b8c2054009845e39f43398046800f3be4004906118b2001c2c08fe5001e3e04807800d1cfa00ac0108f950d6a25fc5ca832715ce1fdc1568cf5014615147e880d5116208bc6808e6b0fb219bc45187e91d6a254c6a684070f222e8c06f8b9d1fda349c4b98c9f115a238449781ed1d9900860048c59004201e45ef8a7300620c3c37a84d68063003c003803100123164010807917be11941788194806325fc5ca869b15ce33d43a486f30e0a25fc16e8ae7199a256c04d402b8012316456180208013001c57c8bdb004201e4019800901660a9c1c0820d1ad6373c4bf8ae716a629a2004c00f000e00240258fd1001a007c7358f811cfa079c6e38ef91a023b3457c8bdb0c4616047f2900f1bee23bc2ea8d7d14da353416c88a300a20084015800f000e0024018870515ce2f9a018cbdb15f21c8c4238040805717f4019802117be003c00380090096007c2ba8197051e2be403c897500562f7c2ba8197051e2f6c1878847165618ec5e38031008a282c0e48aa505c213a4248402b80820bc449c82d50dda0e3c0a3802b14ee0264325844705fe105417384d906c60c8a028cf95080e1ad44bf8b951b761a6c5738cf50f222e2c1598a691bce2e8c45880490aae19444b98d271fda2d4c5a08b9d08460f34423836d0c7a1dbc24f8997036a2cb466887611d6a0632020cbdb08ca106c6dd8c228067003c0038af917b6008403c803301660a9c1c08213041a35ac2fe872300d20452019c00f000e002457c8bdb006617f4010403380da00347c0800f004201e400386230012079c57c8ef91bee23bc73e801f1cd6) (ReplayFast.packedGroup 6 0xbc0258bdb121e11941c1805d0e29012e04e82e300960b841ac8a1906060384425851480970bc4017881105c2316c391874a80732f6c0018d090a12065c1478001000e2be40f3863918a6331c04a88410bfa084c49c841b0e460bc4017880d08ca0b842a0809c801f004c0018509004e3f440008ef90aa615645738039001a004c0018d090002001c0f38c5300f2003a01cd0750072011c0068e7d1bee23bc0038d090a12065c2be803d051e028462986cf107601cc0f28fe50fca16044518ecb18a637dc684850908de403c35a834d02b6379c07784491cd602740e5866f0092016c64f80c920be038a023c007131601e41ff830f0f3200b41184045800e2b9c1978333131601e40ca83ff0f32029c118404399ea1a6c48788e3070627ec16e8977066d00e60018d09000e0ccc197800918a6079c00085590aa6184430d8007069e0d3401e828f08de0f9c1ff80390ece32ac0778c771926046c033403980ea11a408d80ee801f2e540cb857d007a0a3c4c58333065e0ffc49c830f198e0e04155869b15ce30ac5c5813912ae27ec0d4800f070a072a009c0031a12009c0cb8007007a00042378ef918b2004c573800d0d3631640cb80070afa00f4147800108de2e540208333065e30ac4ab8039127201e41c083ff071e0aac6718190802741d402280071d6a31647e8857d007a0a3c237800d06660cbc0098df7008e38345c888910085011e019807903290116630859b0081010e1f38c7e80732e54629883b1212010a019ce7d0baa23bc4a98d4d0866316428390611f2a403c6298ecb0d9e238464f8ce51ac61c2c6688de715e9004e2be8c5905d2183c237828f007a045c199832f0066004c6558c7e80670ccc237811707fe01f407b8119150a320a004c939198d000e00380030652291a001c00917b6009c7e88197000e15f401e828f00023be4050900f001a39f47ca8033016602e438480bd1bee1a6c57388ef148e25fc5d8832f07fe1a84187859b135e222c137830d008a314c76681d9120e000c01c81691272353482f82ab20ea1c1c75a87e5037233bc0d4814d11c220241ab896d193e33946b18047029a314c1f98c0916ea1c42023c70b19a21b9c6be8e6b09061edc3cf87b9049608e45fc8bb90df1011648481a90ee2120c494880680731a6c4c5832f185624e44ab828500720aac0078644806700245ed8197000e00f4147800108de003426489e3132a0aac523897f0d362b9c0198b450706021403886a115e6166c4d382790cd5002662c80b718b2065c003803d000211bc00689e70d362b9c0208333065e011405980b90e1200240c8819518a62424023404598b2279c003800108de00f4020829305d2065c14784a30d42165462c857d007a00cc0778b7f09e5010e6298c050efa227c12084bf039500d66298c0700b2177c1fa4027804e14240214027800e291c573800d0d36009c5018bdd032e001c147800108de262c199832f006612e4350859b111626bc137804501661c2401a89e9183e30945128ac51452012c41d890910b606a2025cc53000624e41558a7f153a06a40a6825d04b219641338bb912220522022cae7001a1a6c4c58007032e0a3c000846f006612e4350888b135e09bc2cd802717ba15f401e8913132213244f1899501de314c03882ab168a216c39c8af303a612fc394887317f5009e003800118b22abc50180270a12010a013cc59007a11bc4f3804118b2065c01e828f08de262c01984af004e03b456489e8808725fc15640418a1625fc4ef8b8a804f3164174857d00fa0f6462f83fe8003001c62b8001004e14242be803d14d6280c4bf804100e2298456489e88083009c2848007148e065c1478351006500e65ca898b065e109c49c828505560e140d44033865e00f41ff80611abd009e0228c56801302e405e8b268003009c003800118ae2abc3f6800700022abc5808008804f001c0008aaf18b100064bf8c5700021424156400f884e0f8c0d4400198ae000435c80088007065c0018a468013316443680408003001c00480010556128c0cb8ba5000721a459a40018012000462b8ae70d362f740038003061e211c0cb84a3174a2e9c199832f017209f44d3400398ae03f4000c00d0d3600040038ae70946065c3508ba50b36262c0d840018012001c0cb800105ea000c1558b35041a128c5d3400398ae000442486c70e020bd40068197000e15cc0018ae70d3600245018bdd094629142fe86a1174e262c4bc859b135e08340b4825d04ea08fc0d44001832e001c2b9800911c60004522833312720422001cc5717ba20ec4c780030ec6009c03d800d00121a6c41d8c57131e000c4878cd3000e2f745738909001e31c44f340279332315a001cc5710762f744cc800d000e315c62c8bdd00121a6c573883b131e242400780f5000615cc0138033102e284c407898b11061ddc287842304d6107c2704027801a03d462b869b14062f741778ac9083e09b4377401597ee1cd2007c4a30ae6238c608800f00020ccc49c4003801a090425180070ae6242462b898f10762b9c34d800917ba084400780f51032266400a8ced0eae334c638859b1732284c3508333065e06ac16a80030c760b54108883b18ae280c5ee876907d6024c5318083004e087a00ac00d0d36242440c80f5000e15cc01c830f0eee19341b88b991426))) (q (q (ReplayFast.packedGroup 6 0x4c20f89af1f023e5477c89911cfa37dc2ea889d1a9a32e435a80050d9e3b2c0058d010fb216047f287df11de2f6c0048e6b0f0241d40cb828f002e0d142228eb511c2327c4b9876500323f444a5894d1592280c3ca89bd1762000c02f80e88033417c7f28901077637dc62c8d271fda172401189b31b8236a46f383b0802f003400080c10c4a2b9c198846312fe0e6c62c800f0026107c118869b135e3e047ca8ef9132239f46fb85d5113a353465c86b5000a1b3c765800b1a021f642c08fe50fbe00247358d7d11de2f6c82f8781042641d40cb828f0ace330c25d894d0846379c7e885ff1d6a101c2eb8031125625cc069803a802b00fc18e84850736118c2ff89eb192e027c0838c63023a277c5ac8a8b0461004e00086250182264434d8c59000a1e041098197051e20140dc82d10eee2ab44fd8ab50a7d003e34d80010c4a03044c887a702850026000862501821e041098005032e003414788050012315c007875d112e271c3db8746801f002462b8001032e00143128013131626044be8a4514062b242ba800f18b1004e00480010662003400286250182065c1478805002d00260008625018226440028197001a0a3c40280090eba1dc44e3893b0f3e1e6c3dc8014801300040608625066225fc1cd85811df2003400289910f02084c4f18197051e20140098fe500120a841588485195a00642ba829109461ba42c5810d1aa9006619886b51f2a3e0473e86cf1d96002c68087d91d6a0de444e8d4d19721f7c83a8c5920be2e0400c8c5917b6243c5c08763063604ec0aa81b7116e018c6008bf70f8623a44ff847f13722a6433c4019925623447e88407045e008c470851880130004060862512fe00144c887810426065c14788050d362b9c00c89e71712107c4ed800917ae269a00ccc590ec62f6c0af40158d361b6424189e71b163162009c001018218944bf8781042626440028c0715be177c479841f19ba279c270845718b229243408b81111e2a5c4dc400f98ae243c48a88c280131a6c484883b113226744d186d311b61bf46008014800f0d2c60d88351d6a254a002c0010182189462989908007298c2754001800a000400380b9017a065c55b4001800e0014000800308de0a3c01e857d032e02740e58329171a03ba001c005032e001c2be832900020a3c01380030c36184400485e71a12142401e800f18a601e40038005032e0ca44358005000e0004147803d0afa000c2848d09032e009c30d8611065200242f3800f18a611bc00982f10f960d84557801f00ee17f404540138afa142c5828358801f2f6c0038329121e217423282f107ce003a004c03d08de3164004850b003a02041ed812301ed003e5d8873280133164174850b06fa052c0e981fd014a13b41bf4005800614240138fd1000e15f40008ef9000a02cc05c8709017a1a6c004869b017a1c2405c8509000e15f45d8800f0a12342430d8611017202f40598df700321d8c5ed8bb1001a2b9c38480071316154c1ff8cf5061e006c336879f14361f0c3e080130d3620ec48480d1101e21cc32e4013808a314a007ca710b360092004c009000e065c147809d1cd6342428485530ab20ffc0c88c5920be001c75a833515ce1a6c0168047172a0092004cbb114e2166c0124005800e15f401e800914d605340cb828f039602747358013001e01240028ecd15ce003434d8bdb1f2a000c308861b1a1214240138fd1000211bc77c80a1201e39f40778449045e19bc02d86b51d6a25fc0ec82e305c21f644708d4d06b219444ef83930722038406b8d63084e26bc12780211ff241d422d84bb096e2bac321803908ce010a016cde71fca16040068e7d1bee175447784331146403c6298ecb0d9e079c4709075193e1ad4071402595ce231412240199762001c2be803d08de316401280071d6a31641748bb10afa003419783ff032a00640a384f320ea0b942958032804b01042cd8a70803714242a0869b172a04e458840198a821a6c5ca8139162100260038ef9001a39f4009800f009200246fb85d5000a37140bd8d4d11de1d8c7668ae70d362f6c001861b1a1214240138fd1032e000475a88e10032211c4248cd3170221b44ff802d135e318200cc28f000e00f41c18bdb03ca006468e8be11602006a00cc00d17b6001c147803d070619ac3db87bd00322e540fb85ea803341d422480a10fca11bc8078fe50b02228c0128019199e058c5268c9f1ac61e445d1806520be01042cd8086804b001c42081e5051e00f422483e708de03bc0cb8b11001a0c3c5808b250492009417080550746015c073849306ed0026003803d051e0004663800902021e82004c20d041e065c003803d10822c92002cae717b6000c6848509032e001c2be803d051e0004237883b121200240f2802f013a072c535814d01de11241c1805b0e3a0b8443d80051a9d0126006800f00263e540018d090a12009c7e880070afa00f414780011df202848078e7d18a63b2c367883b03ce01cc0f290751fca1604420802f1cd629ac01c8df70baa22746a687e51146010e73e8df71afa23bc6f380490d6a3ad464f804d147900e60cb803d051e11bc5a280ef07ce0e040808071164900be48780430706214c66940098006142466382130bfa001c000846f051e00f408b803917b634240cb857d00e608cc420800905e2) (ReplayFast.packedGroup 5 0x2914374802905d6000c09e80591276025c0054003801e00041988625018226440038009032e15d462b84a30dd200a41758a4512fe2f7414780028017315c5ee8ac914061e8c21e844f088a1734531896b1b0d000e62b8ac914061e8c21e822700061532003c00f0002189406089910f02084c4f18197051e201462c8013027a016449d8097000e37dc081811318ae2f743188a0314c62a0c0ae80f3085610ec3a7400780020cc435a862501821e041098005032e003414788051322004c02c8fe51f023e5477c8e7d001239ac49780071a9a32e43678ecb001634043ec800f1f9e101c1e0834b183631644b6831320ea417c6be8a93193e25cc0158d2707763fb46f380db004631b4212878d024e2de2009c00f18b20046000833118ae252c0cb828f0c4a03044bf86311592280c36480f9083e15dc4de8a45087a000a007c009000218940608781042626440028197001a0a3c402800f06261dc402c88cf127617fc04b839b002615d44f380108027000431280c10f02084c0028197051e20144c8800f00b2233c2ff831308c631645ed8013108600dc3574013801e31644b6905f000218940608781042600140cb800d051e20144c880591fca0cc435a8f951df23e0473e86cf1d96002c68087d90b020024735892f000e353465c87df06260e6c46785ff1276025c40681270696306c83a8df71afa2a4c64f89730eca008c7f687bf036a379c13b40118d362b9c403847518de0c345f7400f8002002431280c10f02084c4c88331000a065c1478805073625fc00785750522128c1a18a450dd20d142ca858b00220a84242831d006a185c3a78cad05aa025c0a388d714ee31ec01f8bdb002a108c5c28b131632368a008c001032e15d425186e901821894231897f0f02084c4c88005051e201434d8ae7135e222c20f85dd061a0c4436982d10bfe1ca40b6851511220b22007c00101821894198846312fe0e6c2c080091cd61ad47ca8ef91f02003473e80050d9e2644765800b1a021f643c0821313c641d40cb828f18b2417c5ed800f090a3ad41bc889d1a9a32e40088c5917b618944bf8c0715be283c03985df08462ad454b841f11e612ec58084e119ba1fe45298457137e26e42758b170cfa0e5c4ff40119fca32b43ef801106623e047ca8e7d1d6a0de444e8d4d19721ad43678ecb001634043ec85811fca1f7c5ed9075045e238464f89730eca004c7e88a0312961b24564810d08e5004e35a8d271fca04ec7f6802319562ca2008c41f168624ac0088c9f12e61d940118fed1a4e3f44501894b159226f4001810d08e5003e006869b00020304312833108c625fc5738c59001e)) (q (ReplayFast.packedGroup 3 0x30141ea4007800a07b4001c001000a065c006862501820a3c40289910f02084c00184b507a214e410d82190abe159c2738a4518b216542c5857b000e0c4c0588771119e08743b085ff012e2f6c42d8a6300120304231812900d5002662b894b0c7e097c34d8806800f000c00380010c4a03043c0853900223162003c197000218941e884b50ace157c06087810a722644002828f08c60e9c22c8aef0c4a25fc62c8197096a139c10988050b7e2f6c414891906ea107c2ee89dd061a271402786d305a22ecc3948777153e22444fd8cfd08c1000e0008625018226443c08213032e0a3c4028009001e315c00385750946) (ReplayFast.packedGroup 2 0x18a23154626800100060cec3128725000600043668c57000e189419d8c59000a065c3b084bb148a2bea003c00300020cec3128725000600043668c5706761894501859718b2065c66183310151001600180010c4a0cec2cb85668007001400181970002189400388970efa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000040080009000000000000880008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000040080009000000000000880008000000010200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000040080009000000000000880008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 103, 107, 156, 159, 175, 186, 205, 207, 219, 234, 243] 0x804000800a000040080009000000000000880008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

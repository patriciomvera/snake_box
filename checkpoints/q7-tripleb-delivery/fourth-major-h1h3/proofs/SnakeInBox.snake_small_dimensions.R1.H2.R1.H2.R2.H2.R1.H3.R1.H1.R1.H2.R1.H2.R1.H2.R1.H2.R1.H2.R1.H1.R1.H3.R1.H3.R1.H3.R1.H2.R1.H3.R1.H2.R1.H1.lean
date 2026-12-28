import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10f1dd)) (.fork (leaf 0x13623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x109151) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc59897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f636c5d89b)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1111c5)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45588d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xea19431845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba15426845)) (.fork (leaf 0x1722d459835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b9)) (.fork (leaf 0x1021842e859) (leaf 0x11b806))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c4f897)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b234464889)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2944a835) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x11218f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be36c678cb)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd618c2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xee1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x115197) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232462889)) (.fork (leaf 0x105169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19631461883)) (.fork (leaf 0xee19c31847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3a472865)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d439865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x10f1ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14227c4e89b)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x106151) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16629451883) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1161b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141dd)) (.fork (leaf 0x15623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x10815f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d2394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104147) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x4f01e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xba1540e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x112a23)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842c851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7506a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33847) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43b859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xce19431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1021842f851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c428831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b435865) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2dc4f897)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c718a7)) (.fork (leaf 0x115195) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101d1)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232462889)) (.fork (leaf 0x10a169) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x106a0b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x11018f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5702e)) (.fork (leaf 0x1111a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de344678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x20220430841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1da1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1101a1) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1111e3)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3892226c3451c45112e1a28e2088670d1470f4431868a3872187c30f1a71109e1878d36884b0c3c69a4423861e34ca20ec30f1a610c961928d2a88370c946944419864a349a20bc3251a4910561928d2286530ca468644138652342a208c3291a1110261948d0687f30ca468243c9801633f21e0c33919490efe19c8ca2877b0ce465043bb8672327a1d4c32719050cbe1978c72872f0cbc63843318662319219ec33118c50c7e62a833d063e311a1c9c33d18850e36593865087172c8c3194389964e17ca1bdcb230bbd0dde59185dc865b2c94196431d96420c720aecb2102b9027e592809e80b32c9402c431b8636222c59b43758c5a1ef21b7cb3915ba229452543658dc61b945a4435d83721d821adcb37110a297450e434785f6189430c43459c32000470d434383c22cba1a0c08500f50cee596876b0ed223ac1be85d900822ca202fc37f00be0e1a19acb2d0ed22f2c3b3432b98f631f4049c62f01262cd2194cd0105fa340a192cd1f1a4205be597816f16610c566878b851a210c4e69d8d3d033f067c597430f9a5a0c0469740cb8d02032c599414199da33ac65f8b7f198103e666a80f919ad002e0058ce719aa335c185800b066e0ce46738141192a329465b800b06720c9c673814119d233346678cbf198232cc651834119250c2e6548b7d1955050666b8cd519162dcc646400b8686050419c8ca7066e326419a8c89065e31e4189830f062a0c94194830b00163f447e78c088017002c60b430b86163092194c329185d0c961928c3c862b0c54626430f861e3172189c32b18d5050619c8337064e0cbc1988cbb197a32a46558ca5192a325c6458c8d190a31cc632833b063e0c4c6228c47188230d40a08c32867731546278c5101fa0cea1a1c339066e0c9c6688cd3197e330419f8cb7194a325c1a0cc8318f62db463e433f998232fc6548b7919550cf619e8c3105f230ca19ec31318690cee35c8b2a8673326c17f8c9c866f0c9c19a8c86864f0cdc19c8327063e0c4c62b8c5918a231146238c41186a04fc61943398662319a19bc32f18e90cd619a8331065631a219ac32f18ed0cc662f800318c10cbe63682fb18dd0cae187832718b50c3e18a830f18950c56192831518750c96194832518590ca6194832b1f9e3f34603432b80163052194c30b18450c9e187831f18910c3e18a830f18710c56192831518550c9619283271f9a3f2c60243278016304a192c30b18410c7e1878313186d0c3e18a830f18510c5618a831f1f963f24601431f8016304218ac30b183d0c4e1878c2706260c547e38fc517fd0c560058c0c86270c2c60d430f861e0c4c7e48fc718010c4e0058c0e861f3074185cb251831002e5908c0a801300245e4800a861300245e3800a860f00245e2800a860b00245e1800a860700245db800a800f00245d3800a800b00145ac8006860300145ab800685ff00145aa8006800700145a98006800300045a8800285fb00045a7800285f700045a6800285f300045a5800285ef2c9c5918b4485e72c945908b4285e32c8c5938b4085df2c845928b3e85db002c58d800885d7002c58c800885d3002c58a800885bb2c4c00542d39622002a167cb0f00150b36585800a857f2c2400542b5960e002a157caed00150a66551800a852f2a74005428d9536002a13fca99001509a654b800a84cb279c005426393c2002a12fc9df0015094e45e800684a322ec00342479172001a122c8b7000d090645a8006847322cc00342379162001a11ac8af000d08ce4558006846321c4005421d90de002a0fcc8670015077e3a0800683bb1cfc00341db8e7a001a0ecc73b000d075e39c8006839b1cdc00341c78e6a001a0e2c733000d070e398800683771c1c00141b78e0a000a0dac7010005063e3348006831b199c00341838cca001a0c0c663000d05fe330800682fb197c003417b8cba001a0bcc65b000d05de32c800682eb195c00341738c1a001a0b8c60b000d05ae304800682cf181c00341658c0a001a0b0c603000d055e300800682ab17fc00341518bfa001a0a7c5fb000d05262e28002828f170c00141458b7e000a0a1c5bd000505062dd8002827f16e4001413d800e16dc002413b800e16d40024139800e16cc0024135800e16c40024133800e16bc002412f800e16b40024113800616ac0004111800616a4000410f8006169c000410d8006169400041098006168c00041078006168400041058b2a0022081c57d001103fe289800881f7142c00440f188360022075c4190011038e1a1800481bf0cfc00240db867a001206cc3350009035e183800081ab0c1400040d385fa000205ac2fb000102ce1758008816305f400240af82f20012056c175000902ae0b980048153051c00040a782860002052c0b500090206058800480f302bc0024077815a001203ac0ab000901ce054800480e3029c002406f814a0012036c079000101ae03b800080d301d4000406780e60002032c06d0001018e034800480c30194002405f80c60012016c061000900ae02f8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd5c1774615965220fc316847a8c271dec2344611965e06640b483428c1b2cbc0b181ed03d5182e21682ee8bff17fc62943bd877a337a25ec4bd1f35182625e8f988c0f0ef46704313862631fa2f9c5f3191d181601e80630701180e74483a71d15180676c897d1db517c61bf80db0701171e00282f289f737fc16c8dfc879337446da8dac87533a244908e8a81cf2ca40748b7501cd0cfe54684fb16710ce61c38b5d07050cde18b83e280af015c2f88b2a86572cec21c41e983d22cba194c97912ea2d22193cb3104ea09ba173cb3303220adc15642d985b20c9c1738b2e864f217459542d996660b64598432596660af4153422d845e08b4177431583220a9a187c0f50aa9056e1fb897d1669056659b842881f30be42e340f582b2056c59640d181520354177400b862a18041878325065e347419483a90656002c1938337067233f46758cff19520cfc07a8cab195233b46758c7b18fa034434c8b2881eb320c64b80f9195632a46768ceb1916323407a86b3165503e66528c93194632e466680f919c50cae1958cb30792050466443a9879205041d48ccd19ca002c67f4601832a351a18acd5b1ab218046a483151a9518061978d190836109c209c1951a890cbe2098601077a339419783a9199d180667d83bd19be335466b8cf919da2e0467543bd865e332c664833f06630c7c657432f863e0cac65a431f877a1804301832f066217fc18f460386263202300c5f3192117fe2ff8b2b189e17c462845ff989e015c62845fd9c16001c70645fb9c8a001472345f99ca6233c72a455b9e16274478444ef89de156c59b8f6b150e3db2277cb2d1ed613bc7b6455b9ed6137c7b644bd897a3e5c2ad8f94897b2cdc25e8f970aae3e5225ec4bd16790f067d983091f690efe7dd80091f790ea61958cb9078217cc19b8c9486570efc195831307510cae2f98c92862731ec1958b29012231f20cacd3b032a34ec1898b330e9234f20cacb2d1a7a065459d45f59c6e229c71c426784ce2cc2025cb2f03e2012c24345f39916027464645e599d633b437b86f105ed07967418e971d323a247458e7d176639d20f0c5cd0d4d02ae59781e1015607922f0c2f70bbf0bfc17945dd937226dc5a445c5924617122e4c6270f79171649482f68b872cdc12882391435170633785cd0b8d16fe0b7809d04cd16f6336866f05e116ee59b8a1d17e2287a2dccb2b02f6063436345b787720ebc17945b5807a0ee41c0427184e22cc22abc5570b67156c59b453f8a7e2cf22d8cb2d0322138c0df45af8eca2cb20cfc19f0e922cca2adcac10ab62cf22d6cb2b0d9216542d5c6d505ed083e107821105dd16a626c84e1168d169e45289708b4b1ab459445a396de096a12ec27702a609722d0c21100f5015e02b8b2e8b3f030406182ee8b3b110c22082ee8b332cd44ac8bf112b5165659586c902ee1b122c4c4510701160e4aa8b348b03286459b425392e2094c4b3457f84ee09ba2bec26704da02b42bdc27905e515e604780e88aef1bcc37a8b488acf297c52d8a5914ba0bdc37686ef1691158e7a78a611ea115765f089a08aab095c5b4825a89bf137c59d42879b820a1c6e145539d5e24fc758454d8c461a9a2a5c7790eea2d222a3c7770efa2d222a2c8c705e112f67ca8f97097a2b1459a4543931a261c17b45418ac20f8a281cb2f0912140c29ecb8903cd14ee6bb8d8c8a73370413e8dc28a6f25c45ec896a8a5f2cec21a452d92ba2cd2293cb3b08690a9e1538b328a3f1b5c3b788728a37293c5fa8a528a331c54386451796762eec26643059efe0c147c044f1936613c2129c17b04a5145659982d5093d144e46189a08a233d3c7a88a6b14da0bda08acb2b05be0452287c11516551276420849c8a1b273c245450b97de2ad204ec09d0c9a2caa282ceab1d8113d678a83031e2d13ae7d084ea89e319cc46189a0896712cc7d544eb89663ea2264c4c9166913a652d8a591691139e33986a889bb2b6c5688b4889af294459c42a996660aa45ce82a489ab2ca442086710d51134e596876503ae1d8a258c4b1165912de56e84b689a319b430c44cf8e360bda265c559042614fa264c3e7175a0fa2263cb2f0a02121a261cf4f09323d4225ecf950ac63e5a25bc8a512cd12d64c48b4889673e941838fa6894b129459544b1838607143b044ab97de20d2252c6c517ba1b1a251c6790d4d12864e5896e893f2ccc11382a483d707ac597449d9666213c10d82a68937246c48e8b48865b0cb44548b3884a7094c17b42819b820a046e1449396522104249449785522cca235c46b16690a961528b3282b7056c3908b36813b02745984495885210bc1b78b3c89272ca44d9867f0d4d0d2e1a7834b05dd1246597816d09f20d0a231c35308c5123e4b3823512d91236598816304e1122e4b78bf712d91226546848783ca2cba242c90f17ea244a241cab5167911fe4fc89fb05e111f656e8b3c88f71aac5944471938a27345a4446f8ae22cc2236cafb08d911a64bb846888db26ac4d18b4888d711544ac846992f60bda233c6af1651118e1a882ee88bb026c1334445886a2ce42148445166e2b3c22e44618232046c179445f97461ef222ec88714ba286a22dcb3104e22e341364459885e27dc59b4455966a2554120895888a70f141e182ee88a30e7c1d282f2889f3f0c7e94345868a) (ReplayFast.packedGroup 6 0x1b1e6cd8db6882b10546c6405180a235a232acd4f1ad118de0288d628bfb353c6b145fb8bf61b9476f45fb8bea1b8c76545f58bea1b7c75b45f588621b747524431882e17f47484417872e17ec73d43978bea0e5c20b84311c5d17d62fa8e66872f17fc1cb86cf1be917fe2fb86cd1bbd17de2f086cb1b91178620e86c91b65107620e86c71b39107620a85ff1b1d10561a0841d1af10d0602884151ac9065617d801308a60d02028c3f9032a3542017c00f001a0be4028834b005d147e42580070a3d01ee17d80c1010a089403d43b98772249c49883af0bc1134631082fb0f2a191c26845e793b619522c9c9db0c6d164654a85e68a132c1440c44ef960a1cb225ecb050dfd113e58285f688372c1449b43238a120c8a105c50904150cce2c9833280bb164c02e415f8b22057a18fc31f08350cf618f8cdb067a13bc67943f9863e0fe42278cdc860b0c1425e46ed8dda12f237ac3050de91d0637686f48e7f3d347ae473d9e963d7239dcf4d1eb51ce67a58f5a8e6f3cac79e47359e563cea399cef908991cc676b8eea8e5f3b54775472b9dae3ba2394ced51dd11c9e7558ec28e4b3ab476047219d0a3a6a386ce871d351c2e7438e9c8e13109473843459bd20d12383cdeb06891c166de8dd28e0736fc6ea47019b2a369a005c00b1b09109e0058d828837336c1fc431f88360c7c658441b995a331a1dfcfad077d104e7d68fb086170c2c6b64393861635aa005c30b001635ba197c3931aa50c2e3808413084e106c185832f1a351c061c98d568df70e4c6aa43bf9f5e0efa259cfa3096512f67c984bc8deb3e4425e46099f1e1822379cf8d0c110c167b483048ddb3d9c18245f39eca17ca2eccf630be5156e7b085d8889b3c1c226444b9e0a112a27acf0309ea156c78744f589ea3c6a372cec70dc73acc36fcea10dbb3a342fece770bf717d473144259c6a1092211ce330845106671884188bf338b420b45f5886217e42fd8e2b0bea38ea2fdc5fb1c9117e62fc8e56868b37ec1a244099bf210221ddcdf7077513ee6f9839688631b3c21885fd1be213ec70045fd8bfa383a367cddb0d9b3714365cdaf0d933664363cd8b0bff35d420ecd61082b06546a643f999e20cf20cac4ef032a107420a8d1319de0fe20cac1951a7d13be66c844f995a330a189cc4106250f0661f8312877f113c1df83c11f710efe1df8fc0889f113c27783c11f6d13be1df8fbe860b0c147be84ef1ee50c161828f868be717cc7bd84ef1ee117ce1828f848bb317647bc84ef1edd17661828f82889b11342ad8f12889b13d478f444b8896156c788444b89ea3c72219c4330ab63c32219c4f51e31109621284330bea390a219c5fb1ca110962fc8e5e8847108c21285f51c8110962fd8e4e884717e472e44198832108c2fa8e3e884717ec72644198bf2396a20bc417083217d471e44198bf6392a20bc5f91cb10d161a2841709f6382220bc5fd1c2d1026226840909f6381a204c5fd1c290eee22583bb09f638121ddc5fd1c250e5e219839709f6380a1cbc5fd1c210e4e1c984250616345c20c4393832a350a19ec33d0846105c2048d14867b06546a04313877617cc1898397067a0e4c2ff443b8bb20104594442f88762ce421789f1166d1b167ba833f1eed187e77f8efd0c3e3bf42038efe8c3f26bc59a45718ade15c42d38b388afb15f459845a185f6026c2d046198002232c450887a8b830bec30f86188b470bec05c809b00f5097613b81530b4609722bfc2f90b81146617e85188aef2cc40b1857e8acf296452d85770acd153659486770a991b0e17d84d0892b108424a46bd85b2218a354c43516790d1e349878f068d0aae59486a917aa119a0e0cb33054e2e54155409f80d2027404f41bf965a06fc5c181c0895712ac59940b785fe02da35cc00710e51ace3b58b2c87c70f8c59a46af800221ea356ca1b166d1aae5268b388d4f295459c469f949e2ce2183c30715e51a6600288be8d2f292c59c459794a62ce2184c3090b2d03b60768b288d031a9c59446798d522ca2337c95b166919b64ab8b34871b02741c6466b82de2c9c3954669813a027a333c9591669183e001860e86070c0c4f443e187c22cd21f2c3e516690f9e1f38b3487d70fac59a441f8606107a1f4c3e91669199618087428cc70bec03d40e981d22ca2077c0ef1651198617c802e83cf079c5974349800a0d2222bc457166d078e0f18b2e8cbf06fc596465d83822cb2266c4cd1675196e17e870c84d709ac598426d84da2cc217ac00705e909be1378b308cb3287459b4657943e2cda329c767165919463b08b2c8c9f1da4596464d8ec62cb2325ca21166d192655a8b3c8c8b285c59b410b82162caa321c2ab16650ab61568b328c7f1b2c595463b85f61862319c6cf165518c63628b2a8c0f1b34595459b8d8e2caa208c83516650cc63648b2a801300242cd430b88220c2c67a8cf719da33ac0a08607061633d40a08ceb19da33dc36d8b2b19ae336c66283311952032c6554607965204845958cd519b6331419883bd99521a44655430b8c0e0ef466b8cd506160ef466a86330c0e18c41988cc7195a0eec2f98313072e0cf42ff8393187e2d7c6204633877a33543038b29198233143188330861732fc662830b066118c665480bf195518be16b82b08c2f3b642a18eda837b06f4596435586aa))) (q (q (ReplayFast.packedGroup 6 0x398436e42078d0e1f7a102cd711ae6081410382f28b571b4c2d54937862e136c1bf40af837a02bc32f411f86220e1a08ec11d023e2d1a49acb2d09b62cdc38f8a870c9924b6543834d099924a6594867508f5238659e84430b3a114c3b6489982820fe44488cd48f331a243a385ef0f3121b61be8baf07091fde2ac83e28cdb0c0417b452d966a14b433643c18fee0f0443647f7966e0f047a4873f11c21fda197c6c51abe2cbc5968d4b10be0cbc6b38d7a8e670f043fb46ed87821bb230fc61f0e6510ce44c861f0865156e1e0855a89eb187c27a46fb8d8a1bea27dc80709f50e5e362880706260e5c73f4419900e10622fbc6c5062617dc6f14423900e108a384c8070e110e4e362839292431b14197405186261b14028430b8d8a0c2a2fac313100e1b142fa8ec8882f1b144038313082d1b7e18986c5100e1b7a365c6c506261b2a2f0c6c506261782218c3130d8a201c2188ea28c6f0c4c36286368bff1b1418985fe923b0c4c36285f71bb91056362831308290d06362831306810fe6362831307f105063628313028110763628313083a36da380c00b0e011d061e08740860b0f0418246f587821bd22f9c3c10be517661e085d88e6f226439b473591321cd2225c61f0895113630f8efb0899246644c8f268cef2264794419b8cee19ec1784197832e066c177490f967205b413741a5834a069c17748138a72373a407c813101e0bda077cb3905ee1e0c44d84d681db03bc5ad80ec90e32af4438490581be0bca481cb2d0d662f8c2d741e383c62e5c0f548fb9d120ee4745487b935a21ea01dc3a500760e120e0cb330572070247ccced0db633aa476c78313d6146a475c9eb0f06195a472cb33033a0b5415648e19eae3d642b18f411e89235644382f6917f2cb42e688bd909a193245dcf4f11263d4245cc3130d8a357c20a48b789c6064445acbbd099922ce3a489a091630e841d18b468bd317a42e580f88af32ca401f84050af122be59782d5115b05b40f448ab9ae2217c3bb8b2c91532ce428d88a509d22a2c34b489791822314178442794c212a459c400b8d8a109c4548d5d114e225c00548a98726002a453c85f1a91226659d842f1e451b1668780f51a210f063628b3a86272264189843b0781226659683c100860c4a44bc32f0615012602480310cc1224e53c8a7705ed2246676812119d51a2e343868b05e1223e120823312e100ce0198660911b18fc0a886308fcb2ca436a85d30fca222e5e9867891071b5c36c8b488fcb1f94594431b966a0c6c43dc62d0b0514b65ea852c90f32cac17b85ed0b59011e01880470cc121de599819d05b60aa226fc4df166d21d64248466880f101c4de8b3490d300dc33045b990d216e2439c2db165521c64f5864890df025c40f480396660b54401480192ce20044b8817b05ed21b67a4873f0fee21ae7ab8f5909863cfc7a2486982fa05d42cd433d9ae208046b9431f9abe17f20a0c31f02820cf2045c08b0ed1219e7348e7c90c735c43b98d7290c33d3c53c8f5090bf35c40fa8d7290bb2cb438c87730c9d21667998f44844b104c1df417f831e05fc33342238a5a06042c14219844608941774217842e08641774857813202da42aceb11d71214656e85751671210e4b8817b12cd1c3e387865a8b7316e4333483799da33ac098813705e520d67688ee4903f01f433148199dca3bd2403ce27063238a2402cb3305b6200e0ce82a4900322644b882471229127e16b849e8fff226448a41658c9a059432747fd9e6e1fee7a38f568ff3056c17947f78e82176425986f3082613ac1df47f58e3e19423f9c2d716551fc66cf8db48fdf1dec32847ed87ee25ba3f5c62b12bd1fa6310863a83b316040ec864a8c872ccc1528b910c851f9e3198bd906611f962e986d50b491f8e59586d30c8218fa3f0cb3511122b3c2c147df8c8e18ea3eecb291376175c2d9cb290c5a213434045658aca16ca3edc17102ce19e23ecc92f12562d223ebcb290da6189c23d47d5966e138c596871f150e195a3e9c33f09990c6618d831916691f464d389b509d11f3e19f850112151f3644186188f972cdc32b878302c205ac32847c989c600fc1bf426b84d62e2413647c783da0ee23e2c33f09991f0e55e8b3d0aae084c29f47c19652159c3c185d105551efe59b8b4909d229f432c47b390fa224c35747a190a6216c274479f8b2a0cc40b887828a37146c59c479d85aa0ac23cdc7470e8a0bc23ccc5cf01f11e5e3a285188f232ca431486d308f51e2e3468b29135a18a4369884108f51e2638e82f6848b195c12285808f0f27b44f782f08f0b21fc357477f833a0624596883d033e1042030c9ed0efd00b6016806101dd1e0e52e8a5f05ed024e0498b288f032cb40f8803d037d14f6597853d090d1dfe44086188c1710ac305457996520b0c2bc42e185a20b845a3476d967a1564110853e8ed72cd42ac808707c5132e2658b3c845308ac11482ee887f2ca4161808301d110f621f843d05dd1da60f681f105e51d9e16a82bd030a0ac23b2cb2d058605340de4763806a068433047618d0a18ea3a4c9af080e2cd23a1cf311e8510ce7928f0108651cb676e8eee8dff3ad476746e59d6a3b22371ce8f1d451b7e1cb8e788dbb399473c45f99cca39fa27dc4fb0bf11b3e6e38ddc8d9b371c6f146cb883a36c2364cd9b1b61) (ReplayFast.packedGroup 6 0x2fdc2cb4ab98f061c6c2dd431596660adc599821b0629049608c812513ed2ad674485b71d152abe1dd8dcb1bc12ab6744866d1d152aa64d68aa880f30f8c03c83ea955318b44af43bb94a60eea27dca5309f5102652984088e0f294c383434594a60d1220bca53082d1b7e52986de8863294c218473f8e3a16aa1e0cf3f167210947a383c10e7e3ccc3998f2f0ac63d5a553cb3305aa0a92045c3eb07ce0c440454aa58a92153c52443098a9e0c22551cb330b162a4a550c06700d6099a54fc2b70f392a764018b3089e3274c2784a9b967a2b0c32447fd8a02145a392ce691d0607943858ea90e4a3af43948ed114023b9439c8a1f0ffa1cca54ccafd16792a5e253842705e510be2178b3a8d5711bc2b786aa952b139426d85ba95272ccc4728b7710051dee6b8877b1ae52a4674489311d152a3e29c8dca8c8b139426d864483bb05940ee864e951b25ec0ba896e8aa31544184469796721a5c5fd86aa950b26a4461855c89333d3c7a88a6d093129fe4d48a6e93271d244d487c8819f264c59a405d80ba033a53cc00505ed29d6194830294e7191c3184a71858e0b641564993932611aa42bc08910ad14b659a89770a5929be4e5851294d309ec13a8b4694cb05bc13745c18c7a1702530c7930f2a0bc24e2c40b13891fce3f9864294ab2cbc16a819d092128ee5948a3b17961e42529cdef058e37b2185c30b1abe359a24ccf4f09323d42528cb370e3e2224527c645149b2fec2c04a4b94be2cd43c1862908d51b8637086e705ed1a264ab81948d0b1a1434482f0949307cc0f78b4693fb188c31d408185e615ec046807580ea02044fe80b6948f2cd44d78666893f127c599479d841a1e72522c6011dc10a9e59982b90b3e0a9a51ecb2d0ba228f225ac9810969290604782548a5b221c2964a3f88d20bdc44e8970947b05544814a3b965218a436985a491ab2cdc55e878311d6258438d88d4947317342334a37966a0fa45b783ea946b2ccc1538b7b055928ce56483068e071c0c6dc8dac8f8f2cdc55f858082fb19e40be86808f430ae439bc21b05610abe2c082af0cb1197638f8b2d01ea1c743e3865c8e6b2cac3d0879e8cef2cdc2748b4915921ab230fc61f0ced113622686768833113439a43bb877610621c9c3931afd0c2e1858d808cef19dc39b44258cee3ce2211c423100e1094739484f884639ba348c4231cd9112e77b844a8ceb02fc33a8b2a8aeb15d459842cb817e1a4459542c7858e2cb4165884f16511a3e05f868f165528360998a0c91db23b459c48eb91d62cda49ac625040d243e271893490a32cc456e8851121d22de45b8b3a946319c442986d706611f364f687cc8fab136c3ea47618f1e18943b0476386a61d8a0cac00d032900ce02780328cdb249c2db89310cd91266257849893c3278459941e383c62cba389c78d0e261d1432d4a2f8f1e18e430e87608aaf16342ab8aab0a7d0e2e048838a863b0c6418e48ab915635ca32ac6fb0ca928ae2c78b3a944310dc21c82ee90e32cf42ce4683967a2b74438449795ba120a062c9a10aba125c34180c51651287e77a844a941b283459b4a1d8c8e122a50dc0530cc113b6276830894330aec1598b46942f175c21d837e941b1e0c38e86ac94171c5c32d4a079672297444e869e8d87188c3614a03856e0962065c0c701920bba05fc0bf01962ca2500c61f0e69061e7308e68806702ec0c3803293ff158c59c43b793e20edc5a349f593ea180459a49fd80de01c412c49199dc213d648c8ef109e909ae0108019166215ec04c826a93f735c42a38d72840735c41018d7293f309ac598408180f2029412c407580ea020412c49f7965211ec5e585a48c2735c46b988630c2507760ee82f690af008400f80190af6215a4faced907fa3b6a4f9c021003e33b46758837024a2ca447c8b2a90333b4440c844a876f3a241db8e8a93e33a2c1d98e8891933a245d98e8a8e5b1cb42194545919215124dbcb2f033a26da3ffc9cb0ffd16362c68b0116651bc659589d30c61048609086f11651226644c86831956050466b8cd511f202f465f83f891332ca466080bf19562262076c0ed1651038e07182f293d336d46e548bd965a175c45e49e79652330444c47fd8cee1ff243dc9d316550a1e43d8b3485030a1c1408b4690af118442b457b84ee15ea4cbc8b1132d279659b8abf11d5276e0d3800d06a600d44ed49e3806a0dfa4f0c2ad16ee0a924efc7830b2d2776064866093b70bbc2cf866093a3173407c480f9b82203c6e149cd87062ea41c043378e9226b419b8b3492af02e405d82ee893312642568b3905e629ac4ab49c588022d1a302c5f10c0a0bca4decee51eae3bd47a3844b137319dc79b49b78a020d0a4cbc4d90b520474200840d083d26565d483e6932718a417b44a7894e298459c49918d2a1a4c178498f9396259a4b6cb3507d62dac1f2495b92b62cda4b0cb37157a27ac4ad4093907e18b434040918122024a4accb2d09c625624aec00305e5256e3568be30c95256601f81bc8b130d342c4414b829609dc2aa495780060bda4aac0df01c60ce24a7c8a30d5d079e59781e716c607a20a6c14d058609524a5c4050f91250618c888107c524f646387848b4f272c2d3493b85be0d0a249cb290bae124a3efc3e707d6021c18682ee817f02fc3488b2a8d0f39d47498e950752)) (q (ReplayFast.packedGroup 6 0x101e39286988707101c1c14be79b961b325f1cdad151d257e23487830c52257a5d2cba50af52f767628ecc8d3311a43c1869905ed2f6e2dd8bd981ea0952501c4690b3214b404886290aca280c5ebc2f70bef00142bd43bb8bee0eea049c09316512f563c186a6972b3b945ca4bd3865225ca12ec25d0ab202025e7c14705e11b0e59982b704360ab2319c6470d8516b659585ab0c6616b25e6c7291da22f2e5008ee51793287c3fdcf3f16722cdc79685630ff519be4bd866e978f14ec3634bc59d9a3b9418949af935e10142cc4b7182722dc2554cacf15511b3e36585390d9d2f0e5308a9a977711441c24699913a221c34c432f865e2c9259fce95167d2e9e76c83c0824f33b40938cea933733b46758ba7106d16e62dc899b0b2908161028bb282570b6c158412999d604a40954bb993fa0bc25d9cbb309f5177e7a78f510a2212bc25685de9137001437042379672226c11b86a6976f2ce452e889b0d4d1e263c485ba81df04f409a813b01dd0a1673a8e7c850737046e1880f050a0a0c2e34bb5884a3d1a1c4c05707112ece30486ce97633a247458a910e49298e531888282c305843404849965218b436b884916352e8e6a58b2d165e357c42f8ba2864b2ccc2cf83248d0f2cfc464868684a32cc429c8dca846f094411b4baf9bca102254bcf4f152e3d42071c06301c52eb66bd8b24823f0e7c08f4bab9d262cfa5d3c3010dc10e561b28782871f0e3c1ca8338973b2cfc6da8e931b962e725d2c3ab14d12e8e2fe853a9743087c11082ee973f1a441dd83c086930e7c1a44b9d9cfa2e666f083bb1cd12e5e75783c096f32de47a84313943e3b841894b95943e1fea5c2ce970e52176c5008ebd0e723b445c24b8384ae2e0c12c4b9382de07aa5c8c53b1b410c4e27a8312971f2dfc1e046098a761b22275c60909d51b8e36e8aad0dc52e367358e7c97171b2421d4b899d262cfc75c4b878f06135a5c2c9bd0e652e0600285e496ff37841dd4b7d997e2ca45958cd511f21b2a095c12b168d2d861c38b61070917fe2ff84fa8ff71ce44dc87fb0e652de625684af05e5224e7a788931ea11ffe49387fe96ef013c05d87628d0b1a1417885ef01f1154622785e285930b24205855096eb0bc43b0c6470ec12dce36e86e296e304bc23486410a190a566e082951b852d3e7628601169d2dbe04c82f296db174436a82aa96d70b545984b698bda1f6c4864b5b8e7214145ad4b659136249c4864b63913a14da5afcad516912d7659c8b2d14be1c6c2cb81c506692d6e3948a0096b319fc339849f16552d5e4e989a082c3058423d4b55935a1a025a9c033197d2d4623486290b311f8631687e0969f1ca41128a010e712d36599820d11c921e609a8878844b39d473581e51cfa176c3438ebd04492d2e13a8270968b2cdc09981390e3a23aa578cb37110e2bc2296c52d019d08de11b8a52852337041488dc28c672f6431942259da22cfc7728eb904492d0e4408ad696830bfc17b4b1b8556010c586cb09163611ea583c45502fe0bda022c03100891b7e36f86e294a724445e88914900f22041434725924e0bda379c3b9122917ce4e589a0844b3b3450f8ee1137213d47a38f331eae3d1437a8f53096617cc11286c58de613aa2fdc9ad086719cc4e789a087833a7c586872486272c341e040bf9d3e02fc5838a530866201c18986c50bf63bba45ccb07017e22e2399cb0d0e651b8e74f86e2872f2c1c05f8a53072d17de05f8b070bed1c9e74f87268a0b3a7c2824051817e01422face9f017e2c1c52985f4882f02fc58384168dbf02fc58386de8d9702fc58386ca8bc302fc58385e08c6f02fc31b45ff817e2c1c2ff491d817e2c1c48e4415817e2c1c20a4341817e0d020a0c0bf028114ee583853a883b2c1c05f841c8e032c1c380400b960e002c6ca8da889672c3425944eb961a13aa59fce9f1d4d2c9e5838d92964b2c1c6c845db9d3e3aa2203c5db080e0e1a2edc9bb0bb61a023f0c9bb0fc12c76316883f0c2a05843404615907e185458e82aa964727542f7890a964322943534045808a198258fcae712cd2bbe33885ab0d61101e2038aee963b010c58dc40706fd2c66595867113aa1f8c43c41df838e077c26b4431960e3a7c05f84170dc62c3c2184b178a7236aa449ca9705fe224a58ac4f916752c4e58380bf0c6e14ec45384148d9b1b341dd4b1180ae0d0a587c8c91ce92c365868b391f3a2b9c7cf4b0d9f3a15d47cf4b0b9b760f22584c47b179a119a14ac28516610a4614a829105e52c1e6c382151b11204e5988dad1b72204a10ac215166100f601e8380960b26e47a34b03919623341784af3827604d43c18b370851278e20289e295e32cdc52e864a88771b3c27d40438876010c596464396660b5c065864295df010c3404aed966e29744ad4aeb9b820a0c6e14ae99b2e14e46cf89e895cb0b5c0c882bd017a162c1584ae1817e2cac66b889106812b7e27284cc8d5f1abc17849e7817e2cac66a88f906810fe62bd8270877b02fc1fc89e6817f32a465583bd017e2caa547cda11b6a2a3a56dc6911d012b666ec882f1bad2b5e3c6878f05e12b4e59d858b15a10fe61fc814111f2335a4cfc2fb05e118c64ce899f0c612b460c88ac589c61332560c19d0f39258e234896312ca223255dc037165a10ec4814821858e208451a459789ae) (ReplayFast.packedGroup 6 0x206c19845dd8ee2220a157cb37150629ec46987450e2a0abc2dd864d0ca61e0c41c85dc95c30f741ea893f0a7e11bc29b494592ea2bec57b8b3710a620942748207128a256a1caca5914b60e52562c189158929ee4d485451341284e6cf89e993d22dfa164c4e105910c7e32a831f164921ee0ce887a940711fc4a747798b1602f43bc40d981b2036c1ce470f8e461c3a4d7cb290cfe21043c58b6d0f0526460cc82ee8ef3067416d87a08bbb1de42a5816b02e60ca42ee495f9b96102233cc691182d15462a883888ba72ca42e986d50cf121ee2cf87a0867f0cfc59d48179652330457047eb9d2e176a388c3a91cc11a4e3678b988cdf309c772464396660adc10b8a348c671ce475c87331da626f230ac093166e10a22f1c9ad16b217ca29ac9ad048514263168b28825304a467644c19b5a0eea209cee10895102e05e8c1c87b7213c740422b8456168a1dfc97b0fd50ee617d859c837b13a45a48a7b0cb1024e596858d1676024c4d488c3180a06f21c7c6290cdd0c9647c85fe862b300c2ed8bcc85031cac5e5425d94022f220dec31504ba0b2c0de425d9666064418a8b7b0d85090e3398b56837b21ec4d041458d2a1a4c4c887871102253a049cb3b097e2cb40de814501262cec4c989cb0ab90816388865a837b2ca40a2867f135a024c2f94145965a2cec599819109c6163418a8145007e1d942cf8440828b2cb42c68b3b16660c540c886c316f62cac0498b290cea26b45ab40e596722b74590409381262bf4049853516762ef42608443088210bc102858d01ca2cb207dc413077d03961928b29135a18b459c833f15ba2cbc4528b310d4e190c5ac88e514b6296457a8af916560b1c441847a81273e2c59d8205119e3d7c59684e31cc216345988093165233043e4894b06723bb41c78e7517f2352c1de865501f63abc200840b165a00fc5de8b390ac610a47968f3f098210bc271833f12420c2c00588a51b5a2cbc6af8ba310be13fc5d682811b4a204c36787050e1210243488e810e1614140728b39114a18045fc856308523cb479f8443085e0244315862516062fd42038931121a17b40a88b2b19ae33b45bb86cb0b3a1b3411587070b4503964d7897b01ca24c448685ed02a22cac66b8ced15ca1b2c6eb86cd08762d3a072cb390f061a9c23781bc8127097459d8bbd098210bc1028acf119e2cb4271833f0c5a20fc33f89ad012600fc3e4894b067203941438959015e220407a81450a022cba0a2c8cd17f22b5c3de817f0485024e4d6825d0cfe081459d8bbd085e233c59684e3067e18540498b1d008605141bb85e309de14244658ad7135a20fc3168b39159e22941ed85970d4e2fac56a845f0f7a071c0c1821d102d090e59c88a503be101c1dc890d02a2053c35841bd842606fc0e881d504de2fa412181bc87b72b3c52f878312be284c0c185c884bb2ccc59d84c1165a16345978b3105aa1b0a102cc1f15fa2cec2608429088611042178c21183e233c7af833f0b1a2cc46128e7504ba375c59784f309fe3bb46d68b31165a217c6a589211abe359c5d68ae916fe39841858d971b4636e429c8dcf175e1a4400587030e123a043858213167222943008f8b0ac6138c3198eaf12960f6c65f837f077a00dc2fe88e1040a11bc52f86a68c67352c490830b1b4636b46dc8b310a72373c5d7869100161c0c3848f2d1e7e3b141e042058a723e2c7968d97164a2ba45bf8e6903ca39f42ed8ec50e5228043fd8a1f1dca3b446018bab167e3a247458bb10dba0ebc17f820484bb084c59684e3056e308c5958b2f0f0224742cf8b29133220bc415863316062fd458c8135000a09745014c27982a3b42612cb3b0a022cba611c0cb0c5d04ae10d82b7019604aa610cb3b09f22cba60fcb3b165a163459982b716622d3459746e199da1b846754c1d857a06140954c1b828217f260cc6410da1305e7408c159d2e2c9a609cec50dc93046567852c981f00347c583c10e0e1db47574c0d887617e2605cbab167e2a4436e880f08753026225844c980f06143614c0593962a12128cd971b3e1b1c1284ba59da63b922eec5dd06052e5e6cb85e108762c5c42249db92f625ba1d8ca6907622e92393c021013215f2067c139025e033a383c453172d022e59a840501151a2600980150d11003e008800f13b5108e3838422868b0d1421147098e0e1c22259c3450e11104e25984128bb7176c3934c038bb63afa593c5db1d790e4e1c98b2686170c2c59344099bce1022592cd7d16492ffe5ff8b30932f13844cb4b1b96362ca2600c60b16752f0e5e18b3c96db2db45944b5985962d62572c22715c92f8e2148b3c95a32b4459d4b09886a2cea506c13914191e9610a87a48fc31f8459a4821842a2082462cb091651165e2cb8b388f3323143cc4a3194622caa02cc05700b1057607a815c951f2f8c59846cf951e2cc227dc6cf09f50c4e75c8ed31dca1bfc1894bff9b5a204c5478b9f9bca37842048b9e97fb020c2d1489b99da33ac44d883697f72ba45c741b59672165c0da85ba97eb2ce452f87230b2d2fce7728ec51da12fb604385a0953f2ce42cb86a715ce16fa48ec185153d211648e84fa87070e0c594483b908a20ec2744b7996f23d3a5cbcec5172d2fae0da871d0cd52fa65988213047e09ba392c26700e209ba1edc4030ab20f6c1ff8a691705)))) (q (q (q (ReplayFast.packedGroup 6 0x14845f88acf0b76206c5eb830e8bd32cac5b889cf166e2f8457d8af711122a0c157881b0bd125162cf82d50f4117a650e864708d22514446431d966e17a4563831c92a72ae434c48498c561ef23e1c95312b516062c088810f351f064d489cb0ab91ba616f86108daf1dcc33246458ada103c004459b8eee079a157cb371352222453d855d13de0aba2c4cced0dd233aa26acb2910922b3c3168329148d11765948841142e0e1c26a8903074e1b5c441869906522b1c56a81db060d0f2e595888d0a1a214c19443c7966e1e0c1ce85bb0f861c6c237846916c60bda1b8cacf06e106d66d68b3112420c2c420883d1982365c1de81b4873b2cdc3c1865715e2133a1c7cafd16790dc659b8a8314a10d9e1988595072901d62bd807505e50cce3038bdf0b350cb606d82ef00a61242191c1fb05e502d605a8afd16790c8616f845c85a30b445a541f783ee2d1a18ecb3712b6296c2f44293949a1912147c2f308a201341ce412597c21dfa070c2df092103760cf851681b706844c840d982de0d0a069c293051e0bca05ac429069a2c041b380b507aa14040698b2b00aa037406c831d06420ccc51f88410c023b1466b8afd1f1626b433f8527065a0e741b184cd034214c4294859d1dda01b4034896301b6049206eca3f10820d9c1ea8b37063214044eb89ad0cfe0e3c2ae8b01158a10d459c842f01ba038417d806111fe23cc581879b17ea21ec34c40e181a6335c0a086fb0616140451f8b2b135a19fc5808367158a352418f8da5166e10bc18c884107aa0e3c57d843516722bdc06e87c112b62b3c6cb8d9f1b760f2465f85631e7e002c3818f5f1dda18047628eaf016a3cb402a8afd1f160f1c2ce83cb03420c8c49684cd063a206c1b98371000a179473089dd11721c246eb8bfe81bb0d9c2948531088610bc51f8435167214040698b2b135a19fc58089d7158a2bec57b855d06320f541c7840f016a01545bb89570b3a0bec03482af1662258c13589f9022a008c06f827b04ea037407089970b1128fe5808a3e84e7058c1394a3f81a62cac7768cd702821bec185800b16522244660805111a6369438187791bae1804762836707aa3abc7968b3715fa3e2c280843516723cfc2b18c051cc23d7c56284b31a9222e45ff496396562cc44fc8115023615ea469c31f0f7f229c5d6436796020d9a3c5cf5f0bb10f660fd81e286cf1e2c33f89ad108210d459c842f166e0c643df88a50be62bdc57d88ff166220e44ad86a708de1f0a092cb3105be084c0a08501158a352418f86fb06163694409800b0e063d7c65f8b37086a2ce42b18f3f085e3cb418c8367074a0d8c730857b099a1c240d0819d033e16746eb887b013612342288d5f05fe27cc03f8b130f062ffc4ad8eaf07b2254c09280b690f71744155816b120520e63e085670c5227da3dfc0d316562ddc2ce822117fa2cc23c5c0d316562ca45bb859d04422ff459845a98ad216a2069c4291602034a18dcacf0635034e57e80d30f7e2cc46d6831916522cdc338884116da1e2c45d8cbf077a140476289cf0bf62bdc57d8f5f085e10d42948b39135e256c5678839125a206c4798698907314e437d830b1b2e368c6dc8dcf086a3cfc59c8443085e180400587051dda3cb40d0819d031216746eb8d4905f62ebc18f842315d20abc5bf8e61109e303a40dcb370e36297c32c47bf960236b40698cbf077a1bec185800b166214e43828b370a022bf421a8b39135e3cfc7768b290ce221045b6878b117626b47968f8b06323b1430089cf15ee2bec7af842f12b62b3c56387c31b2e11bc6d18a3f1b721c6c6e78659150624b453e8e61033a062444187091bae35244fb8baf063e254c3488ae90ca73abc5c7408992a63aba03ac08900e917a659b87bf15022cdc3df8acb0b010d96323896683bb037c2bd40d3886a10a45e0842f069a034c16c8afd0a022cc46d6853904260b7c16a8cd51bae050437d830b00161c145628d49063e36944098baf084633540a086fb0616352418f8da510262ebc7af8afb15ee36b459889cf0c022ce45b88ec5166e158c7968f3f1dda3e2c18c8a85114a398434885e916722cdc0308afb15ee273c34688cd11fe23cc48086f10662191c1ca8b0303ba256c5fa8a7d158e0d9434c45e98aba17ec5708cc11d5e2ffc1e088b916fe33b45748395159e256a1dcc3b9160506d618f8da310262ba45cf40d3869a10a459b843516722f0421783190a022dc44e78ac50ca6088417d850117822b146a489210616002c7af8afb15ee180421a8b3916e23b14069844310f6375c2148b370ac63cb479f842f1dda1a3457e8f8b06322cc46d685390e0a06d44cc89a9134626b44a78e6119821e6c25983bd114a0c7c5708da510263abc5d7869107822dfc574883d159e1c7c506844512b60bdc27485e910a62b5c20841b59662088417d8afb15ee273c21a8b3916e210a459b842f0d1a0c642ae88a511fe23cc4808b0317ea1a640da8395103620e4429877506621ae404d8bfd04fa14a44fc481b94b229d427441b596621a9c26b81b508de05bc22e41b5966e06d44ad8a9f14fa2b1c1b286068ca7167417c81a116ee24b426688a51036273c59b868d143a191c4a28967111a258c3c1865290372bec57b8b370d1a01840ee46538e362a520eecb370f360bc438a865914ba1e0c1ca81dd0bda) (ReplayFast.packedGroup 6 0x8b40658804943b2cec22149d7967610a24d4cb3305b626a2115c085045526be57e8b3c93532cec599819d017a0aa24cec9cb15ba229442149978e3e2afc32b4235846a091c486499596022cca121c8cf048526460468b8293073d5c7a389b9143e258e5ee8ee689bf2a1c26f487f9306262c5a447e590fe253a2facb2913661f9205fc5f50e5a02fc4a8c6011d6125163318b7e91a7024404784928afb3b8c27a43b58aee01ca139c27704e501ce3e083e301be01cc17943b18b7e23b2039c01900e615f21c1c33907050eb613b83ac815b2cbc1798769015a079a1d6c27907620eb41da82f28d6b023435a8b82908b0b0c52047c78e3e1f1a40fc47f0c320bc203bc0770d691f0e0f6816303d1155604a881e809b2cbc0c48501009901d6161857b00ea054c2aa46e9965e140402a86e886970bbc1a58197832e286a044cb2f030a02223e0cb35132a0f9235acb35014a265435a47078df62cbc6af8d6711a501be037807307c91be6594862d135a11ea35ac0a500ee0f92344c1fb165d198e1de86fb1ace2eb454746539eae11762ec845c862b3cb418a45e98f1e18ea2f0ccc109f516165958783072a17b4198420f89e6133205acb31041e15ec05a45819b5a2112290c9d50c8225ca26acb2b19ae224431b446f9676108222ec6f50d8a2c0407d44178c7a18ea200c8a10f090f660068453010e198a191cd711ae62cbc19e832287972cc4109852b04d901360f8804d0a790f1e4528b1e877722944ea890a874726cc33f8a6e8743365c5988dad0a72105a1b8cd97166236b429c8b8a861f0ef437d8d67175a17f429d82511b2e17841dd8b170d990bd61b88b3685a305bc26b42c990ba121a06cc2d901b102ee05d8660855f058c1ec427b966e221c57641b58b5627da08ec5050e51046e598821313f1045e2c282c8822b2cc4109856904f609b2085c559011e101422983ec816b025c4fc4089949207a2018c34d006100ee431877b05ed00c659880310a7236b457e8b3d086a2ce42148b370ac63cb479f842f1ebe3e2c5f08afb15ee3bb458080b50a023b145628d4912420c2c0058705055e398401d8b29197e21044d683bd10720c7c6d288130e12042c2728a7d125a06840ce819f1bae2ebc3488117166e2ca4420887b1a9232fc1de831f135a20e473086011d8a158c7968b7108ba04545948acf158e2ba44418b7f163602241e0411592b604544a8894313ee1ad4286411799ae045c470846f1672229416885f2822f248418583bd063e36944098baf0d2218046d68b311d5e2ffc1e088b916fe33b46758ae90df218b408b410b855e398459885391b5a14045808ac51a922484185800b0e0a00ec65f83bd063e3694409870915ee2bec59489ad17c22bf459e8435167210a459b88411072180476285631e7e10bc7af8f8b1dda16ec38a810b10f617443a388310a9a1a046eb82f1036a22043e18eae82172bf459e8429166e00ec59489ad17c210d459c842f025a11a40858699139623cc2ae41178652166208ac6011d5e13545fd410b965226b431489f702ee272c245403b855e398459885391b5a14045808ac51a922484185800b0e0a1804762803105be015457e8b3d042610d459c8429166e158c79f8443088210bc7af8f8b1dda02d4164852116ee255c6eb859d09660bec04d808304561a242948eaf04d615dc4fc845104f60ce427284d9025a042c01d811b08020bd408b410b8afa06d400282f716e2042c08a840f023906d67968d49036a24841858dad16622cdc187877b1a9224845d68d5f1acd0c3e6d28813175e1a441e08b7f15d21c7c567858085eb103c53442af8a022c045628afd167a10a421a8b3917c22bec57b830f135214045808ac5166200c457e8b3d042610a459b843516722f8457d8af716ee167417d809b0d12272c45282f5055d0c3e59484930c52188c157899d0f810bd6546897b0b310b0641e871f0c9d04b659b871b14be16ea018ccd502821bec185850116022b146a4831f1b4a204c59885391b5a002c3828b2b15fa2cf421a8b3908522cdc2b18f2d1e7e110c220842f1ebe3e2c5f08eed016a3b1430085e91cc21c240188cd502821bec185850116022b146a4831f1b4a204c59885391b5a002c382842f15fa2cf42148435167217a4730870916562dc44e78213166e110c2208f5f1f162f8457d8af71dda02d416485211bae2ebc34882c109ca29f4496833901b60e8c1d083a5074e0e7c2bd812d08a20c0434c83cb013a27e4246856905c10b06301870d1cc218047628cd50282352418f8b2b0a722cdc79f8b39085e0b0417a883d0e3e2b3c3b0858085eb1dec66a8141063e3cb46cb8ae916fe39a40f285db0e5228043fd8a1f1dca3b446018bab0bf210ec364853b1abe17f2160ce610c023b1459b85631e5a10bc1e3839d061e2b3c01d8ae907a6194a018cb29197e26bc42085fb11f222e45b686cf08121a44018892d033a036c6eb8b7f181e11bc45282d08063398421a8b3916e218047628b31042614e46d68429166e158c7968f3f088610bc2dd83c70e361c7c294869908d20bdc6cb83a70a1a0014364809d0d9a27e41e087070af63abc01882c085a323fc35342c187a621b2096cb310426025c4fc856d0ad22d1c17082c105a204b40e482f48b0316040b24521833a2512187c213166e10bc1e3839d0f06)) (q (ReplayFast.packedGroup 6 0x42c066805d00b101ae57e8b331676233459585ef033a2bfc1a884630b3e01ac59482ad0afe0adc5964337966e0cdc16d8aca866f2cec3a488cd114a272c17c8b2b0bde03e44898a510086182c5988a750c362ca40368065135a132419b8b35089221b4563866c95972ccc30580c705512b1e1fe85a6958b0b54598431382162a841f5852b08ee3e241894643919a173458880f886df16bc59d846f06a20d3457e8b33033a2bfc57a8af9119a22944e582f9067e1f3c58a8b23122a015c09f80e506de2cac12f8a5b09d205bc16d80bd03c62ca43218b2d1096151c48148759652189c43a45af95fa2bfc17c8b3b08de0d4430d8b3088df2cec57e8b3315fe1a2c46688a513962b1c4e588cd15fa2bfc2378b3715ea0be402b813f0bd617bc5958ac5166602f459489a7018e0b6c59d819d15ba168456584e509c612e45968487068605bc454884b0b5d2b2e59980c7167606742d088a513962b743e980e514be094a563c0f90f9e2b4459685cd165229ea2d7c7770b5d2b1657e8b3b15fe21da237cb3b166606744528add09b6145c3e9846f0f9e125407285eb039a094a55ccaa716610e9e19f80d8835b242c48b80f9074e06b23e3c7c7166d1a565d58c0b124e3a22345cb3b15fe2cbc084810d0d162cac34a82cb10ed1c6638c87730d652a3659d8ab916522a3457e8aff165e2ccc05e8876957326cc33e8a6e951f06040ba8972951b2bf459584f115fe2ca453d4a8789ea2a166098ee294f72cec5998b2f166208345494a75966608645494a69965e05bc5b5834294a32944595445982de116423c836e94a31484320818d0c0d293659e8bbf0a7d291e194887f0f81290614f829b04b128fe596879b0c991cde15b8736946f2cec21a4a03967626a40188b2c88732cec21c48ad965e13e4456463b8086119a31cc61d0c7218ea1b4c56106d115d62ba8ae7167102be5968037015d27de09d813911221b84595474b8a722cc20bdc18d02f60cca1c9c3931ae20c2c4908d4b1a922e6c6b9418b965e2cb40c5874a937f2cd45948405137d0336594867501990dde021837686f72ca4020837a837b06f459b40b5802a02d2196c32d165d21ee43d8b2c825706140954663961a2ca210bc2171665105620a8662832f00440cb4945882a25124f6c111140518a64208628932f265c59b40e181c22cba1ecc22107b11f0e3e18b2e880327b420047e593da1f924d7c44316750abe1578b2e93532b1459d40cf8276033a285c50b167908ae1e2822a8aab02e42aa433386662caa108c21117f90fae1f58ed8803b007400c8322803f008c00f832291ab0b64133461b9666086440140ed945e0bc203ecb29023201f407644178c36105a225c44b1dc23b8c3008eb10dc906ae0d58b3491272ca442081609073223c17b48218602185a402cac715962d223fcc0270b391bbe3c186588d2720e4594468995ba25c22a0cb35062e1502314c2c71699148e09d836c836f06dc5e744dd86320f8a1f5cedb13ea1fe21b6cb2b0b560bdc3208606835b010c1c041ab861a0f8a074c1ad035603a21b4c08d04ad0d8e18c807883df07bc0ff8334867b0bcc3b482010669085e10b82e6848b138c4e6422d87fa1fe2085c1e900560d0a078c16f0685038e03c80e307d5025666b814116762b145968d49063e35c46b9833d10c61dec0ff8d5f02160bfc17b8095099a145c26f836d1cc203c40a086fb0616002c6d28703085e2cf411688130e123e2459b88931e5a27cc4fa82ff1ebe2cec1228afd167909165998dd910ee02f40648baf018e3bb465f86910b422c4c59c8f3f04a223545bf8eb11d8a0f02116cb370e3e2afc12240f18a2e133459d8b3705fe10d459c836306d21374598822d014a03c42d489f90a62148c2038078845b08b4298852904d5137604c8b30812b335c0858b3b0342067459984dd012a167454c44dd967635c466b810b039607240d084dd1676067457e8b3289bb2cec59e859d00420cf411083ed87f22cc21d5cafd167908b62ac808d07d9042e59d8ac5165a357c6b88d730d12218c0a086fb0616002c6a4831f1b4a1c0c228832301c616dc73a800506220eac1168b3b06460c446b88d730d12038c5bb84dd143a042a26ecb3d15fa26a2116cb29197e1794589822d09ba2cec0ce89af166513766d2800b0e0635c459d8ac5165a35cc34480e30b6e114473a8323000a0c441d5822d0ef6218c17b84cd0a2e0da459b89af1666137406b8629133a2cf2314cb390656032c43b44dd966610bc59e8b29165a1dec4318323000a0bdc6b88d730efa22ac59d84dd166610bc59d8b29165a1dec4318323000a0bdc6b988ab042a208440286750192031c51b8629135a05f423d87590dde2a542d08b3915f22bd427444dd946e18a44d68abd090621dc57a86750192031c4fb85a10dde137459c45a196760cac21b82ee845b36846dd83c916763a2c6b88d7303fe275c11681a1009e1334293836b06da27747308b331bae1c242d08213166116867af8ed91dda1c846d08dbb07922ebc3488e811d2e1a4c2ac8b3b15fa14fc2d48b30845b28745948b3b158a2cb43bd886305ee35c4229859d002a08b433f88410ab2021c3e083ed0c5226b41b4847b099a05dc0e581c9086a2ce459885a11542272c1e346938a663b147c58315175639f46d686928b5315b42d4422d9666) (ReplayFast.packedGroup 6 0x193219bc8a515c62a2c353428b9abe2cbc5948cbf11f22c4a144c1070212076e58189cb1215075e0eb81db0f79034e069828b01a60a2405e428b817a0a2c179431f813a1bc2189c595066205c417b42958e3e28fa149cb0f1755050e0a1843a84ff39f45d586951d1509761a687fc82870a540a14251965a138c0f681be84733d1c39d8652844b0c441c241e5921609fc48940af965a00dc05786050cbd038659781a1009e03820d4c3390a120e0a0c9c19306a621a20cbcb2b0d1a274c2ca416389be0a4a0a1c80f1662000c57582f28203030c01a819681fb2cbc0f48b6703d503de4318b410645035e178889f0d5d034630b800307d5033673a8e810e162d6c11240bd89e613fc5a340a9923e1212052cf5f146e1fea04ac4e3007e17c2035c5cb0bd603e202ec9cb119a1a2c4d0842f1dda2bf46ec8b331ebe2cec57f8af515f21d243458a8d1cc2233445289cb05f201740a18147035201ac052825f012a23343458af915ea2bf457f805d0286051c59d8b33035201ac05289cb11ee2cec4528b2f0f9e0b6c02a84590685025673a890b067e2cbc6af82db07262b2c0058877113202f40638707165232fc2ce85a11b4a26b47c487031d6212cc04a846301a2029c1a1810b01ee03f40808ceb19ae2c4c6d08dbb07922ebc3488e810e1614140b18b7f1cd2079473e8b27019a3ae457e8b3305b62eac74483af07d902566ec8d5f0726002c3838da50e0612cc7588b351f122ccc56e8b3b067e2cbc43b80bd197e0b6c7af88a50fa62b442728b2d1a9217f404a8b2d1bb2357c1c9800b1b4a1c0c2598eb11f122ccc05e8cbf16522cdc59782db114a297452f8a5b09d2159c2f289fb109614ec2338da1012236ec1e48baf0d223a0438585050152029c06580d7035615943248215146a08e4548825284733a5c59380cd1d722eac73e8e6916fe093412840a99a922cb47968b371abe0d0c2cd81010ca2335c38f8945172e39a42fc86dd03ca2cfc5938eb9015102564cb869f02de204c1a18baf01ee04043488ceb19ae3a04589870b04a214145bf8e6903ca39f459380cd1d722eac59f8e890dba02545cb41638d9e36b207ac01f11f5033679680a99da61cc44b1825c814b2ccc59d88a513962b7448b8485067e0d345978ad10a2e0b6c02a8b2d166e0d0c243887702de11e405e8a070a362ca452f8a5b0ace1f444d385471096183c2338a8f05ed01ae0358b2d01ea272c452805d028e2cec57e8b3303522bfc46682f9165e1f3c56284cd06a2085a035c0f519aa050456e89cb114a1a2c02e814714a22cac59d8afd166606a40a18eed15fe2a3473088cd05f22cbc6af87070f9e2b14266834d06a239d4489831300d61d4c3ab8d731a920292035cafd16662b1466a8b2b166e097c59d8afd16663bb46ec8aff15ea2be43a48b31041a239453a861b058e2ca465f89ad11f23ac405482e71a920cdc52d8783072a27ec0018467047202440358f88814b37640a086fb0616002c6d28703096617f429d8da11b760f245d786911d021c2c7968b331ebe2cec3a48b311b5a083453a861b0d9e2ca465f8b7f135a23e47348eb109f6079473e85050dba2c9c59f8eb91da61cc45008963143e033459a8b31166e1fec7c4859d0a661494295806500ce099c13683e30f8205bc0b180a506222574476431395fa2cec57f87490c162cc453a861b165201b403289ad0a81095e75c8ed30e62280439c89830e65091e12385aa81530b1c59b8abf0f8e1c7c0548319126205cc1ae886c81eb2cec5468aff15fa2ccc02e84e3165a2cbc0a388a513961a2c5628d5f1a92136c59b84e515ba294466a8b2b0352050c7768dd915ea2be43a482f905520dbc4e5868b15fa2ccc02e8147151a2cec2718b2d165e2b140d48aff055222946af8d4909b62cdc2728add14a233545958eed1bb22bd457c82f904be29ec5948cbf135a23e47588371151a398457e8dd919aa050437d830b1676138c6a4831f1b4a01740838b2d1abe0be43458aff028e2ccc0d484db09ca2cbc46688a513961f3c56282a914f632fc5958b2911f22c4c6d08dbb07922ebc34889ad1d62002c38184b31e5a2cdc56e8a5102863bb43a481090266000c548877b02e605c438689450a0a39a45988dad03ca0834314853909f62c9c23386510bf202443dc8bab1b2e0e2c75c84310c6a164c76984ef0f4e1cc433587a514020e8407a8b31165e3d7c56e85651422095c28d827702da0c4c2d043a180d6120a1b8c783132e02a45558ab71f1227ec11c436f966208345498b29197e26b44d388f9066e1e0c1ca84e90eea183a19bceb1166e265c19b8aab156e3e244fd8238866f265c7588b3b12b6195c18c874f1ae608e47c4859d0a661daa11cce6102821bec185800b063e369438184b3162636846dd83c9175e1a441288b7f1cd23a0c385850503ca2c9c6cb8f2d1ebe2cc46d683710a7217e41d08431167e3aec37f8ed31dce1cc450f84190ff603360b685a108ee2a82054cb370f06256c4758239099d01ae29985250a560ed202ecb2f15fa2ccc59d8aff0d162a3456e82f9033a11bc1a68351066e11bc57e8b330b5e0dbc02e8b3b15fa2ccc0ce8aff08de0dbc2d783510d160be416d80bd018e032c59480d1014e28d432182b7165901765628b3b069a2bf4599819d15fe0be403580a70686004c05480a713c2))) (q (q (ReplayFast.packedGroup 6 0x15c1518d971ebe3bb465f8b310e0233540a086fb0616368c3818707102636b45748409084614e414586c90d9a213c07781b1067e121c07f8add1f16158c79f8f2d05360bdc002808111fa17ea040cb351d62156404080d51d8a07c426683c1165a1394730835b11a62f620d8c7e31abe015c59c85750aee03446d68add1f162fdc29c8b2b11f2335454f8597111a05bc12c82f704de07ac73a800504f21da45d88e81064635243908e970bfe39ac73e8bab1d8a0c52077c28d16760e1c22084430b3e2ca41d28b37086a2ce44158a5d1631016e59d8387086a2ce402c829f053a15d45718ad50d1e0e9459b842f051a1104221859f16522cc4595882b0de2112458c85bf01de2a2457b888280b301c4347829d05420e9459b842f051a0e1c59d84350882110c2cf8b29166214e466a81410e0e0a8c14f829b04c236b457481c300b2016c19f882b0669016e59c88a51656273c5948a31121a2edc353831306da207442d87d10fb5016621a8b39114a365c3808cd502821bec1858da30e0632fc5958b2911f2204c20484231b5a3bb459b85631e7e110c2178f2d0602297c28d86a702de1c8c0e28d5f05160cfc1a181e9021635cc364802700b20fac366859d00b6213c17d80651542057c581852b0a3a3b142fd8f8b04aa3ac4066815d0bfe06c46a541c396760e1c22084430b3e2ca415083a5166e10bc597843516720a8c28083b514be146c41881c2876b2cbc59d8501051a0e1c22084430b3e2ca4130868f053a0a841d28b37085e10d414f882b066b1bc458c809d000a281c0b7810b07d9070e59d81c3038a0d3456984cd09ca0cd21d0c2f10a8a1f921cfced907e63b6a130c2a1074a2cdc217828d070e2cec21a84410886167c5958261103a216c42986bb0d6e015c59c88a50bda0e844528b290fa21e0c494818112d509861468b2b16760e1c2208443139e167c5948435167210bc1d28b3705420a7434787e3114a17b43c1869f0d4e05bc07f425980ae05bc4db40d580520354470806504c209621c3cafd16790a3659d80c9018e167457e8b3c8013141c0044225873e08920d5cb35011e15640d541059db227d430b83cf06022eea07fc057067e0d0a062c64b17ca1962038c82f00e102be280892c80e301c459480c301822cec044c59d074d01c64188b3b074e110c22080cb1656081c4e7843516720ed441f842f074a2cdc15182a1053a1a3c146816f16760ed421783a5166e0a8c150829f053a1a3c14d84350886110459c80cb165602243a489b3135a269c4da838716621c5c3918b2f00e22cd459d8443085e2cdc19f80ff01e2009c22940718776214c42d80c509d212e445286a70aea2b541338aa104de2d242ce8071004e009405781e30be229f408243bb9656273c3f18afb09050e1e04489b3136a1d2459d84430882032c5958207139e10d40b783b5107e0e9459b82a305420a7c14e868f10562bec4cc83c9085e0cfc25c83870a022cba1c3cb311656273c3f18b39077622942c285ef0d4e2a7c52982f115aa18fc3e68883125e0e1a1e4c4cd121e1a6c198805706850a36505882b15ee2bec3f1828d067e16142cb428d9656273c3f18b3916762cdc26684e507920bc4568890f165a174438f87830faa193c32c859715920a3443e888305ee0cc402b82c887932cec2668ad1121e173459643a795fa2cf2082c0b1067903160b783a70ff20362044cb3b088611040658b2b040e273c21a8b3902de0ed421783a505460a8414e868f01122cec21a8b390e460e9459b8717088611040658b2b1662167c41f868f0fae273c0b783b5085e0a8c150829f053a20ac57b8afb09060cfc5218a29099a03c427280570cb2223c2d64089818a0cfc51484cd0686015c013859d166201b40328aa10a3a15b42b4882b09ca0cfc5958b3706622bdc57d83c90faa2f94564865911060c6414683e507c60cd408280eb0111031659d844308821a3c0658435167205bc21783a5166e0a740628057004e16745508575091a229435340c5888611042cf883f0d1e032c59587d7139e10d459c83a5166e0a7406288a5167103160628783136e2da2062c4430882032c59589cf086a10bc15182a1053a0a6c35385751542167417c82f111960312246ca5f14ba20ac2d640ff966e2cec21a8b39165e1c5c0b7842f067e28a426680f103d2139407f802703de195c32c859d0aca0c640328aa107ca0f8c2b6856901d604145a34483965e2cac59c88a50b0a2c643538a9f000a15d456a863f094a099c137888300ae01c40f1876901622cb453e833c88df1b2c29c86cc88b3195c5648b4888931f9c59543c9966e2b3c578873f0b750ed659d83b5086a2bf459e43b5967600a41da80c70b3a2a621dacb2b167600a459c842f15321674467868f053a0a7c15083a5097e01b41a688a500ca019c2fd8b35139e2cdc1518afd10562bdc57d87e30b0a0ed40b7834300ae28c419883bb03ca2a841388a431106147440a8a4714650ed659c87e30b0a2cec28d857511c10e9e032806700da07a40858aa104e2147405880770f8224141f140f181e2282a1d2cafd167a10a459d43a18d3e0e9c353427784ee12321c5c87f1db50e161cf83a50101035606a802905dd0e0e541871f11790dc646d88d90c990dbe4f9886317020c8a0fec1fd168d0d7631d8662840f188410343398bae) (ReplayFast.packedGroup 6 0xdcc1f1424f96761a1c3bc8b3c83ab05041de8cd7198226cc28340e9965e194c73083a316021a1c59e80e9167610a2074c0e90ca639843438b3d146e2ce417a8579166903a659d8185057a00fc3438b3d0ca639842d889590f42093c0ea80e906c22b4a347c8e911ce1932345c2b90b1600a4560463f918e1f921a2c63f06891a1e57e8686852b2cb441e82948d0f2cbc5998b310572144a334caff03850ffe38183fe868b0d143348bae8cd72ebc1a243ff87fe0d12334cda51025194e3298d5f072519665988dad0a721c12329c6591662194c2598dd915fa2cf459d865f165d198e0a086fa8cbf067415c858b00521e7232ccdd70966194a14dcb311b5a14e414d46438c86373a329cdad1662002c29c87048c8736b46dc463f8016369438146359656335c44880508c1f0e4c6cb800b1b461c0a302c8a50d1117f65d5850911f6007c27d4495953a2cba230cced0dd633aa207c421081e12521ecc01307b1103e0e680e485cb2344471855c843f0bfc5bc41ab813e20020a9c1ab05dd0536047855902990026172840f0011053610f814c80732114161815305e6118401c45c793e6049c2e385e48be3013c1a145eb8dfe29122e9cb3714161c5c51686568b97211c35c45af919e26822d2c9cf0ab91686020803f0c99166e21a8b3c8b2b2f8420845939d621bfc542409f813e242a2c2cb290bae05f22afc19f0999129e7a78f5114ee129c07b8b2d0a8b217c59745418d0e2eaa29dc9df1671079e5978a490312079a28dc2cb0cfe0a92289cafd15fe2d3459d450997562cfc58786dc81e703cc59a450793a6144a279c7d909362732249cb290c4e124a277c055098d13b644585a489cf08ac2ce44cf806228742298b3489932cb408681071506173c51f448d818e2fb2243c58f01f504866768ceb13e60484556448389ca136c2718b37165a21343fa427d84fa2cc223ccb2f00aa26da239cf5f16762cf47c586a90ff610a220fcb3d086a2cea11cc9b90471103659a840d0c2903ce20281aa807300e4079440d8632160a1ffc813175d0fc6594867f06290f964bd852087af14fc5e043d19676070c5e043cd813a12821e4c7a316d62cca1e0cadf167507665948b37137622243c885d303b20bda1ddc82107d50ed659685cd12050e2e1c58ed8874b22944c74387966a0f143b543858e161c345878e8086eb274c4508b0312150d9e1de85fc86731a443908e810a0a2e1219acb37110a297406243319ace2eb2062c0c5166d0c9e1a989e2862b2d54594430f965216ac273430d949e2cda151c9cb113e259a149c5f905250a861ff840d02460fc420f429f912a21f4357429d935a17ca14dcdb91b9d02de1f880b685270a4c605428d859629fa145cacf06e903de3bd80f684db12e424342619b2e14e42ff4205825e081212dc30d0f9109564d6820b8c5a1ac2104ca21004e12420f5c1eb1675081609988788387070c59d41eb869a2b4a0e1c501069a26a20d8c34d15a106be217833f08e61a9a0afc42f02de11e434f415d86ce2caa07fc3310c0e027446a40a98bda02a206ac1731205033659586410c7e06344b440a3936629ba050c3391659027e0ab8914811b2ce44f58bb68103180442a40718abe13b202dc31910350166391820480530e9459b829f053a1a3c2178b3b051a2cac1c384350882110c59c859f16522cc402c8bf715aa2b8c02d8a5f011a027c1518b3b00b215d41c3843516722b7403888e1004a00a4762829d05420e9459b842f165e0a3422084430b3e2ca459884cb0ab2016c6cb870119aa050437d830b1b461c0c65f8b2b11f21c1c4098dad15d210242118f8b053e15dc29c8eed0ac63cfc7af8f2d05360e8c7308691010214045018385099a2b4475884e5165a352440d88b906321b2443686cd079a2e9a040c0711b2e0a3466a81410df60c2c6d18b3b070e1104221859f197e2cac59488f90e0e204c347829d05420e9459b842f165e10d45988b3900b236b45748409054615d456e84cb0746398434888e1004e00a47628559011a016c52f87010e06108c7c58bf70a723bb42b18f3f1e5a0a7c14d80a1067e290c3e9850315a2357c27280ef165a35240408d730e360c3c2ff8eb10cca033413e8ed907a22902050cb3914be2a7c41586f0813f2cd42fd882b15ee18c42248a9f1512220a046cb3b070e10d459c83a5166e016c52f80711b2e1c041468cd502821bec1858da30e061104221859f16562ca438388130d1e0a74150842f165e2cc402c8dad15d210242118add1f160a7c2ba857717ee14e477685631e7e3d7c79682a300ae028c02b8b3b070e10d459c83a5166e016c52f8071051a1104221859f16562ca414e82a1165e2cc402c8add053e15d42bb82a305360cfc07f8a43090e057c2ac84cb01aa1334046871b15a62cb2046c0ef0cca09f412d8a4104da06bc046809f014205720afcb3511fa17ea051cbf5153e165c145816f038a29a43648267154209bc19381eb097212fc27986cd0b3a09e44278025014617ec41789fd1605028e59a8eb101463b141d181f11cc20fac1e040a38cd20e8c05189cd0416018c10440a182be0282077c1f50ee62cb2040c3d717b5016e1468b2b00b617b4150868f074a2cdc2178b2f051a2cec1c384350882110c2cf8b2916720164038829f053a15d42bb80d110562cac4e787e300b6)) (q (ReplayFast.packedGroup 6 0x1c0c259868f0a0a3cb47af8b3b1d8a352c60d8b911b6a211473486bd1da21e0439883eb179507e659c88a51396245404f8b31088610bc27182d90e3e132c1e2853108a6118c01b824509e60dfc3ff85b703f20c6417f872502de1892142c88b167222944e58897165a1c7c41f8827147a39846af800b0d82198c6b3873f0b621c0c4158dd709662bf47c58af715f62264758867f1dda3d7c59d8ec5085e0e9c79688d11e5a2ce445289cb1abe1b046a48c1b165a398400586631ace1cfc2d8870309663ac42b18f3f1dda3b144d38b311b5a1b745d7868f0a0a22e44578ad513f62e446da88451cd21af476882570e6228043fd8a1f1dca3b6476d89f50c2e26345568b5d175602bc14248d1934223f44788901115e3a2c73a86dd0e422ebc2828adb182a3b443988a010ff6287c7728edb0c2e259402c88bc918f2ce44528f2d1cea3e2c7588eed1cc23b145988dad0dba2ebc3478adb0a0a132c2b78a5f0c2e1ae45e648c18efa12d245ec7e9160522e67968b391d8a0b6402b833f151223d4484848901b202ac7458e7515b63054768873114021fec50f8ee501a20e2c52f80ef03f21992458c771071522be59c884317a9143e6af800b0d82198c6b3873f0b621c0c73086dd0e120b6402b8b310c1a070c73a8f2d11162ce476288f509123a2c0f8872107d614143948a01068e3b947688c1515b62ebc2878dd6914317b45958b7702a1156e56a854682a305442ad489f82aa053c328489991162ce433f8b3b135a2b3c105842f074e05e459689cb0b5e26a430a83191552283423441798cfe26b41058acf0c5a2ce441f871f0f7a229414e88fd11e2077c34c846902f21282235c501140509a659c867f167620fc59a862d135a2b3c105846b1496166438e897912ea1ef40fc81c715f62bdc5a4842f074e16ec13485968d83335c3608cd4912f2cdc59d83a6912b010c0be4377827e0dda446ceb11cd239f435e82570a8217f443184fa8d7b1a443d246a39cd239f41aecbab04ad0a2e59c85631e7e357c00585b10e0612cc3908dad0dba1af45d781f911562b6c6e18b910fd636d45578e691cfa2eac34a828b04af3ac412b426d885e2cdc596883f0c9a0b0432b80c50d461a94564831906ba151c13647a18f422cb23d3c7fb1cd2287c34887a691172cec21a47a18e3e1e82105c151029e082a22ec739182a11721bbc14f06ed215648086799d1639d433c455b829e119a275c4eb1ebe156a424c7d317810dde2a883768ebb27bc3cb4625966e0bdc3c1881b0eba1992287c18505b200a439b434790aa029208ccb2b01320464287411b8c4a0d1c22f809d023505fe59a817f10912226598857b10a11c9e59880190e4d03d6276843b1cc22dcc07a843083c3042408681e0910b10a421a8b87166d21ee76286011d9a3b947708c0890f32cd475786011d722f12434cb311b5a14e45d947538ea63cca42aceed143d213e3018c14909714e4509445d9da226f422e48479b6a211629c8aae84733b443958ee51402287c11c45939b2e1daa27ac59309e920ce0868111126e0dfc59b83190f0e253a3fbc853166208ac595408f811e1fda190c32116610e9e21483a68db727cc19141378db604dc59446879cd21a1a105c83f0415208e17888a31279208611582ee903b39ac2fc4815934e152a2f5c19d1665164e2f5859290031d244d047fd96762f042af47f996622dbc1f647f583462cba3c0cb2d0312138c3c047e78fd6172c2ed47e5983618223e3c27913211ee607b86088f4f3b9476887a5982a1ac42e5cb0f1cf9040608082ee834f220c42985ca8093069c02447a3936610ca015cb2f033a22bc0158a54861b2cdc38f8acd15020c320acc71f02b11e865968a8301410ef61de8b251abe0d9a3cec565157e14fa2b7c5750ade1a9a3c8c5690ada22c23c2cb37110a2bb23b5cbc7155e19543b4c5390d9d1d4e27a80d11dc11d3e5958cd511f218da39fcbad114e0502399c609114e13b2386c64113b51c2e556870789f62dca23ccb2f05b611e214acb2d15060a5237dc319061907860cd884103c11bae01482b085830b0459646dd8af2204a2e7c3071312261417b42958b9e0a52367cdab0c111b36467834d1396027a364c8970f091b1e5988dad0a7236d44af46b99cc2305435888fb1cfa007c5758e69172227a20a0c141164a357c60d454589822e442a28d4887ff1c041ff466b8a0e15e438188130cd503c64f780f080a3198c02846b19d322c9a354ce991805176e74c85da8d2b3a5c6014385909e0e12348c84f1d051a3e34883848d0f1a4474144099b9a102232acdcd16fd0e4e1c98da28b630e4c6d2400b8726002a185c30b1b4515e61858da48a0f0c2c00544ef91721b1a276c8b90d91130645c8da0877b0ef432a446f877a1bea0a0c1410ca90a7e14f82f0882b1054237416382c62cda207c42f081d0dd6089837481af2c0c06b40b5803202d2200c41509810f5e43d8b28869f13bc59741b183622cea13bc2771661097612e8b3a82030d3c0804365821a27b2022c0c906a6069c022434589da2ca219bc3d7167901664f7805885eb0cdc59c424f939e0d920eac8c1080103a60748d5f072503a60ea80e91bae0d120eac6531cc22f840ea870681d300a45978b3b0d0e2cf421480e9049e2cac5968823106220cc3298e61166e1c7c3478506857b) (ReplayFast.packedGroup 6 0x6c451e834d1cea3e2c7af8d4912423b147588eed1cc22ce402b88f5143a3a2c23184c50a0606cc09f85ef0e322cac66b861705be0712136c42f097e1314308816f06860b7c66a814118361bca0e8cb390f0e22ba0e2c14108b906ce3c6878f1606272c33f8ad70f9a20041c341b1966e10a2071c83f011219fc0fc84110f1a1e3c5818af715f62cb459d8b3502b22ce445289cb00ae275c59b8a3d01c60f141e180db100226844d388eb05f22b5c3c3829f04da22bc56a8297004a20cc26f84b90d360b02071c83f03f219fc0448b2d13ae2cdc51e84110f1a1e3c5818af715f6357c4e58b3516762ce402b842f0882110c0d880e31abe2cec59a89cb03f219fc0448b2d107e12ac208821513ae2cdc51e842f15f63e2c7af81591bae2ce44528057038a2cdc59c85631e5a36b46a48921166a2cb47588eed1cc23cfc47a89091d1639d40d985ef1656335c1158141183632fc36e866b0e6e2ebc3908db50cf2141442286a2838b18440b781d109be071409f85ef076a2cac16f822b0642078c2b787770f061f440be41d1966e2ce447488ae81c7036c17782f9004a2b5c14f87cd10022684419886d134e137c25c82c10a7a21740fd877701c6151c17b84e90aca2b540e8469b8a8e14f214bcb2d0cc21d8c0218abb0c9a0a5c5a482310ede21d417b426d914a20fc19f87d30a060f04487885d0d362c6414282df04d923ae1e2859c9023159432b41b196762cd40fc867f01122cb441f84ab13ae2cdc51e8443088210bc7af8d49124205646eb8057102207e433f8089107e10444eb8b37036217bc0d9481181b60bbc3308763008632fc487864d077a0d9c3e980af0de719ac46341c582de1e343c78b03042a2cb459c88a5139619fc41f8ad7053e1f3440088af142e15d44818321038a2c62308c6970aea132a244c2f7050a2b5456481d19022173a0d9cb390f1a1e3c58189cb0cfe2b5c3e68801070d06c659a8bed16550226418808900522cec2c5891d1659022616a8b3b0b16089c0ce802905622cd459c8057036202240d9860d032606e40f184890a7a05bc25f8b39114a272c4eb8245085e167459b87130b2e0bec52f8b030de5022659d8611097e20fc59d858b13ae2cdc51e8611067e352416a8b35036239d47588eed15fa3e2c47583c5085e162c4eb8f2d166e0cfc4908d5f00160b54113819d00520ac459c88a513963b147308057115e15d46d68089001e19840238cbf15760a0c1dd83bd06ce0abc38286dd05a21c2439085050e5228040528a1f1dca3b4460a8adb11c635c40e88be891d720fc57e8b37147a162c21788ea846f2cdc5958b19046e170c2ba879c91d72cdc59c88a5139622bc2ba84ca91d32cdc2ba8a2d0f3a195a473c6970aea2382308c2d51676067459a8b3900ae18441a1816f085e10a43898b3711ce0d4c2318453166a19fc47485ef091a2caa474c2fb119e272c17888010f9a0e1a473c58b08522cdc1a1816f085e1c4c0ac8029139619fc41f84cd0782243c45f80430cc2167417d8b0305e220043e683868ab72b8c2ad41b1833a2ce445289cb0cfe015c48489010a020d3412e82590362131c1e08b370d2e10bc1608ae30b2e1ddc3e889a091c72e4436342d196723a2c55a88fb11ea1c9452f82d0911b235444641f9904a07e216ec2dd16bd236652c80c491ab36d442248d19d62305245ccbab0d511c6638c8b2c83f319fc05181f8916312d44b5485591e2215233cc8f5121219e244cc6cb17cd225e4588616909f0f6c42748659db20fec76d484790c6179235ece690d791ffe5988e6115b61e944228e688e6f2e441b784c08d8317bc5ba461980521cda0fccb0103f111766af800b0b621c0c25987210a0a1ca45008b310dba12445d78b391e7e2b6c2b1845c83fb3b6476d83bb07f60fcc0fe4079966a3a244f88ab506b22a9403c45e79722211a0fcc1f915fa2cf22abcb91178d0e3629c8eb11f163d7c6d686dd175e1a3c2828adb182a3b4412b87311756280473e84731cd2287c5578ee51b6a3b6c4fa8b9105170fdc19142879da228047728a1f08e509a62ac88e1010e0e1c3e08571063228342a141f9967607e40d0819904d2114c3ff8b39114a39846af86c1033a375c0c48d491836225c596871f107e1fd451e8f5f1dda19fc4e58afb15fa3e2c21783a7098a110425d859d02f23cb417d8619050e2cc44e58b39114a1b046af86631ace1cfc11485570aea15bc42183a511ea242435d838d1d1639d42f388650515186659889cb167222942ac88e1010e1f042ba85710a860fdc1fe88af0602283417988fd0632200402f428794be28245078253117e1864516875d05e109a63ff8b3b03f2225c59a8acf107e1fd40c48a3d165a05e41348287140a0b023ffcb3b086909a659a89ad04d1143e2fc850884d32cd4134862d159e075a142ca2504a509a66088b3483f31ffc59d80570d82225c445826911323ac414283a71e5a10bc59c81c3114a39d442f8e611abe002c3318d670e7e16c4381882b1bae12cc57e8f8b15ee2bec33f8eed1ebe3b1416c81f91dda143a0fccb311b5a1b743068baf0d1e2b6c282862503f223c47458c151da21cc450087fb143e3b9476c8edb01a20fac4c6813303e22e4c44241f9885e2ce445289cb1002027c457857515aa07e23ffcafd167918967588e610016198c6b3873f0b62))))) (q (q (q (ReplayFast.packedGroup 6 0xb5430c406396721d843608b710f0e2fd434c405f8cfe2ce441f87870f3606dc1bb84d70ace0952003c007166100ce5bb84e6804b0b5401482b0800f2c040198b3b166a00940038353119e2bf42148f2d166e3e2c1a68e7506a208a46af800b031202246eb8b39114a272c7628eb10cfe3bb473080571002055c00388cf0cfe272c59a880100662cec012835315fa10a47968b371f160d3473a8d5f0016062442f80891bae3b147588eed1cc22ce40fc805711ea140c745859d03da07c41f5805f0e0612cc39085050e5228041a38ee51da219e45d78b0b00c604cc09a82050bda17941158cd7197e014431b8bad1721055e366842f088612fc2ce88af08a614f402f857503da07cc0f8870300c614fc1f584b3175e15242a7868f15b614143948a01068e3b947688c1513e20b8416840e39e5a062473080570a0619e40f681f11da20fac3988ee514020d1a031c2830c85017e17d8d5f0b620cbc3cd87cd070d00ce59c8b3b166a00940038353119e2bf42148f8b069a39d46af885f0112375c45289cb1d8a19fc77681f9107e10443c78dad1002018c59d8b3502b220fc044867f03f2104457b8afb004a001c1a988cf15fa10a459b834d1cea0d441148dd7167222944e58ec51dda16bc40089a700661b3448a842f0886167445784530c2215d456a805f02de29f41908b49165608dc0ef851e80c700cc6a5832f0d9a248436e8baf00c615d4470406396722cdc45289cb1dda07440d585ef0602335c31240339ebe2cd42148f2d166e3e2c6af81891d6239840fc805711ea140c745859d03da07c41f58033026604d410285ed0bca0b7c1158cd7197e198c31b8051164a1172019cb35143a114c2ce842f08521ec4134400783f22cec59a8089004a001c0a380331a96248419789d7166e2bf47c58f2d1abe06246eb89cb1d8a3ac433f8eed1cc2015c7af83d11cea018c099820515220b7c30680d108b9018e73a8f5f1cc2002c49085790e0612cc59c8b3715fa3e2c2178f2d1676138c0c487d3114a272c7628eb10cfe3bb44578dad0dba2ebc3478adb0a0a018c465885515ae3b443988a010ff6287c7728edb0c2e25945fa88bc80c7038c48a40339672275c59b8afd085e138c0c487d3114a272c33f883f02b21d143aa875707a220b4019809f115e018c01b805e80c71d5c3aa874502b22cdc27189cb0cfe20fc019880110660dfc3cd8319082e1bba02fc44308822cdc59c822908a623a430840339606266417d8621040e167434080331655001e59c8b3b13ae009427181890fa6357c0448dd7114a272c758867f1dda39840fc883f095610443c6878f1ebe0f446d68b031cea245404f815716762cd44e58b39114a009427181890fa607e433f808907a220fc208878d0f1e2c0c04f8443122a26a410a8af715f612ac4eb8b37085e22bc400857515aa018c27187cd10662d8401b81b907661f642298309000e017c29f406395ae0be42f7859d08a62cac031861082af352c19789210dba19ac5d7868f15b61414071cf8b166e10bc79684e310be3b147588b351cc222bc40085750b6a0eec141872914021fec50f8ee51da21e947348aaf1b6a2e4460d836711c22d4c66a406382de0c8202fc5490179009658080e3004a233c59d867f13962cb41a98801085206cc2ce4025965a038c3a281470cfe02247af8b3b166a05646eb8b39114a272c7628eb1107e015c4eb8b3702ae07141e28025085e14cc298859d115e3e2c5718ad500be1e3c3f48417040e1e0c59582df153d017e6d6842f1e5a2cdc59687450fea35244908d5f1ace141c4e5867f1dda398459c883f0f362c0c14f87cd10022684407865915ee269c25989fb175a1b745d7868f0a0a017c6a489211abe359c59689fb175a3cb473084df097214f42a3865100861a944368cbf00c60d9c1dd8b910e5236d45008aaf0f4d017e2af805f064e14041dd8cbf1cea1ca41b38a0117221fec6da8a1f0ffe20d2012cb35107e19fc59d89cb1672229459681590112038c3a28157038a0f144eb8f2d166e1fd47af8d491242375c7628eb11dda398402b833f11ea242447e87c5085e0f047458e7515fa20b4400859d1f1606c420b82070f062cac66b80c505be050418c845d004a04f430b415793ae2cdc3fa8b2d02ae05540a7889f090602bc3e2891516060bec31088a10b3907164eb8b37166a2ce445289cb038a19fc59689d701c62cec4e588fd100206cc2ce821313962cb4071867f0112275c59b8b3b0fea0cfc2178b3511fa20044168afd07821f147af8d491bae3b147588b390362105c10385590f06335c29f80c5028215d418c888f0049071621788af0aea2b7426541b396722cdc17d879b0f9a0e1a0d8c9cb0e8a051c59b8b3b0fea10bc33f88fd1342269c57b87c516722a2c4908d5f1ace2294762879b053e1f340d98bad004b23d474589091cea398449085070af21c0c25987210a0a2bf47c58b391676015c2818f2d166e3bb40fc81b10dba00945d7886d0cf2018c0e241b1924239843308763008e010c65f83bb09060ef422e87730361071676883bb050106ce431848913f506c616f8b1881c72cd459d80e306a606c41e2859c836320fc33f8b3b0112375c0fc8d5f0956038c0d88a3d069a3d7c6a48921166a2ce4452805717c609b459d883f011207e433f84ab17c63cb46eb841101c6) (q (ReplayFast.packedGroup 6 0x2cec59a8b29166209b459480cd166a06cc0458b3b166203a46608d49077a11bc6af8367006633542148f2d08862bf42cd8f3f1f163d7c2b18eb11cc2015c7628dad0dba00b41e284531dda118c01a800f1bae2ebc3478505012a330423786dd175e36b47968b29166a10147588e61044a04143948a010ff6287c7728ed10d7a21140c58db5003e20dc0ab40959cea09646768ceb13e627dc5568089026e0eea016c0cd166a06cc0458b3b15fa2cc42cd8ec5165203a46608d49077a11bc6af8367006610a47968f3f0ac639840de8095037a033459a81b301162cb438f8b3b15fa2cc42cd8b2901d233046a483bd08de357c1b38443088210a421788a5080a015c19f84bf0972038c0b782551bae00a416a800f03720bbc042807b10de00b404e82370aea28b43ce826f0d5a02c418c82f312aa0fa204ace75012a06746eb81c511ea3a2c77681f2838b2ca40748cc108de2cec214842f15fa166c12a4095837a39d40668b350366022c59d8afd1662166c7628b2901d233046a483bd08de357c1b384291e5a110c79f88a513963d7c2b184051cc2015c29e80950782118c7768085038a23d474581f31bae00a416a807b10de00b4055809d05e60c443f683e8838b10a42178afd166a166c45280e3118e05bc6eb82d5068502560de8e75019a2cd40d9808b165a1c7c59d8afd1662166c7628b2901d233046a483bd08de357c1b384291e5a110c220842f0bde3cfc45289cb0ac610147308057012a23d47458eed03e6375c16a800f06860bbc0b782fb010a01ec389809d03890256214842f0d1a2bf42cd871f012a038a136cb2b006509666a483bd165a3984260888c84ab3d7c4638b34846f2cd4353896b14be150c2ac83e683e73ac47c58f5f166a02241c68ed8838b0bc406b83a51282289440841bd998211bc0458d49077a033459a81b3165a2cec57e8b310b361b746d68ec5165203a46af836708523cb4220842f15f617bc3468f3f1f1622944e58f5f0ac610147588e6100ae180c4808909069a038c0e2819d0976036c6eb811f05f608ac5d78cd50d1e141477681f30f1a0a7c407899b01ee062c3658e690d7a06f20f9c19d1bae3cb479f83bd1d62049442986b715ee33b42608db5108a39a435e8ed104ae1cc45d58a010bf21fec27d8a1f1ae6225c77241c582de140438f892d127602520dec1f304ad038e57e859b0d2e15d4265409591d22f54474825481172cd45948b3b166206f459d809506a62cd404583c50b39022e0d980cd16763ac45948b3115fa10a41348dd7198211bc42f8d5f1ace2eb444586dd175e3b147768f8b01d23984347850501c62294346808a837b2cac1158b770b3902961ac8e88812b033459a8b29080a2cc459d81b315fa10a41348dd70d1a0624271803f01d239844a58095048a1f4c7768b3b08863cb47c581c3114a217c660846f1abe359c5d6888b1e7e39d47af85631d622cd45948ec50dba2ebc34785050116114c1e78b771db2335404487291d16280449380a51336287c31b8ee503161af4768408b97a22cd459481bd16ee022c26541bd97a22cd4594859d0456022c47041b39672222a09fc13f0aa20dea066c0cd1675063e0ab8db4819b301459480cd16562cc459a822b16ee1672066c0cd165a1c7c41e8237166a2cc4541889f00ae063c59c8afb0d1a2cb438f883d0992075456b88a51506227c57e8909085e10a42208443066a06cc3fa81a101b61dfc160845305f60b6442986bb15ee132c0e288e7037215d413641b396722cb441e8a830e3e132444f89cb114a075456b8909085e10a419a850115f61a3402b853d036603bc17b81bd15aa29bc51789b1134a09620dec24f0d2e1e6c06c8594831f0e9c59c8afb0d1a2cd4596871f107a13240ea88a51396230c594842f0882063c1e28a6f136226940de8b2d15060cd438f80ef05ee210c5178ad504b106f646e80db0a06294a0c7ca83085e0cd456b8b3515fa1c7c41e84cb0aea147412788230f361c3c17b864112d626344c089890302063c4b687bd06321a2c56681bd10a61652136c2f70efa22c212cc79b0a8e0b02077cb2d107a03bc40d82e50ca106ce596871f107a132456b868d1506227c16a82590eba0bc4418863910ba0bda066cb2916622cd402b84410886033411b8b3904da272c45288c303661a344e588c311ba2682066cb2b0456255c3b1859c811710bc59c85750a5214742b786970f061904066896b05b2263404581b884db2ca42218b35080a26a4231835f070d09a6014876684ab03640664237967610d2105c007111507d65968d4910c61f920f9c43b052507c6003888a83db2cf456e8a9a83c7142475c41d19ace1cfa0e2cb3914be1c745fa86a70b2e0bc447482f9045106e602b816f03c506de79f8b390c2e14445ca41b3867e140448a4007800e19fc05141b180ae07d429e41ab844e00920c5cdad0bce2cc20bcc48b0ae216fa0abc4c1114e2e420a4ccd502822cac47c89e70237198c36e88e310be352426086c681131b743358baf0671018e0d784cc80bf11ac59d4007800e2bf459e400796022cec003867f135a082c3168b39107e229414e814911fa23c44658afb15ee275c56b8b37159e0224031838900be113c08785c10e9a062c34c87830e3e2cc43de811b038e1aaa044c1f9107e04944eb8b370b2a10bc0bc8b2d1662) (ReplayFast.packedGroup 6 0x3cb46d68b3115f6335479f8f5f0e3e3e2c3cd82f10b2a2bdc32d872305b2214c067816f1656214c16c872305fa2bf459e89d71e5a0a4c6a4807b19820ef44908f3f1ebe1c7c41e8f8b0ac639841e283c308a6036c01a80d515fa2cf4595885305b21c8c4eb8f2d0526352466083bd12423cfc7af8f8b0ac6398445289cb067e243457b8afb0a6212e412382ed09e503560f483c10a62193c3be8246819f033c38f88a5139639d4776833f121a035453e82990c9d03567308adb1e5a3cfc7c58b3d0ac60c8437081051cd21f9c12c83290ae2132a067c0cf034203545988f5f0ac629f42208229048d03562d08f2d16622bf47c58b3d0ac6398422084bb04520dfc18c88d9048d033e32d816f0e4639d47308adb0ca61a3c6af8b3d13ae3cb47af88a513963e2c2b18eed03d20f04327816503f623ec44d87eb04b22b3c2dd85d304a501ee149871f107a033c59583350612081c3c383390526033c1848b311e7e272c57e8b3d01aa0d4c50e845308c603fc03d809d1056129207fcafd167a114c5f18f2d16560cd418482070f0e1c7c41e8f8b1cc2375c193879b05e2165432d82d9051103565988afd167a197c57e8b3d107a1c7c1498b31019e2cac10380ff066a1e1c4eb8f2d0cfe3cfc7c58e611bae03540d0819f0efe0b6419382f10cb60a2206ac29315fa2cf433f80d50f1a1e3c5818297064e2b5a06ac293019e2bf459e89d716561c7c4e58207064e1e6c06a83c1085e22fc595867f107a081c20282f10f36196c39185950c9e05940b782d906da15640f48005088a2bcc0fd833d06c6031219ccb35159e18b44d6806116ea11543de879b0cb61c8c57785d1160d0c26595867f0f1a1e3c5818433104a0d02144cb2b066a0bc439187871a9233540a089cb14622cc44908f5f114a158c2208229048e296453e8a890ade0ce2123cec515ee2bec59889cb1cea3bb40bc838b02f60ca45d88eb1011103fe59583350f0e19fc4e583c50786036c07f82d5044e0a2459583350f0e19fc45289cb067e1f3c486837516061e6c32d8723048d0a261e085290672232c219882b068103fe5958afb139628c433f88a50f0e03fc4e58b2b0cfe229419f87cf121a0dd4581879b0cb61c8c2ca82d9048d03fe1e085310a520a241ba88cb1512244c2198af70d42097c3e88449061203fa144c79b05e228fc2ca865b0d3a0b6414443418d42112219cc79b05e228fc32d869d05110cd63a388cd0afd0c2616e815e851316fc199424782de2cac298852902f2091c07f40d59656081c14988a5067e0354144878681ab2cac1038293139628c433f871f107a229419f87cf121a0dd4581879b0cb61c8c2ca8af709720c2453e832101aa0db2184c5a102ca0c244e64327880a01843e6808e81ab174406a432192460b745db4309924e0db2067cb311a92248479f8f5f1cea2bf47c58b3d0ac639847768309166a3abc567862d135a1804067866712fa184c4eb8f2d10ae1de45568dd71d8a02245d68d5f1acd0c265988afd167a00ca172c1730ca10b8649083bd0dba2ebc73a8cd71656141c2bc870309660714044818b02420d02004c56d00110b464868bf912210abe3c180c48327013c0c942978e8e2742149c00702310a0e336886c85032cac4488cd709aa1cca13fc7b90875096e02b849084473abc1118bb1011107c60f88118841308ac202846304b60bba0abcaa1041104162378d67020a18dc0ab88d484fb2cdc5678af10f061e22136c12109f50956178879b13a108e64ad842e81c7218c3bd80e2846f1a542e586a883e733b437b8cea838b0e140e185050471070e73a83db027d06f602189cc837339ac73e854083671c4436f41b19b8609f46e040238046008455a4155825e04cc5d8414f827604f45d840198032006c55a41479cd21b2c13f8094827f305438886bc8233003c57e8b3c801f003c1098b30820b1efc1de40e98782145c217833481c729e419140cd96762ddc2ce40b18c7a18742f440958a0a1af43958a010c65022e09c812f0c2d003e04a85ed012a05540a7800f16522cac05880e3198211bc594863519ae1cfc2bc8b2b012a05546b9812f02662ec400780cd01d239842058dd716763d7c0458b771cea28dc3908d5f09aa2e445858baf15b61fac598818b1cd239f45d586a9020a08ac7578eb91da63bb43988ec510f62bf47c58878820b2cec2ce40e3965a20f44818b3b028e1d145bb806105e20bec2ce40b1967228da04ac00f167602540308b31016217bc56b842f086a22943608b710e2e1e0c22282f70e4601645fa869f0eba1fd419f88fd15122b5459681b10b4a11b4404866481632cc40078095019a017c0308e751ebe2cec59480e91cc2330423780571656335c31a889116ee0b7c39f8ec50c022bf47c580b1165a352441e871f102e046c3478adb086a10a422084430066167479689571d5e0bec08c85050f361ca409f86b3055e2ad460a8ed11dca10643fd8eed143d02c604a8afd1f160334007805f0c023b146608b2908de18d466b873f16622cac16f8b3b1cea158c7af8e6100ae06241348a371bae3cfc2148441088600cc79689571d5e04643068ab51dda022202fcb3b069a017a04acb3b167210d2007c00f166a2ca45988b3b0bda2cac019408b9676053c0aa81c30a020d34596883d0e3e227c48187f5078100b600f889a801f))) (q (q (ReplayFast.packedGroup 6 0x118c217842900f60b7c01989570f862cd45678061028a178c41688b315ae01f407c85b70ebe1bec1be407b914a272c3c6878f1606244c38f8afd167a2cac346807b16561a343c6878f16061c7c4e5806116ea20b441280f90f3e1d7c2dd407b966a1014229807b0e8e03e43af810880f72bf459e832715ad016e598806b09c600fc42f82931e7e3d7c38f883d114a272c57e8f8b167a158c730805b00d600fc0c48293107a22944e58afd167a018403d84e303120a4c38f88a513962bf459e88cf119a275c3e9842f088a24340448b7705be02d2044c061159e138c38f883d13962cac3468afb16ea2fd418980d510a60c7418c894b0352264c498817f080d01ee3e78913121607942f1855d143a26a4545874904be26ac1a8835308c608a417d82690f36165403d8957087d01ee16c842f13962bf459e8b2b10a603fc194817880b72cd4202807b0f9e244c48581e5143a26a4545835106a6118c21784290066357c114845305f63cb45958cd504d21a343318d67175a016c595868d1bae3354331883d0e8a196c391841105b21fdc123405b82621d1c07c84110ebe2bdc3fb80891256035402d837c82632bf459e832705e104263d886fb070d022639a845880f7138c01f8189052622944e58afd167a233c4eb87d3085e27344a58033121a24ac5b2892f06322cac186868d019e1bc4189864717ea2c0a035cafd167a022459882591a9201ec6608293114a272c084878d0f1e2c0c4858d5f06ce2a2c57e8b3d01122cc448983bd124215e44098dad1e7e3d7c7c585631cc2194c7768acf0c0201840a285f3105a2b5c57b8ad904be01ac09b8eaf02622e4443188ab13f61ea427481e8826336d40988f2d13ad096659a803283d32b542e74137967a00ca084c07b0212335c0448cc11e7e2cc46a48afd012a2cd4757860115fa2cf47c585631dda04dc79683a6826f0ef444884c11b5a36d4490857916163d7c730865302621de46eb4131975e211476281c4816b232c217859d05f62c0c3cd865b02de02d2084c089052622944e58afd02621d1c466891303ca04dc57d868d107a22944e58afd167a169457b825f02121de42084137966a0254598413181122ddc38f8afd167a04c45988afd167a02240194131966a018449a8b750f0e1e6c32d8b3102de0b7c05a410990a61afc16e8bd2816b11042ce82290136020c13385290b45025659e80328113022456c842f05262cac34680890f1e1e34581883d00f622944e5891303ca02543a380f900820be457e8b3d143a330479f871f016a2cac34689cb114a1e3c3c68b031abe244c66a8f5f0e3e2bf47c58b3d0ac63bb42298be3026e042456785a51356253439a86ac82133cb42028e610ca635241de89210af2204c5d7868f1b5a2cc473a8eb10a0a09643d8808f0b860c444cd40b5966a2b3c2d288b31356097c41287350b7210a454a8b310cae1ab43ad831912720cec1bf8571075e19b405a8462812b1e3c3c68b0316561a343c38ad7053e018441685a515ee209412f89bf0892065c4e089c302e2106c25e859112660dec3368903026208c437e408996622bf459e865f01120a4c4678b2b1abe0d4c1a8868d00f6330441e8e610ca6375c084874701f216541d38b2b114a272c0f28af71cc235241de89210d1a335460d8afd167a2cc41148913026e1cd42178b2b15f6214c57b8b4915920b74796838b05b215e44098baf1e7e3d7c38f883d15fa3e2c59e85631dda03fc32b875b1ae63b14123818b101a07143de8307012a3aba084cb2b0d1a022457e8b3d1396233c50e846305f604243cd80610f9a22cc1c3410981122bf459e89cb114a0a4c4678a1d08c60bec3c38dd716560d4c59883510452079457d807b19821c7c41e859505b2214c57b810915ee2cac42982d905f61e1c7308d49077a248434688a5139607944898f3f1ebe2bf47c58b3d0ac6114c5f18f2d026e0c9c07f82f10e46091a084cb3500c22dd419481790cb502564a48eb081130a4c595868d1662335403d8cc11a923cfc7af883d114a272c57e8f8b167a3bb44eb809515fa2cf44eb829316562cc420280890212041c0868747119a1a14020865f1396229446681e512261d1c595868d15f61c7c41e859515ee214c09b8b490e6a2b240f4842e81132cc457e8b3d0cbe022204acb351d5e018449a879b012a233448981e50b4a2bdc12f826515f622944e5885305ba0ca44b842658cbe104204ac79b0c022b3c7968dad16620ef438f85631cc2194c5ba87870cb61c8c13d8d5f0dc2306c08d868f012a197c6eb4095877a13046da8e751cc2211473480951cfa17f20f4c67706321f541bf413784be17ca07fc2dd1151035659582650b8a190419940cf9656214c39a82dd0d4d022657e8b3d13ae3cb46a4807b19820ef4490857905262cac4098dad1662335479f8f5f139639d47c585631cc2194c7768dd7175e357c34780cf145e24d43238eb10666141412c8ceb13e604dc3738aad1d8a0eec04440cf9a9233546af8e610ca601ec66083bd124215e414988131bae2ebc347840515fa2cf44eb8f2d1b5a2cc479f8f5f114a272c73a8f8b0ac63bb4067800100c2232c3e683271d62244c1e28505143a0bbc12c803513e627dc14140cf8f0e39843298d4900f633041de89210af20a4c59588131bae2ebc347883d1abe101457e8b3d13ae) (ReplayFast.packedGroup 6 0x306c57e8b3d085e09740f88af716562bec4e78eed0b2a0b644298085112e02d417c8053098e02ac164855d04021df417980ff05fe098c17b83330c8e0a7a05acf2d16023d7c0188eb1166a3e2c7308ec50e5228043fd8a1f1dca3b4435e818b11c203dc2ba8a06814b2cac34680290202089c415831f0329025e595868d165a00c459a84050e3e20f41a68afd167a1d143c685190b42193c0b28225010a1bc4208809d005204041138194810b05bc1a6850105b2036407e839b07320e440fd886d051e0c6417f82ae80f701e402d8501160210bc57e8b3d03e22bdc5958afb0d1a273c47f807b119a232c56b805b11fe2cb403c8b01085e2bf459e81f115ee2cac57d88a516621a344e7883d1f163bb43a2851900b2025c4158dd704ba14047af8b2b165a00c47588b3505b2214c06c8053099e021204bcb2b139e18c4208815d05aa089c54f407b96060bec51786470b3a18c43038053072a03642cb40799abe12ec03d805b15fa2cf45968b0105262bdc5958afb0062067c34689cf107a3e2c2b18eed0f1a016409282d910a601e425d407b9a92335460d805b069a2bf459e8b2d1602275c796829315ee3d7c5958afb012e00c47588e610ca606746eb8141124215e44098baf0d1e14146d68b31033e068434689cf0e3e20f479f86031f16158c776842f0b3a01ec5968d7110c622ac0e5807880f7062c0528b2b15f61a344e78cd500f628c42c485e080f70bec59a840500f60c641c340a59cd21af42fc835c80f722944e786af0afe06b46608a8909f6118433b40799a92335460d834d13ae3cb47af8eb11cc2194c0ce8dd7028224842bc8813175e1a3c2828dad16620664596819f03422cd4202871f1e7e180c08f8441045201ec7628e690d7a095c03c8bab025e0bfc09d89f70bf20db419185e0812f068402d8b2d00622cd457e8b3d0332114c0ce8dd71656067c4e78cd51a923bb457d88cd1196240456b812515ee357c16c88531836025c59e8b0113ae3d7c59680311d622cd47c589ef0a320164042409796060bec2ce407b9662062c03d8d71003a0c8c0e48089812e0fb2042ce610ca6352466a8141124215e44098baf0d1e14145988b2d0e3e20f4220859d04520214762817902f601e435e818b0ab235cc523877d1ae101e67968b2d1da21cc450087fb036e287c0b28ee514fa0e2a02dcafd00b628dc59e405b81122cd402d8b2d09c600fc0c48afd167a2cc403c8b770eca082203cc05b1a96248466a81410af2204c59880a51e7e022459a84051d622cb4271803f0312217c45289cb1cea2bf47c58b3d0ac639843298eed16022bdc7af81f1016a1f3c2668a1d1abe0d441a984291836114c1148f2d11c609a43478dd70a0a062c73486bd1cfa095c12881bf11c22eac2b68078816b2cac34684e3031222944e588cf160609143e9842f0c8e2434378892f1256033a052c05b065e02245968d4b13962bf459e8eed17c22c0457b8f5f03e20bf459a8b3d166202d4490857910262cc46af82fd1e7e2cd42028eb1007e062442f8e751f162cf42b18e610ca6335460d88e30d1e1414066835106a6118c21482291e5a09a46eb818b1cd21af473e8257070e02945d540cd93de138c45282450fa62d945fa890d01aa24bc067831281132bf459e843516623cfc300805b165a2bf47c58b3d0ac63bb45f08b011ebe02245958ae516ee375c0198eaf01ea2bf459e805b165a2cc40448b2b00663abc5728dd71a96335c0a08b011ebe2f8479f8601159e39d47c585631dda03e414e8cc1019903d61dc829d1982033606684291e5903367308d4b165a217c76282e081133d7c5808be11b5a2cc479f80610c02016c6a58921165a217c57e8f8b167a158c73086531dda1d8407a8eaf02122cc407a805b165a2bf459e8b0117c22b3c01f89cb1cea3e2c197808915ca03346eb80b901f20a74459843e8113016c6a58921065e15e44098d5f0e2e27bc59880f51d5e2cb40c48afd167a2c040f88f5f15ee2f846d68f3f0c022b3c271803f10be22944e58e751f16158c73086531dda335460d88e30d1e04c438b89ef15ee2c045f08acf165a138c0c488a513962bf459e88cf1332275c4d487d3081a18544868bf50c560c6404441318aba0a7445989131216268c66087350fa61104214844506a63cb43568229063209a44368dd7075e062c4cd814682132dd458182f9053a357c1978cc10af2204c220842906ce08a47968b9111c609a46da8dd7108a3b140e240f993de3d7c79f86011a96248459684e30312158c7308eed119e26644eb89a90fa63cb430a8bf506323b1411140f58ec2016c596818915fa2cf458081f115ee2f840308acf09c600fc45289cb080a03d402d8b2d15fa2cf417e80b50e2e27bc202805b165a2bf459e8b0103e22bdc5f08acf114a272c07c871713de2bdc5808be1159e138c0c488a513962bf459e88cf1332275c3e487d3063224345fa83bf011103e62ae89131346253439a84290d5903d65ba8b0305f2157448984291346253449f8a1d026e10bc220857108a61cd411486ad0a7e0f7432e886c816b2ddc10440898d5a171439a405b95fa2cf42c6805a80fb05541dd407b966a1014229815280b72bf402d859a80d7218c07a405b8e3e22944e58afd167a0a4c0358189007e138c02d878d0f1e2c0c59887cf122628744d4835106a6)) (q (ReplayFast.packedGroup 6 0x367c6da8aaf03610996185810882bb00640ae4225846e020608c817b044e020441a421f843e08920b1ccbf16522cac66a816284c732fc3a78b2882bb2dcc6cb85df003a057212fcb5105ed096633f829c827f39d45d78adb027e2abc0d8425792be1da420441b983723ae212ac00306d9065e50f8f2f0e56246420c8196844b3d3c24c844704f20da20dfc9eb115d058e47c843082bb18243a5843a826f246409b8bb51e5a09140b141379e6604dc12a81bf02b907ce2788e60824f049c0f983ba82a7287c2268919176a089439e84c302023cb424381bf02a505c60b88466837f3d5c2b181be836739d40d9843084ab04c439e85631e8109462f284ec848f1b4c4624245898627fa0cbcf2f166e3ccc09b886b0bb203f40cb8486846324642be89f50dc61b92114c1191d62089c0bd8eb9106a2eac00c83ba844f3b1408c8ecd023e05ea112ca1f089a05145da81011eae054c24342238b62204a0c3c3db030d06b63958eb90359083e07e848684172cec26c820e841303dc19841a983520ef2100c18b04f2038a0fec331142507ee30486db0e6507de068883483e30c345a441e9803e2ad20f0c57512d5061e3f587e70752061a0eac16705c9072e1f58818838b0d241f783f5168d06fe7a08b391eae3d647a78f5110c23d142548752801f0e3c0078b37167610a20dbc9f501c506b65d2817a8353229c198417f83fa000c0bf41a381e203ea028c141114e01420b1c73d02c50576080815c833f07d421d419981fa03ea0cbc3050e7a04c42618f3e824b3ccc09241959cea1c84388868e82ff3b6476d83eb07f60fcc0fb417b9402287c39c8b0502c704047ab815d81f6054e2ec80fc828f1d0c7aa4145884a1cea09bc4251e9104c64dc873a824b26e47a4411f9da63b9a08cced10e5d044638087048213141c381400b80161c0a083c7010e0504067c4874081ff3e2437a40fd9f121b1207ccf8b0e8103d67c586f481e33e2c36240ef95fa2cf2076c42f11090386513828481bb044436440d589b6058a047c08f1669033e0838294819b01ec20e40c38cf60a5a05dc1e1165102d62ca8b3280930d5c02440a5916a2cea04bc4211675025603d84ee810b213c0e1407b877a130203cc0e31289016e0cd825480a301445d640418a0a1caa01ac155175500ce30b876f112d003e57e8b3d006a010402d803307a2003c59589cf15fa2cf45f08af71186121448d873500f100ce57e8b3d16622cec01a8c05166a00ca03ccb3b11be235c21784290189016e57e8b3d146e2ce2007cafd167a2c04007404195fa2cf45808be1165a00d402d89cf012e18fc03d8041104e1e6c0f88a72808301ec01a8b2d107a1c7c2648afd00f22cec0188b31012e18fc56b805b0a022cf45f08a830c9a0594020842f088610a41ad808515fa2c045968b3b00622cd4598809715061c7c1ad883d0f4204640b284c90c7e2b5c4e78b3d06ae0d5422982fb0996208c2ba805905ee19040bd88a512d5021604281a11436014c061853d0822217416c82f701e203b2042cb3b15fa2cf42148b2d15061c7c217835b08862c0441e87a102320594264863f15ae2cc44e78b350b3a114c17d84cb104615d402c82f70c8205ec452896a80f700d457e8b0100f22cb459d8031166a2cc404b863f00b6273c2808b3d107a1c7c54180550dd208ac1aa807b034603743cd853d01d210bc5178085012901ee5968b3b00f200c459a8afd167a2cc411586e906aa015401a8a830e3e20f4326804100f5025e59e8b3b167210d202dcb2d167601e40188b350a022bf459e8b0115f600d4541871f107a2bdc595805516621ba4115835500b618fc052879b034614f4074859d010a02ec02086510efa1ddc3b982f7139618f404b40a5806a2cb441e871f16762bf459e807900622cd45958b3104561ba41aa805515061934020807a812f12d4245405b9672038402d409581de0bda042cb2d0baa1fba03dc4410b3a036c05d405b8456016a03ccafd167a2c0457d8be1006a2cb441e871f15062bdc4e588c300f602140ea88a500f21e6c413864703e229bc24286d111b61944118849b15aa259a042cafd083e2ce203dc035180a2cd457e8b3b16562cc404a4079965a20f438f88a51186272c5808be10f420464489837114dd00d601a8b3a80b72ce421e4035806a2bf459e4035806a2ce451b400f8416003a01ac03515fa2cf4297403580b62bf459e83d1006a016c5968031166a2bf459e8b31006500d602d8b2d00623ac473086531a9233540a089210af2204c57e8b3d166a2cc403c8b0103e2140450e8441014a375c5d7868f0a0a0974796842f069a0f0457b8f5f16562bec6d6868d139e101438f883d1e7e180c7c585631dda357c60d807b012e02143a3882708921bc40cb815d0aba1f2c32380c50d42098c564829f063233044fd818b1cd21af412b8bab0bf213ec4cd8225011e00d4267408580b601e45988afd167a2c040f88b2d0a0228741a683c104ba10bc22080971a9233546af8c1b00f600c459a80a5080a1c7c41e8e610ca61684596883d0e3e14041a68b010782352466a842f04ba2bf459e81f116560504490857910261a340188eb11cc2375c5d7868f0a0a02144128449032e1ec43e540859a9233540a089210af2204c6eb8baf069a2cb40188b35044a20f42808b0107821c7c0b2864f1abe) (ReplayFast.packedGroup 6 0x2cba0eec423032907665d783ff032902565e388a70129071665f83bd06ce2e446da8c15010a048444c41ad878a12320cdc3511651061e59a8b29135a19fc0bdc1610a59054e12f8b3481af2cd4567880681a3066c5dc40bb96522cd4316858301762d0a00dcb3d15fa006a02dcb0300b502ce65f8d4906ce36b46cb8288812f2cc410682d502da025a035ce7500d5025e00283ed11120274247401b96720a1400d8b3b010310dc195402b95621e543c98a611102035a00dc28516662ce45958081165a090c6ec8cbf08de33545948b2b11f201442bc80811a9601ec5858baf005639d42788e6115b62cec1428b2d16662ce47af8eed0212108c0ca8eb10a0a3d045978d5f068e217c59b8f2d128a07cc7348b311b5a13ec00d40819672020459b834681032cbc6ec8cbf19aa2ca459588f900a211bc04b86dd175e00ac73a8b310a7236b459c82851666090c6a4807b1b6a2abc1ed866b032a061c7af8b3b041a27547a082d502da0d1c0ce830904b63cb421782551dda13c429a8e61119623347348081044e08dc762817a81032cf455e884d0e3e18b4040406b80d606ca04bcb39012e2cdc1a34097965e3d7c59d8b310a722ccc1068b2916560a1459c82d502da0d1c0ce830904b63cb477684f11cc23ac46ec8cbf08de33545948b2b11f201442bc810909660a141738d4900f62c2c5d7868f0a0a00ac4ea8e751e822ce46d682551d8a36d4557832080572ce40158097166d00ae59c8b3300562cec1978b308057054c59e828516662ce459d834d116e2cb45958b290ce626b451d8abd0c02352465f89e71bb211bc1de86dd175e19ac27b8439012e3d7c5988f41165e2954015842f05aa05b40ce86290416014c21b832d115a02941e083490432186c0338aa109c2239422d857308ea11940598201070a2ca433989ad14763bb47968b3107da08fc13c800501a2365c07181d91d5e21a473081f30a0a39ac28781ac82a70a1459c8b3516662cec1a684f708722cc45978a5500560b540b6819d0416014c21b832d115a029410c861b00ce13844728aa108b602cc2b9847508ca15ec068c311038902065e18a6108be214201acd97165e32fc2378d5f0352367c66a82630449006e0ee8ec51d62143c2fc8eb9010200d408f8ecd10c2006c068815286ab27ec4c0803a865f2cbc0b6847884ab3d3c7a88861065e29dc12a43518b9a16ca028c051165d0cae1958b2e832703240c9434996523d3c7a88861117629dc18241f383e61af2195cb3b0656087a0c3ce75030d0d1e59d842084872ca445b89ad04850c162e8830e86072ca442685d713660c12128c88313920c0a0fdc251000a07ea1a0c01f10c6171a0dfc1bf16710cf659e89eb092d0cee65f8b291656335447c84ec84cb357c5978b29165623e413242258b26217c112417b82320c840bd8601106907b659e84d108fe07b20dbc835036e13ea09bcb3d15ba27ac55e850a806b3ac476280351e9e3d444308a97084e0bfc09b432195b63ac473486bd06410ce63108466826f2ec40688bab1d7220d47668a1f089a04da19ac84d0e3e117a199cb330cea19cc3f943318ce621cc28d432f9e9e2a5c2328724864f24644a882ec848f091c59443219cfa00d2119c241046614da123c627048d0c7e0aa8616863b158c59b4313823e287a186c5490ad20cda184c6750ce2200a182cb290c42128a17ec383165909161228f2c85db1bfc543411f97ba047a0eecec5023106ae5c183e703ba0f8a0c2c2b7030a06aa172c02915810b8615b80290c5d0b7659589cf0fc50b665978b4d16610b262808b2e855f10bc1ce41a58882110c0d282979666032c24f4295858e210451a415d82ba2cf459b89d6851310ec147800504a1065e2d58a67032d099665f8cd504c61cca113cb310a7236b46cb8cbf165233544f384ed181a089a0aec15d166e2cec21042279b2e2eac2a08023029e0a220aecb3916520abc5978b3713a619cc0ae8afd135a2ccc59d82850486067426d87d31662144c16382b7165a2db4302840f08d1087e59980cb10ed065e53185aa82bb3ac465f846f1b2e099414a8e6115fa3764259830b165e2ca415788f9050a0a5c66a805110262ebc3478505166e08a473a8adb1b3e0b247af8eed1e7e2ce4797815d1db23b6c4fa898d1d8a2ab424c8b311b5a30540408539173905767588cbf08de365c13282951cc22bf46ec84b306162cbc59482af11f22cd4142829719aa01444098baf0d1e14146cf8b37045239d459d82c91ebe2ccc7768f3f16723cbc5988dad0a72144c1068db5155e0adc73486bd1a9239f44f384ed0876150475c8ba5044e065c10f815d0dfd0b2659b89d6855f2bf45958b2f050a0a5e59d8b3310ee031c14b4295852a13c4594429595fa0a52147cd97166236b429c828e8533013c4ee4293997e0a4a14acb29165e2cac14a8b3a852f2ccc59b88770192182a14ac9b31186272c14289a10cea21da149c22513e6365c65f8d49077a367c596876b052604ec07142519a9232fc59481f504a10a4e6cb8cbf1a920ef46cf8b2d16520894423876a851f07ec21d408996620224179428981ee21a2112cd971a9202541124229850a2bf412e85eb16750896557874a80fb006403e415d8006057201ac225006a08a2142ca2b132905066cb8cd702810a0e6038b3284d305dc24541418282)))) (q (q (q (ReplayFast.packedGroup 6 0x17241ba87d684a727941bb8815081908a60008b3b166e10a2098cf3f081d00061428b3d04522cdc55f801b13d610dc5998add16760d34594833d15f22bd410a87930f5e1eac3d68b3104a6006c1148b37166210dc599833d0f5a1eac3d78b3d0f26085457a8af9050a2b744f58abf07d22cec594813105ae2cb459786e9033a02bc10f851b0cae00042b3836884a72cac5978673139e0e740ce8501165a13341e0838f0faa2d14129856711460dc2114c229165d10de57e8b3c80ef2ca409c8076845308a459e42af845219a41578b2c88432cdc7968861084110ce1aa8b33001e2cba1b1c32b182a20741b184258692047c2124431810a2c3c60a41e38832078a215c58709fa1912213c3551666003c59741458d7a219c41a8b89143e3b340a2441d967613341a9859c882f0e4c6d68e6104461fc40ec813f082d051648c8144882f010441a84248827106476681e38e72104c20e408b9cc2078c08f8ecd143e113439c80f9011603ea0a2c44d176a051420b44259402287c210c739083b2c1420bc0f9082d106e4e5855c86430c8427580fa882f0cbc07880fb850a03ea07acc1517120d2408f80f4854b180c5c4425384a60a94511430d861a2cf2208c42916750c7e41a831f06ad103e56d8867080d10362e88482880f3b1445c83570692101a1aac355165d0e8632383a087f72cf459d8428834704743378312811703c41978bb51232022c0d14151967622e41ab815087c73b141cd4351967a156410d8a4c86272cec59c8f3f0ac60d4211bc81d06c60d2411b40cf819e0e8211bc31307f5050e45c8143046d0e6e34783e284b7096c45c839a88172e240a1836288130e8c6604407943e0fee59d8a0101fd0d565988b3b001e163c1068a92805b33546a48c1b03ea00b2174c81d046d04361748354805b33545958609005a043219ec33d167907f66a48921165a20d41ab8ed91db627d4433898d01c607f2104cd4912422cb40e18c15155e008c0a782090fe10cf655f833c87eb1a2400d42199bb22aba0c8c20d1676064410c813087e70adc0c886eb05cd05b61a483f282af2cc459d801b02da11dc0ab43f394022e2418980fe87df006c59e805d157e285419e8793103d0fa659e87950c910f8e08e86bd07350f3e1b1881d079d0ce659685d10fdd0756594884d1396006c45285d102ca07543288745122605ac19c8b0287bb1c843478023029e03dc47143d79cea06e45c683cf823e05461a48350813f272c00d88a51652027c0a8862116050f0e2b180fe877f006c59e802b80ba2b0c015833c83db2cd459e801b165217ec02e88cb14c207b21a0c71f16761112098cb33056e064451a40ff960a04c407f431d9cea0f6c1c142af965219cc59b8b3b157a26b451d858f055e18a45b6427f8046053c148827e841f335c6af8cbf1a920d9c5968341165d066615480c70192182a092c1250331066e59489ad033503fe19780ff041d06661da81991e7e130c18e43b9967610aa0ccc14503310ed65da873d020203ec07e8245865e0ccc1228858833304041978198828f3d4c122814687672cec27181890fa50ebe59488410ba20f5c2a6879a874f241c48089a0873b0b54173802912390abe00d8b371676067405782ae82272cdc567801b022610bc1ce439b906a0d421cccb05065d0e3e59485d1071d0e5e3e8834481eb280450f80f4848b0914797400b80160e560d485b081eb2c1409880f487230e7c4328a18871f1b54233438d8aae0e2e42286cf0ca90a46011801905210896762822486af20d408f860106ad0896112811f1d9a112a0b8c0bf0dca00743bd83bb0e5901de097852280df01bc03b827082cf19fc31085e8820b36b40828b3082a30544486816702e10a964218838845f2ccc11780c705490dbe65f8d5f03522ca404a836f0aad066e33e819a83f7357c65f8d4906ce07ec59743899cea32fc23783bd0af206543908baf024201ea1c1ce7504b6097c1bec71110cd0d6673a8b8d06b10dee23780510af2090c453807a86ef2cdc38f8b29109a006c32b87cb0f0617441a2437590161f421b8cb29109a13442de836994720bc2145c289023a1af476c8edb13ea0a2c0c54363903a078a1a0cdad166232fc0d48b2903160d0408241b5965219cc0da42558c020952089cb29135a044c3af85b284db32fc0dc826d171106e673a81b8846320345338664834739d411841438046053c0a140f5865e03d40d1401b80362ce459d843486bb2ca44268b6c86b322e4388823686af3ac45c4403d8af60eb401e418f80a2063a1a8ca1f089a1ce407c82eb090d0d2676282e080f311bc0288579021201ec3848baf0d1e04741448ed91db627d435e898d00f10bae582832f01e10ba64bf89fa858b10042c08e6b072d094617582e904a101c620182c500e106a623781a9165d0746597866303a10cce7ac878a81ff3d5c07f40f59eae03d2197cf570f150cb679a8f44865739ac34840f99ebe03e2080cf5f02010c867af86ec82331fac08c42e18bb60462144c5050231097e3f5872884b7176c39442558bb61caa03dc07b1615090e5c88b0a846f142435442278a123aea112cbab1d75025e04b8b2e8433083417041f383e60892100c2011661046e028811a822719fc199410d8e662cba06ec11301b9033e08680ce83e701442a2409580a2357c31b8545012a) (ReplayFast.packedGroup 6 0x3a479f89d7166e158c79686031b5a083c1b1884309f62b546b989fb0ea2015203cc0c516660a140008b2f13ae2cdc0048b2d167601e427282c115fa03a479f8cbf08de35241de85790212375c2498e61096604bc09c86170216006c2b1805f1d623cb46af836715f62bdc4098baf0d1e3b14776811d14021ce407c80fb01e20cbc5828a1f106a1af4107818b0c8235c445588c10a19046e59a805f165d01564d3817c806704ec09c8b290b563062004cb3102162cec03c84e5165e000459681591652213416f800902ca0ce43fa834e8013000414280c516662bf459780e91e7e042c0048055167601e426c84e100be3ac44eb8f2d166e32fc6a48d5f06ce140457d8af71bae2cb47628eed00661fd441687450e8e10bc29e80cf02fe39840bd403380363cfc59d84e50ac6000459681591bae2ccc59482fd05823984019811a82f732fc2378d49077a15e408484b30036158c6af8367165a2ca44098baf0d1e0474500873901f203ec078832f160a287c41a86bd041e062c103803b16060a7a08dccbf08de35241de8579021212cc59d8ec5042613842728b2d1652204c5d7868f023a280439c80f901f603c41978b05143e20d435e818b1ae2038c0f7826b0b521e4415040cf965a006c18180ce82172cbc0628b3317c22bf45948b2b139e2cc4074810b000e01da085ccbf1a92357c1b38b2f16522cac47c8cd506f611bc1de8579021203146eb8baf08462cec03c84e500360a1400089d7166e158c599805f1d623cb4596815915f62bdc5f08afd109a180c0748f3f000e36b408581050f060e1408d8827105a1d142178449040e033c3ea86d91cc22b244fd84fb1dda0d8a08dcb3b018a2ccc57e8b29165a21345f0800102b201e42728b2f050a03a4003810b1d8a32fc6a48d5f06ce2cac47c8cd506f611bc1de85790212375c5d78423020a0e1400d89d7166e3cfc2b1805f1d623cb457d8af705fa0b0473080330d7a0a2c41a84190e7203e407d80f1065e2c147768a1e82172ca4099813502ca209c2d640e99676166a066c135060901e60628b33165e2ca414280011612001c57d8af717c22bf46eb807901d22cc4597800116760d342808b290c4e2cb44eb8b370ffa0bf44268b3b069a2cbc28084cd0882036c04d82df05fe06845d08e6116123cfc65f846f1a920ef42bc8b29102609dc5d78451019a2734369863a819b32fc6a48d5f06ce2cec59781a10ab2017c4d7845301b6021c3e08ec51d620ef42378579021212cc347828b1b5a14e4776801b13ae2cdc2b18f2d165a180c5948cd7041e03341b18edb024e10ec4c5810d0d9503a659589cf00ed01e60628b3317c22bdc57d8001165a2cec0ac8285165e275c59b8501069a1ff457e84cd034223842ba855900be26bc229844101b6021c3e0810b1d8a2ca417e8e6116123cfc00d85631d623cb465f8d491abe0d9c6eb860300f22cc459d834d165e140426680010882036c04d82df1dda0684599805f1d8a2e844eb8b3716522cb43fe82fd1d623cb465f8d491abe0d9c0ac8dd708de0ef42bc884d10262ebc7308cbf08de35241de8579021212cc3478b3b069a14042668b2d051609dc5008473143e03a441a86bd031608046b881c904e101e65958cd511f2046c0828b311b5a3bb435e8cbf08de35241de8579021212cc3478b2d00f228041b1847309f6287c6b9816b806620d2085cb29165a213400d85d102ca240c53e816b0eea21fc23383450f761ed44d387d1060e152a074cb2d16760d344fa803308a206f435940cd9d8a017c7588eed0d7a0a1a062cb29165a213414280011676006c10d842f04522cbc214819d066202bc0bd8b3b00020a141a68b2f0882067428084cd08523cb45968229015e086c5948331135e357c129871f0036158c4268d4906962cac66a88f9018a17d40b2877b06ba39844188b311b5a3ac406640c5966232fc6a48d5f06ce2cbc5948b2d109a094c59d834d050a00044d7819d0a021334220834b165623e466a837b139e222c79f84291e5a08a4057821b0662006c2b1842f08de0ef42bc81090a720b5476280c50aea2b545718bf711c236b40a48eed05f2014c0c784230a7a26dc0b780e905ba19043eb82470e1a20ac4b789b51cc23ac408680cc818b2cec5978b29165a21341a68285000226bc0ce8501099a11041a58b2b0036031432083a4818b2cec1298b2f05aa35246af8b29165a21341a68285000226bc0ce8501099a11041a58b2b11f2335444584291e5a08a4057821b06621c7c00d8563085e1e0c13e87d5018a3ac45668ac90f76042c17b803b0432175c730824116562cb4594883110562bec16080070bba1122120c0cd1b5908665968b290ca2119c25887710a760b3c441417b966a18b456789ad025a05ea074c4cd1e5a1c7c59d801b16521e0c13e87d5018a3ac43d887b7040e1b5c00d85631676185c17b80e910fa3984178839b0f2e0862066ccbf06ce0dec29c80cd12be105435e868708de0ef42bc810908461a3c59d888b1e7e376427d8eed079d042e00d8005113a09040af896b021602741fc434b96762cbc00082850196087c418890f00860d2c0d68b3086d32cec2144253965a08a438f842f0002086c594884d050a2cec1a6801b15562acc57e8af915ea2cbc21489af033a140419880af099a11044cb821f14b62cac129801b1652)) (q (ReplayFast.packedGroup 6 0x62c22d8130810b2cec2148b3100de00cc59789cb010a2ca44d685af0c5a2cb442681610fba398437c8d5f016e006c452897b02ee128205bcb2d166e0d040008e751bb232fc2378d49077a1b745d78adb0af20424259836707ba36b459d84430c0205640ce801b114a1e0c01d818b016e2b744f58a9500c502de0008e7510ce3cb459b8dd9167602dc7628b7d1dda0e0c0a1883501d103562cb856f14c9021659880d500de2cbc0198cbf1a92357c1de8b3b033a110c7768b29027204ec2f2812f0c2e222c7588f2d166e376465f846f0af204240008e7500361b745d78ec5133a077408e80b70626335441a810501090356598806f165e00cc6af8b3b169a3bb411f82d51d62272c00d80d5096e02741e540d59676110c4458dd9033a02dc7628cbf08de35241de857902121b740008baf03ba36b479f801b166e158c7968b2d1cea2cec5948b2b19aa23e408281c307b60a241eb81b7062502de14b844080670a140d38b3b085201bc5978b2d01c22cc4037821b00522cec597819d13962ca4596801b166e2b14158823f02b222940198b2900de2cec596801b0002222c0038159033a21344e588a50ba2075426f80b7119e2124168809f02e61d1448140b796522cb42e8813502662cec0ce801b114a12143e78173083a240c0d68829163100ce3c18033135a178c56785af02ca15d42b8806312860352019c0011cea32fc6a483bd165a2cdc0198e6108de1b746af83670af2042438483dd1d6201bc00d8afd1d8a086c0148b3b165e0674594888b158a0ac411f824b05760acc7968783028a233c1058eed02ca15a42b683b7168e0e4408e8313106a305456d814911c6038c0918099016d0386594801b109a272c07086f912f609a2070c01b166e04bc09c821b00522cec0ce89cb158a0ac411f88a501c205942ba884281c3006c59480011116001c4e588a5121603840a24165919a232c56b801b165209bc4fc816f013a1d740b382f0828b2cec10d8029033a2ca400d8b371116001c56282b108862bf42ac823f0496213445280c3028a2cec0ce89cb00362294594888b000e1f3c10d8029158a0ac411f83c50a52114c4158463083a27e4418890f013a010c14c84a4828b0cdc3e0857502be09c404e8167054625ac3cd8ad705e201642a140f59762185c0a2407b967610a2037c285165a2cbc5998b29109a272c00d88a51676069c0ac806f0c5a066c4d686f91126275c59b8acf0682018456b8b31066a1ef41098183043a1e0c17b81d7038e08c43ae80d1013a27e42b886ab128625d45458a8903e101be0378b3b085101be5988b33166e00cc730801b15fa158c79681651d62375c65f846f1a920ef42bc80011cea2cec594806f19ae166c7628f3f01ea04e409782ff0276185c2f2807b175e2b6c0d240f596662cdc57e806f0066398479681651bae000459d82130b363cfc7628d49197e11bc1de8579021212cc66b83890036158c7588d5f06ce2cbc5968e75165236b436e820f175e0f6c04288670516063c265857501ea297c52e8bb10bca0c7c01d8b8909f63b345b9811a81eb2cec109859b1e7e2cbc16f801b114a06bc0af817b013609c47768279155a03d20d3cafd167906966a48cbf08de0ef42bc81091cc212cc66b8389023a357c1b38e751b5a083c35c8867106a078c766826d03d22e220bdc441165e167406d85f080df375c65f846f1a920ef42bc810916662cdc0198e610966006c57e85631e5a3ac46af8367165a000473a8b3b0b363b1479f806f027204bc30b8dad0dba0f745d7828b15b61ae441a84190e7203e407d80f1065e2c147768a1e80df2ccc5968b3b02b22cdc5978b2915fa166c00381a500362ccc59b8afd00022cb465f8d49077a375c5978d5f06ce3ac40b28f2d0ac600cc73082131676166c79f8e7508de15e408484b30dba0f745d78adb031e000473a8b33166e00cc7308dd7197e11bc6a483bd0dba2ebc56d8b2d0af204242598d5f06ce0f7459d842f00362bf4109859b1e7e1564597816505be158c7968eb1114a132c2ba856f02be2a2405a895b063201bc0718aad03163bb40bd41a58036000457d8b29165a213452f8a5914ba296c3c185d1071e075418787b51502269c3e8854b034d063e73a85291dda09ac0718aad031605ee4338078816b2ccc57d8b29109a2b3456487bb0f621edc441847b08ce269c5a48853034e1d4405a416582ca2cec2144165997e11bc6a483bd0af2042466a8b29165623e403d80011bae2ebc0ee8b33165e033c7588d5f165a39d459d801b166e3cb42b18afd006639845988dad020a1a1c35e88670692166c7628f3f029e047c766811b03c627d4071870a829f000473a88671a922cb45c4840b0046053c07b8b7c823710640f1873913ea03e455680fb044a0baa085cb330b160692074c59b0625033e09d812f02722ca433f82dd03f203165948b2b139e0db203ccc151712109202ac835082500ce5968b2905fa1d1406740099656273c5948a310cfe006c52f8a5d0f0616b42d585d110b60e5a000c00900020f445974009850a0314599811b16622cb40628b330012124c7308b2f02160a1402f8eb115f62bdc5f08afd1bae2ca4074800700f2209c4e58033197e11bc6a483bd0af204242598d5f06ce2cbc59481390276179466b837b175e1a3c0008b2d109a3bb400d88a51396) (ReplayFast.packedGroup 6 0xf6c762859b073a3524596806f0a72076477689d71e5a028c6d680b31cc201ac5c68359044e0b8408f8312811739d41ed858b0b362ce42b185591d8a3cfc15d821b1dda14fc186856d076e0e4412f81510626219c41a8e6103860a34758405996623b14415882f10622cac4e980290d1a357c0078d9719aa198c18588130212086c59d858b1cea3bb429c8ac1073a166c15c8b2d1a922ce479f8b29197e098c1b7809f0ac623e41d182050fc607746d68e6104ca2b6c5f38867011622942b18ec51656274c77683fb1e5a05447458bb111de23c402c8a7303b5022e12c8eb101ae0a2404580f510c60982012c19d004a239206bc6bd182a0a445f340d1966e04b4164892c819f2ca424e8b3b085210bc10d807b003622944ea870d16620b54184851516da1e0c17a80cd009603b40ef812d02f229f4540832910a6147a066c8cf067e23bc1e08952818704bc02a40bb826600aa05bc2e9046d02d660a86b1161e0df2058c81303b1003e0078000813f257c3a54093869a070a03dc00102b901de1968333028e0c82007c355001e2cca02dcb3511a60de415e4055966a2ca44d6800102ba04e409d815280970004598821302ba006c3c182f70bee0352019c00102ba006c59486990a5a0bdc2e28925100900ae0668b28801332fc23780011b2e0c2c14d8107175e108c59885391b5a33545948b2b11f201443f88aaf070a3b146a4833b08760cac2188289165a006c0ae8563140211cc50f811f106a06e476c8edb13ea180c4c680e3058a01e2003cb2b13aa01da000c00100662cba000c009166a2cec0008b3d077e0a1457e8b3716662cc459782d5033a07b40cc8b2a800300ac4458b3b165e0004599819d0b1a001c36182d51661001e0008009166a2ca431689ad0b3225ec4e5858d0b5e006c596884d02c21e0c5988009165e2cec599819d04362cd45678b4d05aa08fc003842e8057275c59b40078036229459d87d510920352000c009166a2ca431689ad0b3225ec56780d706362cbc4e5858d0b5e006c452883f030e058438e8a5f13ae2cc40158213033602ec08987bd08be071c3ae8001158a034404e896504e2057a000cb2900122cd44d68b2f063600ac4eb8f2d1bae149c0008e75165200243f08e61197e357c0d48b35159e18b41118baf15b6002c0ee8d49135a02ec2cc897b12ee00ec6d68b310362006c57e8563165e18047578f3f000e012c1038b2b19ae083c0e288671d8a010413680548097002459a8acf165220fc316818701ae26b400d879b00b602ec02c402b965a024c4d44009801200cc5974009850a00ac59d8b2f00f600ac59d8b2f0012027c15b804b04362394598409f95fa2cca004cb2f00562cec00482b70436012c4728b3080130024598407b834e2ccc15b8b4d1661012e01581851661002600d8001165e2ccc5948b3b042601ec59b883f0056062427188a50012043c17d80b102ce191c20e8b2b067e0b7c04f80ed0f0610bc05a4009997e357c005846f03521b740008dd7175e077400d8b2f16662ca459d82130b36001c762807b166e3cb4015818910be138c4e588a51cea00246a5836703160f6c05b82df0096233c4618b03109210bc7308bf510ce3bb404288b906ae046420c8a1f08e502de6eb8cbf08de357c0d486dd175e000473a802b165e217c0048d4b06ce062c1ed800b03ba36b400d8b331676166c79f8ec50a7201ec59b85631e5a062427180cf16fa10ec5c68359069202dc46788c3160621242178e6117ea2ec418f8b73044e3b3408d40b796523bb4051829d1d62022a05ac56f0b7d02160aa88fb115e15d42bb4009965e2ccc5948b3b0426166c003807b166e20fc015818909c600044e5801b114a002416f804b119e232c4668b03109210bc56b879717ea0b444cc81790fb608d417b8627031a11ea004c01b00022ccc5948b3b0b36001c03d8b370056062427189cb114a033c0048a3115f602144678849085e018c168856f15aa2bdc470803709e502165998b37019e0024595801b000215640158b3b0312138c4e588a51652030c40087cf03ca1e1c20e80b5078a021c14e84dd12b5012e59782df0036156459d818909c6272c4528b291002242c3e783b3143a107402587c306a60f1414e88e10fbe08b42b8402b805600cc597406f965219fc599867316562cec0d6810a80672ca433f8673165619d459d828510ed00ae1428033167601bc597819d16522cb442689cb003622940428b3d15ba00ac26d83170ac22cc45a682d5016e09244d686f9077e115c57c8af50b5e06640318b2b14d6065a05bceb100de00ac2b083171676136c04280331bb22cbc0ce8d5f16522d3416a820d085a2a9c124824b016e2cec26d801b167a017456e89cb114a0cf4530879511960d941f788011282018c0368462816f3cbc0cc8457165613c47768e6116522cac47c8cd5068e3cfc65f8d4908de0ef42bc8109165a000473a8b3b003636b436e8baf03ba04141ed81c310ce053c1a4811f1402287c07f83b51ea20bb45358a6d095a12bc07b88fb0e0d00ae000801b010a2cf402e8add0066376465f8d491abe0d9c597806f08de0ef42bc8109165a272c4528e7516762cdc7968563067a00ac4f5821514c22cc436e80dd11961f343d98b4d05aa2ebc7308801049608fc12681dd07c2210c1d285a707fa3bb401d809d155a))) (q (q (ReplayFast.packedGroup 6 0x32005c0df165a002c01d801b000a2b740048b3b165e0674142823300420ad412e80e88043037c596800b0076006c44e800515ba14dc4c2897f1ae235cc3bb877d0ef601ec00e80dd16920b3c04b81be8017037c59680051ae235cc3bb877d0015007e00d800501be2cb46b88d730eee1df43bd807b0f06002e00d8af515f2272c25a8604800b2cec06f8b2d165e067465f8d5f1a920d9c3bd80011b2e0e54409807b094e007400f83eb0016006c5948285167a086c2148eed1e5a0cc44458f3f00422cac66a836f013e108c0028af7059a0afc6ec8293005e1e0c2c28a3b1cc23ac41f1402f81be008466a8001197e357c6a48367167a001457b8dd905260afc16682b51b2e0e54409800b165a0dbc04f842316562cec597819d050a222c79f800908523cb4776807b015e006c2178863094e007400f83eb1ae6195c3258759061e221c3c28eb11cc20f8a002c0df165a2cec0048b3d165e0a1410d8b29033a0cc4010802f1656273c6b88d730eee1df4431877b00f6006c00f801d00662cf459d805703a6073c02980c50b3a0014044403380661e0c16e864105a612d44b7403381be2cb459e8b2f005e222c21788630ef60074019813b006a00cc06f8b2d167600245978b29004200bc5958d711ae61df400d88f7158a26dc0af80cf15aa269c4bf8250806b010c025403380422cec06f8b2d165e067459e82851116086c59483310012140421788630ef600ec06282dd01b224242cb402f914a006a010cb3b167a037c5968b2f050a002422089af033a086c594833100360b6c23c821f01962bdc0188b350042037c5968b2f16760a1459e8441135e087c57d8af7033a2ca410d8295066235c46b987770efa1dec03d801b0f06296c3e88567096a11c423d8175114a25ba010c00d16520a5459d8575019e238439389a7005e2254071400d914a057a004cb2f00120b5459840098036229459d80df165a2cbc0ce8d711ae61ddc3be88630ef601ec5948285001a006c004899d1652037c5968863001204ec2f2877b00aa00046cb8d5f197e0e5440980291bb207645d78b3b165e06746b98d7103fe080c03d8285167a086c01583c508520ab41178f2d006a022c598400d85522bdc57d8afd167a00ac01080e3001a2cd44d68032801b01fc0068b3d0ab20f141ec88e1148e02740f04021801a2cf44e5801b167601541ec88e1013a0f1a004c0df165a1dec03d801b0f0600ec16589cb16522cec597842f033a35c46b987770efa218c1428009135a1a6444385af124600844528add12c2136c0314021967a0da4445827b05ea2012004ceb101be00a46ec8b3b165e067403d82851abe002406f8b2d0076272c00d88a515ba2bd457c80f501be2cb400d877b00f61e0c4528add02be038c010801d013a03b207ac973130a0432004cb3d06d2222c0158f2d1dda3cfc117800881db2cc410683ec81bf217c597408f81be023a06ecd7301ba35c2074cb3713d62bb206ec9c713b2151a067c01b1ae6156c6b840c1818200aa042c19d0b1626bc22082a6809f08340124045802200540228b3d0b3901161428afd16660adc5978b4d1661010e16a8b3080572cec01583530b3900ae7628e7501ba00046cb8cbf08de0c2c14d8b310a7236b40158b3b0b1606446a483bd0fe2257c597819d1652086c19880a31cc22b6c076810903ba0b6c4e5801b1dda03d444589d71e5a03fc02780450cc2010c21780cf16622294744802306d615ec42480d514be0212067c0f7085e162c5988191003621dc4eb8f2d11163cfc0ce820b1d8a00046cb8cbf08de0c2c14d85391b5a35241de87f112be2ca410d83310146398456d8025058e0b6c45285631dda05444338be7019e162c5988191165a006c4eb8f2d04360094163819d16520cc416d8eed0ada13fc135857707820bcc1f5800504be03a441a8c151d6226b4030812d02fa0ebc17b40cf8722033c12f811501d20f3441a8c151d6225241f840cf8b160644596887711163b1410d8025057635240ce80011b2e32fc5948eed02520e44276825f19ae03a441a8c151d62033c12c40ff9676167207bcb351d5e18040d140f5967600ac064859c81db2cec01580ed01921672076c02b165e2cec2c58afd10ed037659d802b0ef22cba015cb2f0056086c59d858b011a2cc2028cb3b00a200aa046c2b905ca2a4a028cb2f0572086c2c58025166100ae59d858b165e0144594888b033a086c595867313a610a429285330a56167402c808d0266000c2f686d5158a181c5988577013a0e7401283cb165a0b1c11d802b0e9201ca046c58b033a222c00d8add114a27ac59589d3115e006c4ce801b15ba22943c1815f011a0b54598408d867e0d0c0138afd055101be00d8add114a27ac34b808d0d4e07343c181b50302148202cc21b00362b7445289eb16562ca43398afd135a17ec1f28af915ea038414182ad165a0b1c5b68693019a0392028ccd50cc62cac59d858b1dda016459a8eaf165e003c6cb821b061604240378563086a110422184291e7e3cb406e8b29197e19cc47c89ad00a2180453788131cc21c245988dad0a720e743f88d4912be0cec5f38ec50735038616a8b3081bb162c15c859f15822cc2037cb39111501665978b31001e365c66a86630616357c40980591bb22ebc73a821b1676162c549826316562ca447c8cbf03e6) (ReplayFast.packedGroup 6 0x4603d801b000e0a1409b8b3316762cb415b82d8800f2cec01c80111666086c0038b2d05ce03845974007965e001c0088b33165e2ca459d803904360674198888b1e7e26b44eb8f2d1bb2022c0008d97197e357c0d483ff14fe39844098baf0d1e01ec01b80051dda02243008e7500562b6c0098015043e2cac1318a3b0aae0e2c5d888671d8a0362003cb29167600e40088b330436067419889ad0be600dc03d801b11e626bc1d38ac508820ab410f82c71656001c05d8698806f0044599821b165226b403d801b00c22cec01c813302722cbc0ce83310be6233421789d7111603340688bf5133e00aa008cb2f167610d459489ad167600e402f8e750836275c57d8af7180a398433f89cb0002365c0478cbf0c022cc46d6802f0a7200f43848037165a352442083bd00fe1fc44af868f15b6004402085711286251c11c404180022cec7628d97197e0ef43f882130a723cfc46789d71e5a3bb400d88a5011201ec5948053014210bc0d080470056375c557838314021ce4035832f160a287c41a80b506b23a2c011827f11de15ec4f382df010900466028e61011e000465f8b29135a2cec01c805f005e1c2459885391b5a365c01b8d49077a1fc44af868f165a19fc57b8afb108201fc03d801b00c2004401e82131e7e106c4eb8f2d114a180406180411bae0674560842f00560b5406685970ade02140b78267047a01a40324037980a39840478001197e2ca44d68b3b0072017c0178709166236b479f841b119e275c7968d970c0210bc1d981851bae2ebc347803700821fc46af81a8806f2ca457d89ad0836233c33f8c0513962cec01c801b114a01ec01b85750ae215bc4578975129220ec0b0403d80022ca44d68b3b0072017c5988213197e00bc6d68f3f0836233c4eb8f2d180a39846cb808f0c0200a46eb84b3175e1a3c04384e3135213fc01e8b29135a106c4678b3b0072021c1d9801b085e023c6028e610052375c2598001197e017c0178baf0d1e2cc46d68f3f13ae3cb457d8af70cfe365c4528601108201fc2b7803700821fc46af81a8807b352c30a83bd0fe201042ac807107be0c445d4803d170500de59d84e300a6014401b83d307aa0dfa043cc051cc22cec01c805f1cea00a46eb8001197e00bc5d78adb011e12cc3478b310a7236b479f89d71e5a3bb46cb80890c022cb46a483bd0fe22abc762838314021ce4035832f160a287c41a80b506b209fc6af8366808332fc0178eed01123abc09f804114021ce4035832f160a287c76288348073162c5808b32801f10a40078559044201940438b83002a3ac46a58b371e5a02e465f87c10f02032c0728ec5001e365c490830b077a204c2b18103020e062442f8eed080603ac1e88d5f00720d9c79f855704ae0774142812b1bae0e2c0e1828914021ce4035832f160a287c41a8edb02b6034c05640e583562cc205cc00f080a009a01cc4f9090215ac0f340278442155405c80870ab2009c01c40df9d6201da06ec739073201aa05ac8b9016a219c75880311ce9035660a807702d9021606a8b3080ff006c349807a802f2cec10d808480232cb41d7807a8013004400b800880d701fc0358100819b033459b40d99676000c12d40b3800202ca067c157165d032e35a8b34818b003c147400b80162cea012c20d00490236106808c817f0b8c21540af80060d42055c001028102861e280030ed9027e15281b880ff01fc07d409d9abe2cbc007860e812f357c597800f1b2e0e4a048c4270001023e0458cbf08de0422045c0011b2e32fc237830a8113006c2b1807a80ff03f400180f080f3000c2104077800601e2039c003082d01be001836280db0fd459e406b800603e2033c0030b350196001833680c7000c20f405d87922cf202cc05d1679015e0728b3c80ab000c438405380062382028c0030995013e4f58b3c80972fbc59e404395f22cf201dcaf5167900ce490830b053500be237829b165e0c2c0078d9680072cec0018b30804f023c1f3400d965e1ba45bb88208007000c57e8b328007000c59582d70b1a00340ce8b2e801b2bf4117810a8007222c59c858d00762cbc0ce800305aa01ec1578afd00561044117805880072cd44ce803b043616345978025058e0e746a48b2d05aa06746af888b167201ec29c855900862bf46ec8aa7001a0abc013888b007601ec10d858d165e0e746a48d5f00862cb429c82d515fa37640ce8aa7001a0abc2ac806d00ce01943e082d516722b7410d83a50b4e09dc1fe83f705e614ac00183b0804f00bc5968b2f033a140459486730436000c05d838f0e92024429585330b3a009c0558072805f1e0c59782d511162ce456e859d004e26dc452815e801b2ca447c80351b2e32fc0028cd5080206a41b3855708de0c2c409809f172e0cac0848423070a3b1459c8add00f63bb410d8f3f1cea01441ac84f10b4e2e3403382e11b5a398413b806b044e047c7668a1f064e11345da800d006602fc75885531d16055401788ef00dd010e57e81ad021500ee15c858d00762b04597403b843600a45518b2e806b10cc00040338dca1cb40b8801907d500be2fd8b2880432cb442080a0803f008c00c87f8801b1cf403b400b9e5a2cdc59c8f3f078500160028b3a80132cd422980f2800b2cbc598800505720a14027400580362cec004800515ba007c0058b2b08f2)) (q (ReplayFast.packedGroup 6 0x1e6459d8b3100d218fc04b829b0a7236b46cb8d5f03a21fc44af809d0846306c01d838515f61a344528563139615640438f2d165e3bb417880370742028c20282fb049e014c2458cc101b6107456a8dd7021a0dcc43483e10656261c06f86e10589008e730806f0d7a02145008051143e20d476c8edb13ea261c4c680e30dc221a42ff8dd7011a32fa00cc195002e2abc5f38dd7011a099200bce7513963b140038eb1010e3cb477681c3008228040288a1f063e20d443386171cc2230c054401399aa005c1428012802f33540348563050a00d404b829b166214e46d68d971abe07443f8895f013a108c1c2801911922cbc59d8501027a04cc79f8007166a3b1475880871e5a3bb400b8035012e0a6c59885391b5a365c6af81d10fe2257c04e8423070a2cbc0018b3b0a0204cc0038b351d8a15647588085023a011c1448e6107760cac04983d1143a1e040fa80230875005e5008051143e005c01a809705362cc429c8dad1b2e357c0e887f112be001c0018b3b1d622cbc21886bd01260cac73089a903ea10ec6eb808d07462ca200bc077106a3b6476d83bb07ee00740268d4903ea005c5988003167601346a4801d0d1a00d429c8dad1abe365c7308029165e000c59d8501143a0d34730804d165a001c59a8559004500a6014899b058a028c6604029806a2cc429c8dad1abe365c5948cbf11f20b1200bc01700dd008e6eb8029033a0124266845300b5006604e8035012e0a6c59885391b5a365c6af81d10fe2257c2118f3f000e3ac40438f2d1dda0a140ca80130386008c01a809705362cc429c8dad1b2e357c0e887f112be001c7588013038639d41ed8133166a000c59d8ec5165e00c41808133006a025c14d8b310a7236b46cb8d5f03a21fc44af8007166a3b1410985591d6200641d48ab5077639843e3883515b607d406b40318086013c41a8867073e21941dd8e61003a1e0446980151a9207d400b40238082287c5008078802f10ec6eb808d165232fc1924015806a084c0038b350ab22cec597818909c62e0c0388275017a133420e836106be0e1a009cdad006a365c6af81d10fe2000c5988539165e2abc5f38dd7030a07d2003c0031676021c79680971abe2cbc03480351b2e3bb430080151cea001c6028e6100262cac66a81d11026005c59c8f3f0ac62cc429c821300a63b145b88dd71b5a00f403980b1175e0f6c433831d1d5e28042ac8051143e018402783591762008c0cf4017967610d2009ca37002e233c0018b3b000e2cbc5bb8b3100260b0c01f805f0b39005e59d8435002e2cc4009c0151a92001c0018b3b165e1de46eb8c0516ee39843298e750c02021c79680351b2e3bb410982df1d8a00cc2ce8baf010608ac04d85a30d1e2b6c757852900ba04741398ab50025005e0018b3b000e301408b8b2f0312138c01f8b3104260a1402c82df04221334105809b0a5213fc4fc811504ea0eb4036401580062cbc59d803107a22cb2009cc1500ad000e59780170006001c59a4003966600146ec80971abe2cbc01a8d970006180c59d858b0a02004c5948cbf0352204c1ff8baf03d6222c4d78d490882087c1b38b2b19aa0e3447c8385172e001c5958f3f01122ca40438f2d1dda3ac40378e6111861e8a009cb3b165e2ccc10d8aa31661000e59d8069166600ac1e28035002a004c73a80051bb2021c79680971abe2cbc6cb8eed0b1601d410f80af165232fc0448007165633541318f3f03523ac447c809504860e34058825703860f6c434800307ad021e59d842880eb2cbc0348b330436162c03a4017802e2cca042c68f0d0e011a03bcec500ed01fe12a80408077365c5988dad0a7200ea014cdd90052375a03ec2130b160b5c1f9407786ae01f441a406b976a1cf4122806a80eb03040e0406d938a0e02034cb37167610a2032cb33041a0a144728b3a80bf001c041805f083501863008bf2808f3b1402340238046006403a405f8e9226b4073405d9396084c00382790132215c4be857113f22cba02ccb770b39015e5008835143e0142029c58b0119007e7968e750122365c6a4892106160a6c5d78adb0a7236b408881dd1d622cbc6af82df16ee0824177804102d2052c500801f00a207f450f402f9e5a0244660802f175e0ea479f8d971cea0ef401e83db0386046403b8a01171a014450f88351db23b6c4fa83f7064621a46af836680a33cfc59c8b371e5a158c06e404f91720d5a023c25f0232180446840439cea0d645c6835680833ac47628288807b2cc46d6884a80771fc401d4027966a0534229802705dd00ee5578be71bae001430440398c6e031201bc0a31651004600d807b000e04dc5998b3b002206745974011802201ec00d8007050a1a0c10a813716662ca401c85d100760a5459882d70a360c54311803680772ca400880390ba204d4099807b0036001c1428683042a04dc59585ed0daa00ec33a85ad14e20aaa01dc01b00f6001c09b8683042a0a1455c8b2e8073272c01c84690036001c452806c806f00dc008807b0036001c1428683042a04dc23e804f114a2cec594805900c226b401d804305e21c540dd803d00ba2cba01ec2ad058e01fc54a87d314ad00e603d801b000e0a143418215026e2cec59480390cea125201ccb3b003601ec003804f00221c6c52f8a95050a00dc3e980a500ad00de59488cf0539) (ReplayFast.packedGroup 6 0x598800100262ccc15c8065165d00065978003165600245998b3b050a21dc06380c9165219d40068d490002087c6008f2d001e029c23c400180122cec142800316560ee47968b2910ee19d400080a31cc100060048dd90002365c0458cbf001a35244098baf000e1a1c1ff8385166600140058f3f1dda02240088eb1003221a46af8366801f00046cb808b0012376465f83ff000e204c5d78385166600140058f3f1dda000c66b8b2b01122cec5948e750022028c1ed8eb11cc2006443380d50242357c2c0400d80122ccc0018b2b05b62cec0c98285042e0112003c003000e2abc58b80aa8017000c5958b3b00120a140404003850a003c000808b0536001c598853912be002c56c8aaf1b2e00345998005197e357c59d8b2f042a239415b8d4906ce21a4195810708460e146d68b2911f200541ac801100fe3ac404f811f1dda287c30f800316622cbc005800d16660b5459d819d042a200c06740039e7e000c035842d077213d410f8cd503650056007800101160a6c0038b310a72257c0058ad9155e365c0068b33000a32fc6af8b3b165e085447282b71a920d9c434832b020e108c1c2819d1006097400e8f2d1dda3cfc3018b330112005a007c00b15b200046cb800d1666001465f8d5f16762cbc10a8b3111ca0adc6a4836710d214e40038aaf1652007c40e400b80122cbc59d80151662002c106819d00f6006c0078eb11006097400e8f2d1dda3cfc000808b0536001c598853912be32fc6af81a9165e2cec01282b71a920d9c01d8d97000a3764434832b020e108c1c28b290112006400fc4f11cc100560008cbf1abe06a40058b2f16762cc401282b71a920d9c01d808b0536001c29c895f00f6006c0078eb10386365c00280091bb221a40dc811f020e108c1c280411b5a2ca447c8015068e10b41dc8f3f043e335477681b3143e13d430f806a802b000465f8d5f0352002c5978b3b1662009415b8d4906ce00ec045829b000e14e44af807b0036003c75881c31b2e00140048dd910d206e408f810708460e140208dad16523cb420c8eed09e2287c7308015000613d40408162803b2cc459782d516760674067400b80122cca001c0030015006600180b6802f000c203401580060492009c0030755003e0018682801b000c0254009800603ba003c0011b2e32fc6af81a90fe236b2001cb3b000e018c00140079672019a001c007006a2cc429c8097053636b475880871e5a02746af8d971dda00245958cd703a21fc44af8423001a00640ca8dd7007a070c0208a01001e021c7968eed000e027401a809705362cc429c8dad1b2e357c0048cd703a21fc44af8423001a06547588b2b0032375c01e81c30082280473a83db00063b145978051003e287c1d4804308761024140400f965232fc0078035012e0a6c59885391b5a365c6af81d10fe2257c0038eb10032375c01e81c3166a3b145978835023e3b6476d812703720fdc01c400f943e0142006cb3100122cac006800300262ca446480091656000c59d8b310dd2027401a8097053614e46d68d971abe335c0e887f112be108c59782df1e7e01a42b18007166a3b141098eb1010e3cb477682fb035a026c6eb8277007a0e14007884107a202cc195806f0862011c7308a010c7e2a0c2eb80510f36287c26981f680272c040048b2b19ae027401a809705362cc429c8dad1b2e357c0e887f112be108c59783d103f62f9c011400f800e2cd41e28b3b165e003c5964009806a2cc429c8097053636b40038b35167602746af8b2f1b2e004c00a8009001a32fa004c1a90fe200244af8dd70846162c3bc807d035a35241b3803b0045002604e8035012e0a6c5d78423002a23240098b31165e0b7c79f80690ac6001c76282131d62021c7968d5f1b2e3bb401e8385003a004c00a8b3b16621ba40038b350456005c00482ee803b2ca465f83d11a920d9c00e8b0100050076010809b04ee0074001868d01450076730806f0d7a02144348a01003a072c0284023870a0082006c007166a2cec004800c80432cbc0018b3b069a2ca405f850105be001c59a8ec51d62021c7968eed00420684105834f083a13840bf811d1402014450f88350d7a0e8c73040219676015200bcb3b16ee2cba00ac013166201a42b18007166a000c59d80351d8a025c14d8eb1010e3cb45978d971dda39d414280191bae00540098d5f035232fc00f8d5f03523304001868d014500560588baf007a070c00b8041026628040288a1f106a01dc1cf88650776219c3c08e6111a600546a483a3005d007e5988007166a08ac00c8dd7167600d476282130ab2021c5978eed1cc210140048b77004e007a00cc007166a01a40d6802a80272cc459d80350a72025c14d8dad013a357c5978d9719aa07443f8895f0846004c1428019050a004c04e8035012e0a6c59885391b5a365c6af8cd503a21fc44af84231e7e01a42b1800716763b1475880871e5a2cbc77688c907a22cb46a48c1b00760e140118035012e0a6c59885391b5a365c6af8cd503a21fc44af809d08462cbc0348563002623241e88d49183600ec1c28b2d00062cec220842f0a022bdc142800715f63cfc7628eb1010e3cb47768a8300521c543a2835b00421b845948cc100a600b46eb843b065610c402380df14020b140288d730ef605ac50f40298006001c59a803511a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000004040000000000000000008044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000004040000000000000000008044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000004040000000000000000008044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 99, 174, 182, 207, 210, 215, 219, 234, 251] 0x800040008848000004040000000000000000008044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

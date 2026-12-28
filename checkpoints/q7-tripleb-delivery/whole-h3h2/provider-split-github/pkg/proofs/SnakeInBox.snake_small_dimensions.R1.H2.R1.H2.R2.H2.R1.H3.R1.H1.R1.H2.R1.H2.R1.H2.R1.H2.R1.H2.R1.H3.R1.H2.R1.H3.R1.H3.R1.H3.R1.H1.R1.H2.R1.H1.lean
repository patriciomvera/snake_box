import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758723e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x73066)) (.fork (leaf 0x13a2544681d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbfd782ee)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f80e)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x1422744a88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120810)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11e80c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11a804)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d452825) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x15629c51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3946a8c5)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d855) (leaf 0x124818))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a839) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f636c5d89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc658523e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1161bf)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1141a1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc3d802fe)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x107169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c4f89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758730c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x79072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b616c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c4f897)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101a1) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb956b236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394718a5)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x120890)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3946686d)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e88c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10c175) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668cb)) (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62744d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462845)) (.fork (leaf 0x10aa13) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c436831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4d82302)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045c8a1)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1662ac51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xe619431823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de39c678c7)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e434839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce39471863)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc8589310)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc157b2f4)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd618c2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122894)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x202384688a1)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x72064)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be36c678cb)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x11718f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xca58d240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c69857)) (.fork (leaf 0x108a0f) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38da199ce8703423a22196cf0f06590c4e00d8313004a00745518adf02650c1e1838f18865b0c1c78b431186222ab2191ca17142a2afa18aca0f15610b6616c83148637235446788b8862b213c5574153954a1de40a9877686272b84551431187522c4c1d5430f954e14d416e430d9d82131c761430b918e234c45c430992d62afa183cf13034a3c52182c8f7146622e2181c6870d6d0c06555822504d107f60fe8aa685f704840aa819485f323d447b8abe85eb218c55842f39a6e093c69c42f191ce2dac47242ef9542200c175426984d22aaa175caa1134a1a3435b42e7832a0b1c42a88ec8123024432a8aac85cb2a9c0c6852d03c90af619082bc85b70b6c41542e387b60f5c0c942df948a0b760fb8aa685b71edc167c7b5058d0b2e4748b6711d90b1e47c88f3032905a60b4819113b10b1635d8aa08583256c16042c3871a0e3c0c542c192be065215fc6bf15410af618e818a857704f409f819285731624053823c856b243c488819085670e241c3818a856315cc3d442af86fa0dec0c542a79e6a3d1210dc21b1b310a9610d8d96853b086c6ca429b8436364a091c12319650a560918cb08527048c657428f824632b2146c1231955071e0e38ca48517071c6514289838e328213fc1c7193d09e60e38c9c83930724643427383923212136c1c9190509ae0e48c8084cf072463f4265801631da131c1ff183d09860ff8c1c84bf07fc60d425d83fe306212dc1d717f907a60f48bec84ab07a45f541eb83d62f7a109c1eb17b9074e5e7821303a62f02126c2131779092e54f861284932a7417c424795320b720bbca9902ed018e54e80628477263c5b78992846f2a8c054843f025d08d64228a1910e908c60cc8649122e18fa10fc133154508766d588631b59086e6c680011b1d07b66448743191507960f98aa680432a8c0978021026907665fa8bf703ab194c55441c998f6066c63e41c79932326c0c7c18f154d07166448af71915070e65a8cb7037b06f45534123994e067c65440e38d1e038c55540cf98ce319461c8af11875002e0058c6118a1002e10d80cf03fe30840f88c1303da300c0f48bf3024607140e381c903aa070c0058f431e822e0a005c00b1721070e0e18b9e83ab07645d441c983aa2eda0e3c1c9178d07160e28bd6824707945f240cf83fe07c40eb81e903d630d461b8c23184a307c6078c11180a2ffc5f68bdf0246074c0e38bbf17822eec5d780cf1759048e5e78bc902462a8a10dc1ff03e2075c6258c4d187230ec10c8c31183e30445fe8bf515ba2fda10ccc3b1872308c5758c248427084c5d581971759084e0e38bae83ff30540ce8c1683e3075c0f68c0083af07c40ff81d703a6071c5e88bd317962efc5e08bbb175e02fc5d641ff83d62f820f8c1e917dd07b60f681eb03ca2f8a0f6c1e917e107ae5ec800317b507a65f3819917d107960e281d717a907160e481c5178907260ea81c9176907560ec81d5174d07660ec81e51e823cfc5c041e580162e3a0ecc1c31739075e0e281d3178507160e481c5176507260ea81c9174907560ea81d71e7e3cf45bf41d780162e320eac1c31735074e0e281c7176107160e481c5174507260e481d31e7a3cec5be41d380162e2a0e4c1c31731071e0e28ba1038e072479c8f3716f107260058b86838f070c5ca41c5838a071c79d8f3916f5071e0058b88838b2e5c0e1ca9d1725002e54c8b848013002459d800a836f002459c800a834b002459b800a8347002459a800a83430024595800a800f0024587800a800b00145678006833f00145668006833b00145658006800700145648006800300045638002833700045628002833300045618002832f00045608002832b2a7c54d8aba83272a7454c8ab883232a6c54f8ab683172a6454e8ab4830b002c54b800882ff002c54a800882fb2a3c00541719516002a0b7ca51001505b6439800682d721bc00341699066000a0b3c82d00050596414800a82c7209400541619046002a0afc821001505763ac800682b71d5400341598ea6001a0aac751000d054e3a7800682771d34003412d8e92001a095c725000504a638f8002824f19e400341258cee001a090c675000d047e3388006823719bc00341198c66001a08bc631000d04563178006822718b4003410f8c56001a086c629000d03ae313800681cf189400340e58c46001a06bc621000d03562f58002819f179400140bf8bc6000a05ec0070bc2001205dc0070bbe001205cc0070bba001205bc0070bb6001205ac0070bb20012059c0030baa0002058c0030b9e0002057c0030b9a0002056c0030b96000204bc5c7001102562e28008811b16fc00440858b760022041c5b9001102062ca800880ff114c004407d889e002203dc449001101de183800480eb0c14002407386060012038c301000901be161800080db0acc004406b85620022034c1950009019e0c9800480a70644002404782d6000201ec161000100ee05f8004807302f4002403781760012019c0b9000900c605b8004805f02d4002402d81620012015c0af000900a60568004804f01cc002402580de0012011c06b000900860348004803f019c002401d804e000200dc025000100660028023000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e000801500050036000800d0005) (ReplayFast.packedGroup 6 0x98479942a7854e0c4c1318f288627098479842a5854a3bb41fd8ee2854b0c4c77b429d853a3bac1fd8ee0853b0c4c77a429b8536100c742429b86663a42149c29308063a0a149c3331d1d0876149829b043a36da14dc4211b890a4e2088dd2851f0a3c149821d1b690a4e2108dc2851f10446e8428985120a3c10e8db2851f10846e042898822373a13fc27f051208746d84289884236fa13fc4111b99086e10d827f078635f213fc42d1b1509ae152826b078635ea135c42d1b11097614e825d078635e212ec42d1b0d095614d8255078635da12ac42d1b090936126829303d63244144424d836a32f2109c213051e09fc1358c8e842706d465d41c384ba0fa40e182550426093421744b78e8a2aa2238c601009a2a82231c4711562118c4eb8aae896b3b941168ee68887110c55142db800e1fdc16d40018002220442e88348967066406180a3010d0d26559845e8337066c1a443818332029c043437f942a285c1c0837e896306640458375010d12be10c881a846b001411a43cf88d62aca118c3cd162e0f3a09cc6a10f2e08c2011caa3004e008c09c44ad87a22b841e544ab95521ec45a487ae826704cc09b40c1833a0302254c7ad1551128e3d88aa889431dfc55243a5874a2ab224fc0011069068e0d18a56893b27b4557449b94162ac224cca131561125e5068ab0834b069453d449594122ac2249ca11156106de0db85c089231adc550448f8d722a82246c7ef1555122e3f58aaa891306844e843a387462ab21d3c3a715590ea61d48aac875b0eb455643ab87562ab2243c19f0eb512160cc8086822304445504035832e00d20fcc1f9154d120e0d1854883eb07d455341e383c62a920eec1dd154901e6001807883bf077c55241e183c22a92240c19b0e590ade00382b688ff27bc557447d93e22aba23dc775154911d63be8aa488e71ddc552446f93e62aba236c1b7150d11a63f88aaa88cf1ea4554446593d22aba098c131154504be0978aa284df09bc555427184e22aaa230c1990c7d11763f98aaa88b71fb455544598fd22aaa136c0090b91097e5578a3907220e12026c04d0c0a2a920f5c26d04be31bc6338c6508b2097c63780cf18e22a8c6288c55187e07ac61180e31849116655081451545097e12f8c5088af0a6413a435b9c9a0d6c72741db83b62a9222ac9a10d1a08ea192c3250656062a229c0df01b6062a228caa70372061c0f2444f931a2db44c9444d954e060410081fc88972a8c1518059025d112600485a50b9104d609a8aa2885f10bc5e6425f84be31621fbc3f71e1110e61fb8f068387070c5fc43e987d2302221ac0a9054608f2219c219088604c21fac00503250f0e6b982191ae10aae6a38d251a5909966fe88fb1bfd096e3fd87ea845b29142978ab080c30184551421f858e0f0c0ca41fb83f62a9a10ccaa305562a9a0ffc22f045a062a0f8c3f512c22ab20eccaaf08bd075e0cb85ec83932aa43d88b5b0f59071e39c87a880df011c037818a838b245c48a819082472a8c10f8ae1027104761ec83d5157903a64c88b731319002e0e284330246071c0f48c970392096c0ec800b03ae07c40ff8c7718f2086408e8c251846319c6328bf517ee03a43528aa0823b2ff4608826518463194602811d1545099660f8c0d183a30cc6238c5118b907660ec8c2d04ca033c621425b84ca033c12d8c4718be002c63c4433836a33020e2ccd519a610cc66181c5198910ce0f48c9305160a54139c1b5197d07a6139843304be317c0f4825b189110ce63a825f18b2314212fc1e9188a310c10c81eb83a630a20f4c1d303b230ba0e9c25f086610d40f481eb085e074a21ac1c317f510ce1f48c0a885f2a8c5e48061179510b66bf80071b0110866dc80051b7510466e388851b91100e5518e7d088639ea1fdc3fb155e3b7451d8eda87f73b6c28a8edc87ef2acc782839b1e05098e79281b71e4d098679680091e5d096e0ec8c3304c60fa40f88c0e83b309840ec81c304b507661f48c0c83872fd45548bf703b2024455041b5996a06d465a81c315561d8465b41b5954a06d465b421d9b5a087455882f71b550fc63a087a887d72a9c102805505b90fa660280ab180d0f962f986b683ef21fc4d285f5116d07ce55381f300ce07da1f1c195033a064a1efc9a50bfe21f445b43c3908622fa1e0c7af15510efe3a087ae877b063c055823c87770ed43db82f8877324b455643b78f4e2aa21dac7bb0f7e0b1a1d8c36d06d2064a1d7c0a103250e7e69b8d390f862aa21cdc57107222aba1ccc55f15650e561e3807507990e4e3bc8aa4837b06f43b08aaa8723299c554438f8d7a2a82030c061154d034606680d103150e3623c847703150e2e484890b03290e1e4978aac870b27ac55743818e1e1c4455f437f9436285c50a8a19032a1c243858abe86f73b0450e8ec286d725d44bc819486cf26545aa899686c726dc4df8abe84b334dc12c8d3886c321f40c8435f9e16163c786435d90061faa1adc96f12d206521accaa705be14dc1aacaf903f10d4e6788d06826f04dc5514351926e2ab21a6caa10242047c35a434b954e07f457d82dc86931cdc3964339965e13fa189ceef03463bc200ecaa3053204e200dc01d154e006c012831306710d1643c8994868739341ee8e4e86732a8c1518138866f0dcc2af413395462b7c09943359c42)) (q (ReplayFast.packedGroup 6 0x33e0f681c3019d12e600584b8880712d420142a5896a0a9214ec4b50539135613184d489a7098c269429388520a4a14dc4291cda0a6a2e9c2631d3117461318e9a8b9f1a14344819085b3213416c8aac8b9b0aac6888d188b971f043de81948b932ac40ca850510ae0c5217bcaa504f606c40ed42f585ee0bd20c4c52d031207921c9caa509422d641c945c783ea2c0c0fe43699bfa0da46ff409181222aa20e9caad1c4e0d0c0e945c5955606ec138c29704e1170e7638ec906f63acc75a45c1901211ca2d5c1c303da3364133459193762662186c4b51d760c3426d82a5053a10e61838421065a1692005c1ed087216ac66b85970b22002a2d5c24d0015165e2cf8cc284c7118c74a41ed9912098c6448c8b0b2e07b4554459782ea2a92131caaf096e322a0e1c1c30b562a8430182628b2b16542cb8aac885339c47378429136a2a822d2cf2304c116460f581e885030a042c88466883f107c2138abc895b1694297819285db0bb41eb84ac8a1f319c0a28c6480b7016c01fc03f006905b655781950a1e21140b688be83ab075432883aa8b7f2d1424745bd83aa194418840518036014401a45bb955e2aa405a80b90e7e143c0ae83c08b7328ec28ac515155d05562338155095116de02180348acf387471a8e450acd16d61638195108a22fa2bacaab052e15d22d8cebb09b6158c186cec71d920c347588eb4842733ac10b8cec83a738bc7208e52819f074c06782128b5b023c276459184f6164455445ab84c601340e145a5955a023c1ed83108b3f33ac1048cec87db39341f68e4e8b372a940c984ed008a14c22cccaa3015204ba1b5c1a3157d088e726836b1c9d088611082230315165e6cd82d91b3910a673784291ce116566cd884d1b39164e39784808acf133c27084d11cce134c14985668b231d04552458d85c60eaa2c3c85d062905660ac83c08aef2aac14f8575837609a22b9c05d09f50c0614c83008ae30b1c0ca856b90aa23ba087c473021e11d22b3c4d71d36158c75485659d723b1a0f8c1f10325158e201829d060e1084139832d0529158614c8aa28abf3464696455d91722d8445d455b8c9e24e22accaa10bf622e42a28117168a0e3a2aac64508c1154e1c2815908dd09be555826915fe09ba2a7c84b116e044c45f4387955a212c53283868a9717fc51c88b68a932a844d685ff1542194440484908a8f10d40c6818f092906362c6818d08690e4653483911559151608b8113091d047e233811f0781150e55785050a1d150611684fe8a7f26744d483228a7708b429a88e4800321040004539955e11f4282810d022a11ea120c24115f2090a29bc22b0452138a298caa503ba2bd40f1452f955a0b541eb83ac88b311645ae848c835f06bc0c5452b955e2afc1918a3108fd14a621b80c9081914963af875d0321148e2fb81d689d3114c274451f955e2994425849c83371d740cd44df955a212c26f451d832a0b1c42b88ee8a1f2abc237847d108a142639f819482d711f40b583848a0f274c4ea819089fb20f424f41bd837606ac55287fb037a1172108c9d309f9082e105821105c5141650c8a1b0329140e41e80008a0307545504355954e0d5416e44fd907e000227dc03f01a606a401a44f9845608a40c544ef8402081417144ed840208140c944eb81c213a621b840c89cf0a5c13d81a704e90e461c88577155d01265528049040a077a020c041037e00d2214c429135e2ab2271c32f0662062a270ce571cb20d0c7208e251c5d137e556899f070d13767158e42888f380c70c44119bb237b213fcdd91be5095612a827e87f734f46a843e99a2a34a21f1cd151a5d099e1338d06836b06d467143c39992338a1b6c1b519b90a366648cdc84f309e42088d3e84f309e41fd8d2a84f309e41f48d1684f3099c1e18d0884cf096c1468cf284b706d413c8cde836b099c0da8cca819b06ec55581ab0382096c5524087833203340458223010d0da61b68901120a0da41f1442f939a18721fbca4b0c350c4e53a8a7285fb2a1430b42ad95061c620bdc2ad02f50266156809880cb0ab403242a7888e0bf20e9c1d3085d084e0e98c5504260c4c636426783a6099c1538c56854b0a941fb440388060fda26dcebf1d99136675f8eca89af3af476544d59d3a3aba269ce9d1d591346735829a899f392c72e44cd9c923972265ce4b1cb513267248e5a898f388471c44c59bf2383a261cdfb1c1d13066fd8e10897f08746f2421b9aba086a25ecd5f043512ee69a8d488973343c690400b801633fa21cc00b19f910be62a826683a710bc0e98c2a885f309c62042619e3a098214acf1b04c10a2e78e8f2084e73c6c79041e983d2339a126c1e919c9002e0f4800b19d107ae1268ccc83d310bc1398295051607ac0f48c94885f0934668442d849a333a130cf1f04c10c1e788830687ef3bfc1fb44219df610e2152ced90549100e76b82a4853b3b4c14e429b9cf20a6a149ce7705250cce73a833308063a02199c3331d1908766d4821c851f369c14742899b4a0a2213fcda104fd086e6b7821a84d735b4135425d9ad6097212acd6704a9104669383fb9a260fa668283c399de0a3666d8279836a331a133cc6b042506d618981b5051a09e46468c6904cd06d60da8cb88627314c153cc271879070e5dd81c284c72ee40e14261854e09841318f2a84c3) (ReplayFast.packedGroup 6 0xd7e1af85a484c70d7c131430d86be0c320f6c37706be07b2065c69f019616aa2eac35f0ba9111e1bb8446898f0ddc263433586ee0cd20dac0cb03690db6065836c84f3032c34f827884cf032c34f8266819f032c06743538d3e0d4a25cc69f0971002e34f800b1a1e348a183c35f060d0cb61af832c8d5b0ddc70e46ab8d3e3432354c69f1a151a9e1bb8e1e877726b41c342cf87760b3c17c409d813a04c221cc35f054a10e221ec43d04d918c63188de8855734cc155420d85f61a92105c20b041a0472352c2c5167e0afa0acc15d02b10bee23382fb09511a7e68082271a0517366928d310b991a1655983830b122acc342469d8c223ae234dc88111060642238cab308bd0fee5578a1908dd06be0d981ae86eb0fec12a404f88e2013c5524087814e0dd4043469995560a64071826e8d2f34dc1298d388d2b0a640d8827b018e16a413a425b81962a8c628850f04b51a4e2dc84fe893f0644314849e8d03162421a461f8d02032e6118c2501962a8a24dcd1b1a5a126a113c2270c3e2aaa19bc589066d1a4631f8df48d1f2ab44d6865107711a1e6a687e31a951a1659883988d071e543cb81908cf716a433d4681819e314233fc5f510fe269445e467d8332064233dc1b10cf3146c27f4677911622342484493862a2da4249423187b6027c118467584ba35046aa419f9bfa067c6ff43c9878e2c841e44659874a00cc1d6425d8cb2097212ac65904a909ae32c826a897b196425e421b8cb2086a339caad03260b8c16983aa8ce30f341e5844305ea23ba337c0df00b200d22d6c3ad07520b4c2d6466d8ad215b42e841b78ada06da2e2caab0b5217122aec5ff15490bde552804b05ed087e163821f0bfa1572335c5cb1551171655585c515d215d2334cceb0f1a33b2333cdfd120a37fa24dcd431a220fa2232c5b90a22119224acab1092a2ddc24d4665933e21e41b3466389422d0423a417582ea2aa2330c29900d3090c034823c8cbf2a8c04e8299003a00dc121434593760d121c5cdfd071637fa2b0c56104dd196e0548437078d19666b182871ac107a60f48cd919c10dde70a8e1306ee24645564657955e1d04425865588ca194e5bb83848c9f04540ca407180e201d41d5405b8366016a323caaf093a2d8c23e4643954e06ac0f2461f8f322aa22e8c20704062af22cacaa3086e008226ac1c50c3d0c061808aaa87272a942fc83928613258c184439381ce0e4a10ac83d0a950836106821505c5069652d81a4897712ec6928d308237123c08d849088b7116c2d78ab289a72abc1918abf14b61272268c4d109a90a6e14d84d485130a6c269425d84ba0a22126c24d19f107a60f48cfa89ab174426a428f8ba23aaa10ec28f0b2a08746f34641851e378a31fc28f1bc10a4e73482928c7b032c551463b81962a8a143c63b1552203c1438aa08c772a944058aa88c73032c55145c3816a170a2bcc9ad0c7110a62148aaa8ac7146c2b1405b818a016a0c4c1b9031100064e980008a07274c2814041864201021d8c3910af100fe02c803e833f24041d88905033d171e2e38aa688b311645554211922a08421cdc5af07360e62049c0911532024a1e1c42d078518e632886348c6f17ec45e46359096299449c46339cce0a4a2e1c5c3155d174e02e80348b87141439f849c881b1ce4240413788761032071c0d901ba062a065c0cb01c62a8209acaa3026a2b5409b41a989a2134a01fc0c5035200fa123c2d9048d0cce2e98e63066505260a48aa28b4b2abc74f8ea51d76136c20183070b4a0cb421085c3053918b6317823b133e18b2318cdfd163e37fa317c91906e62ab2316c37315590d8643f83608ad726ec2b545af8b5e2a04555462b828a1c34550439187222aa22e0cd2d1a810bce55285ff0b81096612c82f3157918a648d891d0321189e28284928c4b2a8440486208be717cc0eb462388860082310caa1134a17fc247461f9342263a30ec0d90149186e69b85cb1a7105d60ba87431549029605284848c2f030c062818a8c27395c7638e671d720a4c308c5d11d51183e29a81e48c1b1ffc51a846c8c132c441d446078d461a840c842d5955a0b542f64605825e2b9c098460195561a8c2f245f1879a2c541e545ed955a0eb456d83a686bb2aac292835c8bcb02c405685e5155517ae55185e981520f322f3c0a9154514063fe86510921024604885008bc32a9428d85e08bcb1fec292848a8bc7000c1f381928bc3012c0ed45df90be127a0fccaa703f22b540fd45dd8d1a26944c745db90fa13f2177caa10bfe0bba2eccaa502ea077a2ebc7fb1002077225bc0a9026105d60ba84b7155d159e2b38021072a064a065c0cb154516c61328e068acf2a8c09e809f0269050e43c89a5132105060a081431579158e5528511155e1d0451e84728963029c25844b59566117a12fcaaf107a097a1d1caad07462c841d2419f833e0652214c46916aa1172131c263096a16c2131caaf096a3aec26d85c30ac507b625a842904c6383470f8e070acd07ae0f68cd9154e2a94662859f03d6338467a45d5896a158a268c42909a10cce2148332885b07b421642558b2a0952144c59505110a3e2ca828e897f165425f424d83da09320e1c1ed03d506d60e181ed036907a60f681e886db070c0f6836c84f3070c0f682791aa1099e0f681c304cd096e0f681c304b5))) (q (q (ReplayFast.packedGroup 6 0xf3200fc025003e04c2176caa30c2e062c02c812283072a9c0d5852d05da0fac55384ed0326060c0fc4657864a195a396c201030207ea369c617007e1b4c0c54057954e06ac29a805682b3047c0ac819488a32a9c29a805f08a1087e43c821e806700cc01483cc807300e401583cc8c132ab430483a6802f005c008809f05c60f32395caa10ca22684162413d87b6027c09e80c08e53187c2168ce10d8e126a393cec7054b0a7415247258bfe28e43c044618f2e1182286c1ab0a4e143427f47238a4e13fa37fcde90c821bfa122c8f90c6d07866928244825f2a8c051812e820f078455241038206041c0ed44fd8316138c337444795463144287836c8873375422342a5854a10e41968a8104e5119642e84fc842733ac6768aa704261192390c181086913a61b784e88e3f0b8c2f64057840a015c1aa471995522acc22f846b1562194e3298aae8dbb243436e441984321c62161c0c5006904de20c82c3026d195e02d818a87e319241f8445185461142099c1331551194e532814d955e28e432b409d954602740a64465841e064a145c65308c906f60dd828b03791c6e15182e4837306fc0dc4719831e079238ac5970d8d1af6551805f05461af2388cecf05391c3e557873d143611fa386c3610a9516062c08abc887b160421e4679835619e2245c7fb0d06122a2e0cd190b8209722c9c7470b251af6551843f0d7906e60dc818a8e0f299439c86510ffa1ea2382caa301922a8c15180a9086e159a0f7caa308a607ba381c7fd0d1a122a380cd4104d51b7e31f86de8dff37d40f6ce3b03d909ee550868904f505360a681928df32a844d686f88b3717ec247425b954230ec12d40138026166a347cb710d1d166e00880150b351bf670584c683db37541328ddd1c16131c0f646fb8b522aca37cc4210389111e6f48265088d0a2e5aa846884c30a2c13046ed8dda2aa237bc3830ded120643b887b0901053e0a78c668def10dc2f44151818e054237ac4430bd11bce5178a1508dd04de06481368de329ac0d246ef8c8237d2259c22b09651bb632887fd02a90a1614281b68dd711e41c680a5856602922adc95f0ab5176e28385db03211ba622981368dc70a2437146e786e617a20fbc5b90a3607da36cc1a90db11b6e19a86a90db517a62c485e889030644283873907090da62c4822906d10a56399848084e709cc14a46e58bb2119a371c293059d115e071845684f72a844d685f50a01071e55487950ffa071a0a8c27b034e0542370c0cf05191b7e6fa86679c161aa22bdc0a3090909c655581a704e11046362857b0cce104430d837484ff375413f46dd9376199223ac6ab08e91a9e7238e568b5b10dc09ac0a9026909fe13f82650d8912f655684250b59087625e821c8437086c10e44bf897a12fa183c21b097d0a2e183828a84e70c1c13944c78d4e131a355c6a71c691aa63538e32849b093435541e983d21aaa135cd5b04d519c667b86a8841b083455045f18be219c231dc38d156510862108aa08bc718ec2f14695844a1a522e1c45f15650cde19b8ab2817302e42e143bb87762ab2356c6a51541124e2498ab083130624553406380c2018a0bbc17502ed0116022813f040a015403c42558d5a0952326caa1135a14042fa868288970dfc244832284f32a841bf85050c9a1a920f7caa3086e02a40f7844b09f107be551843715460a8c05481ef0d01091613c8254813b2a8c0a4809c847b08f401682448937349424d45018a022a82359cd371a720e7c35946db899239140d48e570db318cc167ceb115622abc74f837b059d1b5e160857886a70d4c1f1426f95560a64112826e8d5b344413c41e183c22b440ef41eb83d61aa22bdce090d59026604c857a8dab0eec5948578885710ac55e4151853e09d20a7cc65029e054211bc23715451b4e04580a48da3181455146bd8d7a2a8a2d2cd371a72094e12985a4825f0a8c097406f95661a14115806e8c0b02a4151860489b702f405b80bb0b910ed669b8d390c36095c12983f4861b3ae418684db1d4a3a841bd83b48497018412546cf84ee09d2366c225066d0436086849087930bd41e44565998a2a945538cd90b3e15922d8c5b10d591b2e6f886c483db37a413281ec87a30dbc08e83d08d93356413546c799ea1aa2362ce070d5908de15182368acb0a341a94369830e10d2111ce3b06d2088c70584c90d4e06a471984d71c8a1592361c3531a351afe1ca83c704930bd412443e986a60fa21d7c2e3075d184e282831483db37c40f645658c2617521d7c3d1079a0ba41d7425d9aaa0972255c0a90cc111d672284cf09c206a431984d70c223ae41dacec7053a10e20a8c1511579026e04d8484859f135c30885650ba9056e2fd88b882a70164062804082671cec3fd815308ea17dc0ad86830955025e1da82ce812b2a8c0548097024602540a04097954604cc04b86048d7b02a43024097812e0502223c411088d1aee3028aa28d732acc22f43f1955229941f846b79a6e095c69c43e1828e0f8406046b5955603842bb46b38f722afa358c84b07711a7e2c482408d17089c112848a8bc71a341808aa2821b043416241ef83de04ba0e3c65114ca071a2d5c9a109210eee32883ba8b4b095c0c943e787da064c72683e71c9d088e7268e4f07da178c11144218d1617d4248437781c62a8a196c4210659) (ReplayFast.packedGroup 6 0x110413644178a6609b200cc4170d95005600c8014846f2a8c02f82368d770e0c38246b185f20d8c477466b94ca1ac226ecaad06e61c7a0e9ce3b03a5098e74f861104c60ccc72f85a708d60b3a263c46b156511a62348b5508b912ce7138aad09ba12ca23ac2651bd2375431f8df51c16131c71d86ff1bba37c43628475150216cc555462f8ea62392313caa10bfe046a304c627156117be3178ab2803b2a8c06382bb00390fce41e819084c73a7c752835f1502098a1f7c3f307de17422dfcaa10c960bba2bdc05f061d075e2f781d68a032a843468500871f16fc1c7451f955e1ce428f4557827a0e321dfcaa5016202b451c85f708d902f605e866a85d32aa440483be8517155c2a88608844308842bd41f583ea079200ac01505d20a2a26cc61109b106be0d784fe8d2f1734364460f87322cca2d0c319166514f60d5860e86af01841ab82f085230a44367452188861aea01bc0370b12148221ec53d087900b6050802d048514861b983ae89871a5c72641b784fa168429081b68983130426186311be91e061b9862f07750a3630f828c82130424091477f8d1a26ec0a1477d858e056c2da477b955a07141dd4779955e211450c846e8eef34941128d111a9617023bac24511f217ec35247638c521d522b2c37f0589126e0f5849b0aca187a3b0cce10d8d19960e286648ebf1b241128d4a88df11bc557449b893609741128d4a8d9700cc2944271844a09c22d5c5ab1541195632a8aae86a32ab44868350879b34c46a2403b9bd20994365402d805a00ec1e6475b8e7e1722253cdd50c7e129a3acc9a10e8b1944360446594fa1192252c4a515451b6e7138e3b1baa09946ee8e0b1be21aa43a244a79d3e37a41328df5098a1b6a18cc535063219e2252c0dd01b20e34559449988c608b42528498892f118c0c784a7092d1d5e2358ab2806f060410080368e371ff438d4755934a0d1236bc6d715491d4e07588ee8e8f2a942ff847a852b1d1c14a47518a7e151230ec19106c218723a6ccc303a233123a5c53d04d911be2378b5b08fd1cde4c88b75131d1cd63a087808b6f26942db4731871a2aca396cab308f211dc0718aa28e531cdc20646db9c161b6a34bc7311c9d0fd634b83f50c351c9e55682e30c111c6e32586ac8e0f2a9429282f394721d041794703913e227423946f38c8a124236ccaa50eba1cd236bc5ff08e50fc655487fb07e11afe05680af02771a6c4dd88e4825b04b409d44ad955a15bc25646a596c622e209dc13b0781196e3a0846c882337c436284111bfd18e66928d2c89b33ae426c872682df23940b788ec8b6f0d844c8428b86e60b8c1e941b383660c842db40e181c20a2a07ac0ad06c203d20fdc059154d00de55381fb15b207f2015c02b006e08fa24fc19110b6127a042c06b0102021455e461d8c520a1215ac2b50dad175602a812286630cc401f4449888211222cac091039116065b188bc8afb18e40d88ab30b52089427385e3154115ce29385331579120e767846b059d01ce03984828a47319c04e8c6483af182c0eb44cf9d3e391c26785150db113f67178e47099e06a426b865b0ba9008e116802288231b1420889011bf912ce1a18e5281eb1d7c29140ef81de03d41d244b18c3a18ea01ccaa30b1202a41518395026200e40c9448582920302240c68d14fe26fc0a1446d954a14942394465935a297c51a880508d910ae18f867884a3094445f44278afa16020b9caa502e60804083440b845208ac19244098bfe200c3604407858e0b2a126c24d19d607a40e18cc519862c146764401954e2a940d6876287a3163c53843b98f2a1c1a1dbc551076d0c5e2408aae826f0c5c09b413382662a921d0c6a5154106e60dc84fc84cf099c394432f8e362a9a194c72d154d0bfe4e98464850b274c2ef42138e062aaa0fcc427050907c63798aae827b0df4259408f811e04f20a6c3290ae5016e195805a826b07c4726406f88560f42008c0150022084a032c0a70e961212031c135154500ce553840908160cbc1988753064e0cc41978aa708021024203840b110a2acc03785890a6e118c27b84f3071a11ac5578399014e1214558874d0b2a2acc2c483991552029c242809103322abc2c484b101220e445588aaf154e267c0a6884b07422a941dc84df127e00cc1ca86bf032613b417f818103f20d54032806289632ab42588aa1134a1ff421081910d061d423a9caab044215d23a8c7390561165655182a30b291d3e1518aa28e9b1194108891b155a1d2e1cb83cc8e930be41b182ca8b2b2a8c05485948e8b391436286e28e7b1cf455646e39d3e38ec27081d30dc5122e55584158a4a122a207c415081e17423a1c031005208fa1f6c2d9074907c672783ed03e11cf616683a48e770e441e04735954a1cd41794251967e22ea0a0c2bb04a2050220cc41903eb2bf40fa42c58ffa123c16285fb0c96141239bc18f03c90ede55483910a9a0edc3e082428967022c2594733954610fc09846f795022aaa330ce47099e06a426b840304c20cb414e865b9d8e3ae430886330a2b0d0c72b43f187e22aa21b8caad06e20b341d540e1947a145203ac443086e2642010caa301c210dc1c182990cb61bdc054802100ea19840c9402383e60b7401181928e6325944b68abe8bbf20f42ef472f85ea21841e547298e520972012c4431376)) (q (ReplayFast.packedGroup 6 0x1bd42f6478b955a0e4428d82b102aa05d43a081070d5a039409085c908c51e1e1098aad0b521a343fe873a8edf05d43a08b5b020e1ab43a5c0e505f510364ea840c8e771a2c19b419f8ffa2abc05a8788800f2acc003819f0ffa02d422f8aaf155a1a3410c80610356165427783a9072226943fe81c90c9619141e0873f0e720d84365463983560c3a2cac5c706960b740c78ab1045a16444308487929a12520cfcab30ffa2ab40cf84ef0d1a1e1c16b8aaf0b2a0e440d5800700c207241e086450e72121c06a862903220e2c0008ab0890f2ab40cf84ef0d1a1e1c16b8aaf04261dba1c5c21905c9067e0038ab303560864030830f13760d2c558886105ba08b42e3818f0d1a1ff40cf8495129a25542268555090e0354283849309b6286c1c5448784261dba1c5c1c90122192c0ca80030c5e1c9c34d839102520f020cfcaaf08bd001e0038ab2816b0864030809105d603cc0808122800f001c3c58aad0ffa1ae455780b509de067a05ac0070f1606b410c806106962ac43fe80b4833f26940e480910c9619141d48391078204a439f83610d95001e03087fd04321a343c587d70f1e2ac43c88ab31666117c2318d4b1c7634e455683431c4e336468881c9049a02443258007040a080427786730e4e1e1c14583910a9a0b6417480b91df207ac10d85cd1a321b2431c867509820cd4264819f03ce08f20cfcaad0686389c2d0838b1d3e38ec6f486ef0cce391472b82890e95001e03082190f161a343c787910ffa0724322864b01222acc23b8b3308f2117c231851b035a0b74299852709e63b3c39d821900c2171c0c7830f05ba08b426d8de90ffa0724322864b01223364688824d1d3e2ac428d87d71a9638ec69c8aad0686389c34683db000e067c1d182d91df21e4c3cd8219090e000c22682e28f3707ac10d85cd1a3213143648639066a19d426486ef0cce391472b8289059e18cc72f84e915451cee3c383a90f261cea3a5c42b0e951e4e39f87928f33162405082c70be11e4e0ba80d51562141c03085c7061e0b740c7822d0b9203943b58129020e064434d848f000225ec2f6400781aa2ac40e486450a0e192c1c8856d07820ba408e817502521cfc003810703221a6c2e4885d01ca18bc18a848f02fa14fa3c8caaf08be2aca3c7c1ad04320b923c5c213034e1e2c558821900c20b922cac59507511e3622084310cd91e2e55982130f16084c22f876f155d1e2e0d387fd016b117c55781c90c9602444d28463155a086403088790d9602d439f83c107220e941d482d909de22f42e382df118e063c309476f8ffa018423c8477039202443b781b303fe0e040c5476f81c62a8a04dc1b30136062a243caaf032a1414387876f090d1e2655682d70ade0e923a5c74b09051e1e3fe83a703aa0e4425443e5815e02c41f247859a721e6c554461388be11ac3098aae8ea705143ac474b9cbe18ca3a2cd2d04b9136672284cb1cae06a431984d88e530a2426c45ed90ba18ba2f3cd4b154e2a942cf81eb0d8618e412e43a7875a17b41d38aa1012226d43fe849082e72a9428981728bb7110c4dd85e707290a663fe8744805b2694356838f0bea18a432285da804308945518021053210dc0164591934a164238fc36909d1019e20984e880a7019c02981de829b1c640a68aa48543162c15041c183822a9a354c6670d5218c63188df08d131a243fe868a8ce32abc3a08a61146e19520ecc74103b117565528a390dad04fe551813f0ba90f0e1e1867119b20a320fac1f5154d0976688825d1a4a0fa22ebc5d70dc90fbe1f784ec8d3f0e441cc435f90ae172c34f430d8d8e165c067428f851e0c341af420f89da064c107843a896f2a8c15184b68acf2a9451c856687cb173c40183e48e37183c2e645f7851a0fa22b3c5f70acd1c164dd891d13191ade2ff89a511711a5e5578ab308bd033e067867119b21b82347caad1096299434783ba897312e434b448987c6183c25d85cd0d6d00de01b8aa686c7275439441278f6e048409387bf157e0d8c24446a99c1a1aa2355ce0d0d55190670586aa89831904260466b8c8237da31fc63f098109ae6a1826a84bb350c12e424d849a347230fc24d1a3d002e126800a83d307a468e460f83d2347a1f1c1e90015032e06583e2885b032c68d43c38c3e0f0a162c61f0859033e06783c284430b1455040e181c22aba0dec1c1037900360068220893f1a6c24f45e58bca2aaa2bdc66b155914f629e8aa686df15ec553427184e22aaa00cc36f0031112638d8aa085430a84224460d94c2183207ac0af01e90e26559858904560e243074357845a0d5a1c7c38f154119a63078ab2836f108c0db429593aa0a5217fc87705fd02f605a80bc850b21f448d82848b2321e42c8465b8b9a1b222f2c6890bc9159e55287fb0cb5086e66c824d03d6159c6a5821b0cd21b22302c4370c091a5e25d86968d6f1b2410d46978d2e086a334cd1f0b990fd6067842c80231adc008866907e9159e0058d1f097506d65518c510a1e06d2034caa3019210dc2c480a90a6e01a42b346ff9bd237c42d84663934a1a3439b443b8cc62a92097caa3087604ba0d7c51b035d1b3e0e68354888b0be455f8a4111dd10665538219031e1062154c2a9088a1d2a097caa300be04ba16ac2d515590aee0b982ba8d970b1c2c0877c85ab0f5c16a426d8a66) (q (ReplayFast.packedGroup 6 0x42c346808e813716243a1408f872212a404785890142095c1208550811f13b4002874b074101b655682d70ade0eb2028c1a7042500f6559821900c206ac2e386391bd2146c0038603155a0d0c713859f19b21ff401e80911df201443eb876d1a9633140f5821b0bb2187c1588d11094617340af86c9051a179c26086ef066a01b40eb8d251c7616241f484c90cd208cc69b83751bbe1bfc35481d31c8a1454149829b0d72014a036caaf08bd014601e80910356001c3018aad0d1a1ff410985a900a20e4439d40539d9e098a028c51b0bae0764233403d843201840d582dd045a0d2c55885c7031e18e46f4800701ae02fc55683431c4e167c3468cd90f122abc77c80510fae1db46a58cc503d6086c30f8d110b9a1b2401e864b0c8a1abc282850709260c5414684db1c76234c46c88c70bce349430d89911bfe130437783e90b4e3b3c19a866706ea1324722806c807b086403085c703560d2c28d80070c0602fc06b863905ba08b4028876d03be00f4029878902ee16240bc82a70bb22abc556868d0ffa02dc25183a90e7a0e24334815f07ae09240c5823903ae0f1c0d98443080a050a036cddf0dfe1b8a028c789155e2ac40c781ab0c061a343fe8213081a01441c8806d0c96191428281910a0e161a036c7890a362ab4372877303b2195415883ec80a316a439d8aac800f001c559400982fa2642003c007155a1a343fe806100a201b4003815f155a1a343fe8061033e075c102820109de055c1c8856f011e035404d80910c8a1e8c0ea867305b2095c0b8800903560e2a04dc0d5155a0e442778201040a146c0d5815f0d1a1ff415881750ed60a0c081408f955a001c0af806d033e075c0ab84ef0402081434682190ffa0184109872d0366034c04887a303aa19cc1b882d903fe026c0c4808e81a70e4428d821900c206dc07282fb024600140a484ec80a301444d280b508be0e4455780d309de0eac16c82b701aa057432586450f46093c1568ab0856f2694557868d0ffa0184109872d0b52031c32587a3049e2ac4345846309ce127424780e50a09093e0d5821905c9040e556867304ae040a0ebc1ab0d1a086403085c706960b740c78ab1045a26ec4308495129a29b44aa81870aaa075c06a8507092614fc11d847703dd075e558840d08c61a6c249853f133101b60038aad056e06ac003815f155a1a343fe806d02ae0e440eb80d5049e024415881750ed60a0a127c1d701aa2ab403681570ade0e442778201040a067c28d81ab000e057c34682190ffa018433983ab04ae0b640b881030c8a1e8c1278008856f01441c8856f01a6018413b42ad8a0e191c28280eb10f222f20aec0d50ade2abc15886c10ed61ce40728401049610bc3b340c7934a1a3410c806105d61b045518145018e048a069caaf0ffa02d44d281ab0d1a0864030834b156221e4069864b0c8a1e8c365815d0c8e141c0cb80d50d12084c2588aa281a7055436081210d9501463fe80b5134a06ac556868d043201841d483a509de0b642e3834b05ba063c558822d10f222f412288c71196050c22685a700660b8c19b846308ee184c27c834d01a60142141c10b09220afc4ce80e502420bec12580050c2a13b4156802f0e2d042e08585e084ef08041028aa30f1a00e2004cab10a0e002424e424f83560b92081c1710ffa0ac415f81750ed6040c05080c083af2ab403681570722067c28d868d04321ff40308213049e02440eb81b6849f084c556806d02ae13bc1008205033e146c003868d04321ff403086730756095c16c8171036e1e8c04781ab05c9075e07282fb000a13b401784a50245023e2b78391156213bc12b817102be0024231849c80132a8c04f808f07c2123c33680090a7d06de15882bf02ea1d0417b4171890a027c5514157955a13bc003815f0d1a08643fe806107520eb425e809105a6124415f84ed133a0394090814902461c5c252871d04260fdc06a824a80db075c0db80d50356086403082dd045a0d2c55885c7031e067c28d8007155a1a343fe878900da0e4405b864b0c8a1e8c2838157045a063c06a8ab10a0e0e440d582190ffa018426d8aad089a0b8c00181590c8d055e0ea82d9017217240758aa30b1202a443c85f080db1e240db80d50356086403082dd045a0d2c55885c7031e067c0038aad074a0ea416c806d0c9619143d2850709b602e40ca8003089a1c9a036c0d50356086403082dd0a4e14cc34687fd02e2167408e806d0356113412782e3056e055c17541718356086403082dd045a0d2c2e3818f0d1a1ff40b8851b0ede118c26d417188ce296c23180d50356086403082dd0a4e14cc11685c7031e0d2c28d868d0ffa05c406a821900c21a343fe806d0b8e06ac226833704660b8c15b815705d505c608e81f9057e0394090824b0c1218640b8831307a1075e3fe80b4816f0354158876b0e721dbc05b824b05fa1d94200406d82be01b41418491057e267407281210e2e092c1fb871c836f06ac10c806105ba08b41a585c7031e067c28d8aad0d1a1ff410981b70122075c158876f08c6136a0ebc5a9155a1a2c19b41b7833e086403085c7031e06ac1a58ab1081a084c2d48aad036e0b742938533045a18e4003868d0ffa1e243c383910f16192c322869b08c6075c08e827704321ff4252868b04e9075e0ea82d9017217240eb81911546) (ReplayFast.packedGroup 6 0x2ab4014856f07222a043ed8d4b0002000c00d84ef040a06ac3ea8a7d14fe086403082e5156208b41b1837b1d62375466c800b1a22093425d83071d3e269477c868d0ffa099443c88cf11be238c5208de9098a118c01588cf10f2269416c8b6303aa0c6c2dd84a901ae049c0b6402b9a4a37a466c824d1baa3b3c122854b0cfe09441da81eb0d260f3468c80330d9234b472f89950d2219d431481ec805300046ea80070fb6352c66c800b0ffa2ab400184ef075202d42ff81eb0c3e12ec18380d7017e0eb416c809100c20864540801b03563be455987d514fa29fc1a18e270d1a170c19b847708f2072424d85cd02be3774364866b0d5218fc19a84cb005217fc24d821900c20b945588589017e063c0f38239081a21e404b80250e5e00ac4d28ecf10f2238c04b80251bd2094436d86930c5200cc4ca402b84a223bc20586928053190c044401b8b862aba001c21900c2001c0d581fd030e00046ea87db1a9633645568ab300060d2c558856f155e0dec74f85690ada18e41328de91d620b7429385331df23b3c54084770aa213cc6928e270016344412684bb060e131419a8aad0b3e2a8c62881ef029e1b4c1fa8e5f187233841b686c70d860d4c1f4825d0b9a09ac3778ddd0cce104427e400380021ff42e18aaf00c2086443c81ab03fa0b744d28ab3089a0e240c3847709ca0e340cb8003012202d40e480d702be0222001caaf155a0e8c1d482d907ae0b8c2a582470036077c170817b02ed00060008203040208145568007156600ac2b4856d1502146c34682190ffa01842c4855108f2000c55684ef0a3606ac0f384ff06760af40ea83ab0116023a001c643009215cc27984ed0ce60d9416980b50c060d1a000c0070faa2a040d58029156611ac558821900c207f40c7840d05be2ab4015856f0722146c34687fd089a000c017800108c6192c30585c90a0a1cfc323402b800e2a045598aad005613bc1d682d3067613b433c81e7013500ae0038a8103562acc2358ab1063237a401487d50b3e086403081fd031e00ac206821900c207f45588a8100523be455987db1a963b3c53e8a7f155a1a3466c87fd089a0cdc23184771a2208cc27c8d37008606cc0168091016a03cc025402d9c4e09941268d25079a002c25d86c9043a131419a8e9f15622ab41a183a307521c9c169833f00f203b46288c3907ea338436387770dde199c265804f0766218404e802c809f38ec7228e570dc60a2436282cf1be218cc6ef8e5f06ea10141f4852306d9012e35688b3115a0dfc2374049843208f201ec0d7057d00be55682b1039205d40ec876f0092041c00286ad05c619cc1298170800706ac235851b01220ac43b784db08c500062c4846b15620c6455680010c96191428381910d36217418a8505000617b4171867301420092000c1ab08d62ac428d8aad056205d40ec85d9009216340258043009e12444be838d000219f2015cab308bd00a65598aaf08bd001e55980290ffa1a3401e802f000e035c05f8aad0722080405b8aaf03ce08b44d2821900c214b429a853310f200ac2c481e704321d0c276805108ed00ae015864b013e04b40ca82c70ad609da015c589155a15a42b682b103921ce455684ef0406081c01584ed00e2176c4c889990c5201ba015c0a104ae00ac06040298d1a00f455684ef134a00a41d684ed059201462c488790bb626442d380330e3e2a8a01ec02f045a0144003803d0bfe269406b8603017e2ab4346821900c20d2c0fe818f00a60e442b78879013e149c2b78aaf0ad215b41c887fd0562175c0aa81750b72078c2da80bb041a03ec04a409f955e2ac432586450a0a141c3ad86468113092c0f7842f090220742574053843201840288cd90016001c01e85ff03d6187c25d868d0c7237a404485951c7609946ea8aad0686389c2e68589097e131419a84c90d723a7c77c866909361d7c6ee86ef0d5237c472286c51cae074c144829300a50226557845e80532ab41ed8029075100be10c806100a20b7404f84ed000a2ab404483910ffa1a3427781f5000e035c0c38101059200ba080c3ab03aa083408080f30245027e55680890432018402882dd0ada080c1038aa3013e19b421385a304d9034e012814281131a3410c806100a20b7455684ef134a0ea41d6802909da0b2410c806103ea1a342c481870bb6050c2d3803309d22a8a017c5890d1a176c0a185a7006613a4551402984320184014802f011102de55684ef040a269410c8061062216f42b784ad0a5e1ab4276814900520226551813110f201d2028c1ad00a100f6556803d09de001c05f8219156601b455780b705b20b4c2768089045a079c04d8391033a1a343fe8589014208fc11e82570d160f040e4887902521cfc322879908c6127a044c03d155a02dc16984ed059a13bc10c806103ea034c1c883a901122acc0c382bd166606ba069c03d155a02dc16984ed033a001c06b84ef156601b45578afd01a62ac428282d9017e051c1ce810b0c8a141c459846e82171ff425482570215051e01e8aad016e0b4c276819d000e035c2778ab300da2bf40698ab105b21ff41d4809102aa065423188b307f5027e551809f028e10c4098409b8432026c1d4410b8b120284120828a8207150459940d38432018417240b7955a00f42778ab3000e0eb41d581d515fa1ff4158877102ea))))) (q (q (q (ReplayFast.packedGroup 6 0x455987cd0f9e1e5c3ca821900c2027c00f84770105027e559821900c22ab404f84770105027e0008ab306e61e5c3ca87cd0f9e089c10c87fd00c216dc4d2844311be2a8c2c48471096e1b4421a87210cd2176c04e802d071e063c1c886ad017e027a00fc06108aa268434d81c51546264405f80a9003e10ca008cd2d002102de5518453025e062a05ac1c70dda0ad2050c1210391026e4d280bf0d4a19fa04acd251a5a011c13540118cea004412e40539a4a014a03dcddd00f501b655682d70ade01b432c83ee811f1b0c3a2408d8d860d4a03ecd2d00f900f6072803c8113039c06b847a80fb0fa403e4083954610dc1b484530b3101f6713825d1bba01ec208800880f719ac3544079955e28e43a085e506ba01be283883d08fd014e688855f005101462ff86f30915013e6928d2d0e0209ac00880479a220fa2014c25d002219d2000c8790001001655180a9000900265568e2709f9000655980010ffa00243ea80030b862aba001c003154900265518029155a0004552868d04321ff403080cd0b862abc3a089a50bfe28e41df85d500ea11ec3eb80e7049610bc40e804f0012169c39b8022801305844d28aad0d1a011c00484ae809f2a8c03a85ff042a0d7432286d10921012e18f841309d5011e551831f08261c7c23b4023896e168c2ce8aa306e617a41ec83d504160b740fe85730302052c01c400595622a8c2c48463044a1a0432f869f0482063c08f83c10a0a0d7c2e58315000a008a015c6290b2100a6559800100c21a345528549154608642ff801f0246030c062838c80071d042ea400190f22acc00089a10ca200a42f78003070e2abc22f4029954600ac559800113421944014844312fe011c559845e808f2abc31a86d5128217a2021c585030500a6551802b156629fc34680011342002c10c87fd00c200a4559845e80532abc019824b0052299453f868d1342002c32887fd049607142178739103a1ecc0af84ae805310bc4ca881d086e00a2019caaf1096299455181ab0ca21ff42fa827b03ee007c2358123156203ec07b865303b605d4233402b95661a3400089a100161944015824b085e207455180750ffa018422f8033155e071c0e24033933205f4014402b8ffa03542fa80c7042500a625786d102c61caa00fc9a10d1a1ff43a985008037185c091400b81ca035c14c4001955a0004001c37315650006000800307fe0fe403082190b31000e43c8aad0002000c0148a8100561f6c6a5801f136a0864030801b001600cc03d807d096d00ce55887d51502010c5518ab309de2bf4346844308822b841e289950cda0e641a4872f123a246c4a6804708ee2abc019819709f1002e6ea8cd90016167c62883f519c21b1c30f84bb060e01845518ecf1566397c1008205007238ec21f8ef9155a0d0c71385c30cb6129a024c62b0891010e55187d515022acc2778afd043202a42c485c307a6105c55782f50cda0e24398847708f2065c3468755123a246c4a680338ffa00b410c806103220d8c044849902c60882017c7410e4900ae57e821900c20b92014cab3000608041028001136a1a3403087371322110c01c401f955a000c1018207000226d419e8341083a108c2128ab3084e2acc55684ef0402081434687fd003e2a0453f8a7d0cf211ac22f86970a662ac4231866d0e4e0e9c048804a803f1cdc4c884430bd5006e07e8108800700044da8aad0d1a086403081ab05ba14cc29388790036020c54083fd15661624001401b8002006c1ff83f9005d006e0148061043218e40d582dd045a171c0c7834b000226d4556868d0ffa397c2408033003638ec00f8a7d0faa1f6c7678d4b1df2375443c8aad0686389c66c800b0b86344412684bb060e129c36485cd03d617fc51c8735060a22e418581610d62025c015401f8d1a018410c81ab0696171c0c782dd045a006c3fe814311b212542c78ab30432050c22189b5154621e40d582dd0a4e14cc22680a9096e00e436880030bb6027400f8519011a18840ee4033955e170a017c21900c21662016c0e50b3500ae52d82e88053018410c81ab05ba13c466c859f00022ab421284131cbe108c20e8061043218e413281ab06960b742938533045a171c0c78de9136a1a340148463000e1f6c6a58ab308be006c71d8e9f1df22acc1628ce10d8e187c55683431c4e096468885cd1a3212e436484c5066a13240d484830c66395c72286670dde19d46928d2c80532abc22f8ab280372ac443084870ea9001e2408ab10286183446c85650629000e10c844d13222a8c0548433004a0b8c0a5811c800300ac10c8007035601841728aad156600a42b7839115021f6c6a580010006006c2778209134a29f453f87fd10f23494019853d087a063c33681a1005e118c016403390f2099410c81ab05ca2ac46ea8cd900162ab45598d11049a12ec18385690ada15bc1c884ef0412080c10289a51df23b3c1a18e271bd2131419a80330ae6068401782450a960ed40f585cd1a321b2434886671a5a132c33a86db10c226ec477809703920f04325873f0a3900ce43c821905ca2ab4559856f0722269420c8463005a0b645b181d50b760ac4254877d13ce025c0d18126805f0e4416c8b6303aa0ac40aa84a913ce1df40af80970f7e0daa016c8791562269405c81f1048a172432584a9012e049a015c0071566) (ReplayFast.packedGroup 6 0x1b146f88ddd010633641b6409b894a139a04ac7fb14721cd2047c7fb1472149439a407d9542018401640338d421c12011ca651096154c4cf890d0a9e156c0b640158c8e05ac0ac400b800211aa002c46b00031a34002800100161bec00a802280172acc005401b871a138c27d400b80160184551808f01b6037c1c6400b8016001443c89ad1562018455186d1088601d401987df003500ce551800b000a26b443c80610da2110c4ca8917122a0a8c22f8aaf0e0e00cc0e38664801700144d6800b15622a8c22f827b0dba120432887fd155e119413c80530df219943bd86d508861b9a029caaf13aa147a016c6051545008e54087fd08b6123406a87950f2e0d8426a40158b4e2aca002cab30d1a00140308aa3011e036c06f838c800b1ff422f8aaf01ee2ab4030800515021dfc0a18022800f0d4c12e4005890200546f4845f0b122ab41b98aa318a202a41518ecf00a6167c00282270d3e0da41208ef908c611dc68880070fbe1a1c53e802d08c61ff455780f7155a2ac451c87410e4a11f406b810b01cd00b66628cd9024500162318c5107ea0f8c66c8ce1061a183c25d80530b3e117c3fe8aaf1d9e2a8c15180a910f200542c48ab10002001c68885cd1a3200b455182a3134a00140cc864505de102423b84790181001622f8aaf0e822ab41b98aa3054621e44d287fd01ee0004030800508be2abc3a08a39154602a41518053000e29f443c89a5090200543fe80f70b122ab41b98ab1000201f4556837308be162455880010ffa08943f281510d3e02ec084407d88ba149417f885d04be25fc3348389013a03b2002c21501d61494002845c805b33143708353003e087405388610eaa01f448e894d01aa00b422e809b044a233c2a3407d98a20fd466c8ce1061a2ab41b98aa301520a8c02980071a22346430785cd1df229f41f184bb0b3e117c3fe8aaf01ee3b3c43c89a51cbe00546f48ab106f63a7c1328e271d62000403087550ec6247439c802d1a4a375407584bf098a0cd403e8aaf01f621e42408a3901ca1ada03eccc50dc2025403e80051a95029e71382651bd2131419a8aad06e63be42cf8aa31cbe1ff455780f71d3e16241a18ab10002018471d84a7099206a416786331cae391433386ef093609743348d4b04ee1f941ac80bb014d048e1fa81e91a4a269472f8ab1155e0dec74f8265155a0d0c7138eb119c20c342e684b90d92131419a86e107d2020c3778667099600240d486c5059e37c43198ddf1cae0dd47228d390f0a38ec04b87b90c8e1d544dd893f0895042e27986d281830514176409d84520af2002c4a50009001e4d2845f155e1624556837300c2050c06988df0a4213bc083800680a72ab41b9845f0ffa2abc62883f5134a16245588cc30006033c06a8cd90c1e1b8402982270f2e02743348169021502763ef87dd0475014e3fe845f155e000c552875d01aa1d8c71d8ecf1cbe00546f48e9f04ca2ab41a18e271562000404e87e51df2352c68885cd09721b242628335099206a416786331cae391433380530ddd02763fe8aaf154a28e43a08089000621e422c85dd044a030200ac015154608dc06d80df0719005647081430a6a237447187fd08be2abc07b8589155a2ac40308aa30d7a02a421f82a301ce1ccc00a809d02460c54231409d954a18840f9809c824701840c7853c811f2a8c21b808e81ef07040d5800281d703dc5b180ea82172a94383874104bd00be3fe802e82131de4106864b0a85041e030818f0b8d0406116853511dd03f648d82fe81f721f448d85de81d703ac31b40f781d6056a072c8f510f22abc559874101ee1c1c4d2868d0ffa0394292816508d203cc31240f786460be452d864681e7089439684e6805b2abc346875512361c1c3bf8a7d15622acc4dd887910c2120400087fd037a26942d080ed09e62ac45578ab30ffa1a344d28001037a1204430887913761dfc53e875512361c1c2d080ed063a0c8427c8aad08f20af4551846315622abc559837310c2269434687fd00c20a8c09e81f5005a039c0c784970926163c49d88cf073608d410686470c961422076c51b155e1504231862f11de2294453889b08de14141bf864b0d81039e53e8a7f134a1a342b240e58ffa0854017c525005d035e030820906a9033609e8656818f02e4111408f95460a8c2cc40839a4a023a027c42d0b2e1b0a023c3f50e36007c2cf8aa5198610b40274035808e0dd200dc68d0ca21ff4030845f155e084401a8683010602fc57c81870eb216ac551814508ee006a01ac68d1342117c5578a650ca200043fe81bd08d2129414b822504ea0a042d580bf018e1a3432887fd14ca00042348225037a0a5c13a82810b56180c0308885006a03340cc863a819b0ee434d40c7932a0ee40e240c593ee11ba011c44315460a8c01140c18b120dcc23181d9155e1ff4334869f0562047c32285050a4a059c24e40bb8ffa035c2b180e50b120dcc346806108d208942388669155e06dc23b84790726024407181b30dd5029e2c48aad06e61a3400087fd08d21fd414b822508e219a41cd847708f20ddc2318aaf0b122ab41b98ab10ffa018405d8aa503660e34053838101220e5c0e4872f057209040c787c10c2502ee2318aaf1562076408f8505147211f204fc1530aad020e11386811545007e361809480030004559846a8003)) (q (ReplayFast.packedGroup 6 0x1c6c3648aa301520a8c559858906d2122469280371cbe3ac45588aa50b3e3be471d8063155e3a7c1bd8a651d9e014c0a980c70566344409e80c304563464712813f0e42090c2318d2d07ce0394041867510f2212c027825b1a720e7c0f88a7f14fa00043dc874880a73b3c5588063155e0dec74f80170d7a352c66281c318a2033c38d86c9091200dc72f8eb1154a167c77c8dd50c7e11d40418cd90dc1013e68880170d7a2ac41bd8de91a9633140e18c51019e1c6c36484891a4a397c551850f1d622a942cf8265098a013c3468c3b04b6336404181e10dde014a027c879198a033c6888d191a5a37a405482a31cbe005c552859f1a9603a429085db00aa169433a86ef009e377c1ba83e919b21b82031cab308bd014e6ef804f84ca00ec71d86fd0c8203ac7228633099a1ca201bcaa3154a2acc00b83830b4e032421b858900c60a8c05480370d760e5403481810a52143411f841b028100a652080de80230b14670802906da013c00840378b16105a003cef9155a389c1a1800701c9005e00b8ab1156611aa00bc017156500be01782ee802f005c01b85c315420014177802f954219143258aaf0d1a189451c80f500a6141c05987950eba1de42c9864f005d014e557874115421a3451c80f501ce01bc0c84051832214942f94037802e11c401b4043955e1d0411d899102ce26dc33884d302fe14aa01bcaaf0e8200dc550868d05de1894053864500862a841778645155e28e443c89a50b7e1a343fe800501ea0144283850310ba059c4c088ed0e1e0b1a021c48115460dfc03c82270f420634323800101ea141a00bcaa10d1a1ff44d280ab006e37a41628cd919c200a43078aa50b3e331414686c305560f8c25d8d4b0d92087413284c510f22a8471d8343002e16bc53f8a7d1df23b3c00285c3155e3a7c1bd80e7000e014c2358eb100862abc55089a50a02212c459846308dd010e71380e51cbe260c077401795463364662828d154a167c1628ce100521b0c2f38471155e0dec74f8ef9002e0dcc1a1803710f22a844d2860f05560f8c25d8d4b0d9208743468e3b00ea0da415185e900863ac476780ed1c4e039472f85a700cd02ae556872b0ca2043422f803995422ab432889a5155e00e42bd81250a09014e55080051df20dcc1a182651bd238ec6ea86910dfa13242c480250db611aa012caaf10f22a8434687fd04f61944108805301da19340c881c90272025c05580250595001e688800681df118c16588a5113611ba033c31f00cd03b655087fd0ca2071c37c86d480cf11dc03340179542269401b88790d1a2a8c03a83431c7609946f482c519b23384014860f154a167c662828d0d860aac1f184bb1a961b2410e84c51baa1a4437e84c906e61ff477c80830b120a8c2f4801703060f747588471155e3a7c1bd8ecf08ea397c2d386db0ca2071c37c857880870dcc1188042806f2acc55087fd08be2abc07b8589006e1c645568373004f14d4551805f087e0a8c0f9830f096e009c1d7405795421a3417789a501ea19141f9870c806f2acc55281ab0a6a2a8402b845f155e00da01ccaaf15422ab41dd865100a61be201bcaa300be10fc15181f3006e00e42f783ba81d738ec2708e450c8218c435540e58982026c19a84d8813737a4377809a81bf0b2c47584430791036e389838e81af377c6f885b0817b34e405e8d3681970e8c07780f10a61026e1328666806b006c559402d806a377a014c7150785007e349833908c61de200dcaa10d7a007c11280d718a230ec55082c5036a0c343078d110b9a1d7c6a584b91a322a8c28780611bd2006c5528cc3019600a4260846b01362ab47138335005a2a8404d8aad1546027a016cdd504ca377403d8df10d8a38bc77c8ecf005a397c2e184ce813711ac558801f1542089c00d8aa515461d043fd822b14ca0fc4108811f0a4a026c0a987308137267c51c8133043d006e6f4801f044a035c6288c3b15420b140da830d0c1e34442e6875f1a9612e4114822b154601842cf80c71baa099431f86910dfa026c5568e270cce006c55181ab00c20cba00dcd2501060fa46ee84111c5e036c72f801a81b73be476784cf0b85035e61d8aa119b2111a06acecf1df20d24253409b9542026c2358ab106f63ac461d82c518a22a840da830d0c1e007c1128d4b1a2212e42e6875f154608ac0638dd50c7e167c68c8ecf00c200b472f8ef919b2111c1a9825d08ea3a7c22f40c782a60e3205dc35b0f06130a053c9a30c19027630785cd0ebd010632487a8803f01042358ab101aa117c61d82c507c601042358ab1154202740538cd919c2167c363860f097606ac7678e2504ca212c532837b1d62018474f8653198a0a3436182ab0176397c5518c510d7a143c15181511bd2007c2268d4b043a099c26286ef1df2118c19a80c708e90356552865308bd02ee030802c814f018423883730ca62a940d58aa3066e11dc23c82770da613cc1aa409d80822a8404dc0610dba00b203ec99f06a101060208aa50ff628e43a08089077e2ab42358ab106e61624238869f0caa20f43418463002b1a7c00a4041954201f404d8d4b08d62ac476782651df2167c72f8e27155a0dec7588c3b058a0f8c030845f08ee11e474f8aa318a206d4287813d0c2e0334363838d1bd2183c02084bb1baa0c1c26283350e361b2434886670012) (ReplayFast.packedGroup 6 0x18cc74f84d1051e01b400a83328053180420a40258cc212b474f4013956611aa008cab1156611aa004caa3000a000c559800908a2016c23b838d09f2185c0668aad14ca243426f809101490026002800315022acc0798d4b002233140e181eb0e361b242448d2500520dec0128ecf1df2397c6f4826513761b7443c84c505962ab4713833511f223cc30d846b08be027c7588e9f1baa005c004803b00263772014cab3156211aa012cab31502002a00ac4390965004600181ab15662a045aa80050ff60044142805301ea1a0c017800500220a145aa800303562acc540805301ea1a0c51c87410ff608643ea80250a6a1c6422f8aad006e00a41048207040607440e581cf0e4a025427f85fd08c611e4192840b01160df400a857f0b0615342e8841f075201fc088402986de2a8a012c7d5000a0a145aa8ab31502014c07a868314721d043fd8a7f009e26ec43c82cb004a1c9404a889f06ce2474314850700521032017c0f308d214940cc802f0a6a11e41c6832500ba13fc0e88354805f00141428b5500062acc540805301ea1a0c3fd80f308d214940cc875d0c521da43a08a7f009e26ec43c8861059605bc47a8367112e118c23b847908be134c55182db05460302012c09702c20be452d83c0803726ec43c840680232acc558846a80072acc5518003154a1fec3a083bf000a009414280110eba18a430389bb089d004655280110e322ab409e87fb0e8228e4239804d00360e32012cab108d5006e02f81bf06560b0a008cab3154a1fec3a08003000a21e40198025050a149421d83bf0d0628e43bf850708da064420680290b5210a40b08d4b0e9e26ec430801b052a330c61d83c30386183c2e68d251df20dec66c828d07c612ec36e8e27155a09946f48ecf009e397c5518c510a1e011c10e84c5066a11ac7588011013600bc52188e511de15c4083889f114e067410b820f06ce37542f78ddd007638bc3308e9f0ade0b52017c86110f226ec257881d085e092c476816f11ca0b9c3a4809713ee280c18481a4805300144308879137600d447688e5113227dc2e1846e804b2ac4235401b91f2022447640038d7a001436e8e27155a21e44dd82651bd2336477c8ab3150229fc5aa8ecf154a1fec3a083bf1986070c51c804f1cbe2a8c628850f019e183c69285cd00362184001875d0fca014c3b186291a9605bc4768c3b068a1b24244801111f2009444f84c50136375423d83351bba02ec01d84cb1c5e391c28a863309a200a416785c280532acc2354003954a1fec3a083bf000a03f4341886110f226ec5408b551472000c239803511da23943818899068a170c48e86290a0e0314206401b95662ac4235400b8016006a012cab3013d008608c847a803b160c1544007954217ec06d4005800a11ac5594005800a2ac40108007000a2acc22f829703760894599847708f2034413a84e7154a16245588373010e0e3400e4021955a001c559847708f203441128b3309ce2a9422f8652803b021c0688297154604fc17680a90956016417180ff020a00741e5865300e10016559845f155e00843a08aa10ffa2ac40028aad14ca08444d0865107ca1a0c02083b903210016559845f155e0084231800716662ac400282250b120dcc34f8057066e2a8c0178007044a06ec23b847916662a8c22b85890152090403580e306e615b4037818b00960292010c2c507c633141e1860f09761c6c0038aa50afa2acc2c48225052e34940dd8b3308be2abc002847708f2118c55180e308ae02a4148823704fa34441208d191a5a0084037818b056602941c480310102012c0324021956608942c48aa3095602a455087fd155e2ac471d8dd5009e269443c8781097e1dd4010869f0072397c240834300522abc0278aa10ffa09e401240299c4e010c3f1810901aa28bc38086b3073e061447a802880cb0ec404c809280972a8c0548241010200c428d8007095601a414b81bb00ca0e5c21883cb0ba22af42b9804b07d6064a025c07700e5010e43c89a51322034c31182e2805f2a843468aaf0e821fec51c86530c420bbc01786d70e8e269443c8781155a0594322852500961204021407591ce2dbc475405795421a3402b8a390bfe16fc31285430eba045404a4039955a00e4395406f80b206ca034c5330541019e000803480c7215c4798234805321e40148748802f37546f482650dbd001e559846b002e018c5598aa300ce001c55883490ca5019e556809e80c7018c6ea8ab1000e005c6a58e3b1546314435e83f507c6019c559845e80cf194c5568e27068600646888e5f03d212ec18380d50d9217341868cd919c1018e03182651bd22acc2d38e5f1baa3ac455880071df2352c71d8c5107ea0f8c2388aaf1d3e194c1bd8aad1c4e3b3c1a18d1103d212ec18384c5066a13240d484d7054a3b1c75c86110c66395c72286670d221b242e6830d19b23382031c0170d7901566ee803a800f2acc003846a809f29f405340378a3207e2002c0050069004e68885c0800f2ac400b8ab315460da4151804f155a04f40098aaf06f63a7c6628c51019e344468c86bd1a96070c38d86c9091200dc72f8eb1154a167c71d8ecf000e33643704053800a00d2009caad06e62a8c55281ab0a2605cc2b782d505760bb416884dd0026081409f80f90195013e00b86bd1a9633140e18c51019e))) (q (q (ReplayFast.packedGroup 6 0x2ab47138022804f28e441e83de800f001c559401f8c8a0afa00ecaab0c7a1582003c45f1552001c557873f08c6009c2358ab11436191c1c88aa1003a1a3c2d78336803b2aa40158005154d001e25a8aa900562a844d28aaf004e2d5453f8a7d08d62ac4028801d154e000400f80071552009c015801d08d62abc558828515422d544d287fd0c96112409084210d060722003c463154e00ac013853515522a8455787fd01ee16bc00e846b156226945aa8a7f14fa01443478007110a1a4c23786770c8a0d8439c864707220cda003c02b004e001c5538aa1155211ac55787fd01ee16bc00e89a516aa29fc53e8ab100a2012c0ca805b008e25344a88366808f2ac442c8aa70a6a125c1a781e505462a8a00fc01b10f226ec4308449024a048438587090de2111200ec02b155200145534007804e001c2d78684800f2aa401385af005601545578aa1079e00740238aa3154e11e423b845300a626940008ab110c226ec178822d0ffa03dc00f80070b59014e554802b00aa0f3c00e8aa71562221402b404780561a34550401d954600ac5578aa1155201543478379004e16bc193868d079e2ac402987fd154e114407b82a30a6a007402d836f0d2611dc55089a50dd2262c207855d008d016e55780f70a6a007a02acaa90056001455340518aca2a82023c11b0ab20652015c45f15522a844d2802b154a202401385af155e012451c87410382178c2a486250c4e2ab42638ab10b120dcc231839b0a7100ae5518aab004e16bc13780dd01b20e32011c0470045009e550802b004e1dfc5548005154d009e2d3868510f2009c5538aa9005601445508aaf0d1e0154263805714361cfc231864707220cda02bcaa10002015c47c89bb0595015e5508001155e015c55087fd0c96269434682850842112434180a080af2abc0ca82e71282018a02ac75715610146554802b000a2a9a015caab15462a9c2d4857701ba036431d402788be009c5578aa914ca00ac13d8aa10ffa26b4328805108d62ac4346810d121a0a1431a868312b60832028c005154d00ae0138aa900562a942a4863d046e2a9a015caab0b5211e423b86991545009e0158aa1154e009c43c8050804f2a9c5568aa9000a0dcc2c48aab0376009a028c9a50cc61cdc555863d0b5215d2025c0511541008e0d48e2f0046012c31940538ad215fc334402b954e14d419385a715522a8425a8aaf15460a8c22886b50ffa001407b869306de13fc23b8453016e065c2e9802b039a1b62028c5fb0ab215142c0404d95421914181404985e62a92003c049000e0652025c3430d4d011e1a184ca808b2aac0718300808716cc37b404183d200c2011cab11d62008a01fc0d71c5d00ee08b82be8073187c2e640358a161c8a001c003006900de01b83c2806b2aac11285c480471a741bd80228043044c010402389ae00d2001c003155e008a01bc5970ec100ae346802a806b00bc7638273053a00b2019cde904ca1312018c3e3097500be77c8402805b3be41964027804e2a9a014c4630c25009628880e08047117c5594019815a159a006c0d9001900562348aaa8027173c0284011866a132a004cdd500a9000e00180090b4e2aca004caa315660014001801114ca004c425833108d6019c1c6813d1562117c23180b9002a06640d589bb003214d400488790d26008a00cc86114ca0bc411686930cf20c5c011401588d62ac4442832713760b2c47c82c100f9004e5598aa514720044425874114ca118c22f83848023000c00c8aac8017192c0e44009829a11e409b4003954600140128003156604f4004805b07190026001800500222acc09e89bb10f22184004853b001613d401f838c8013000c002801115661a546a5859f19b200243bf8c3b058a33843638015088e020c142860710f200cc351868318a204f40098eb10dba389c77c837b03560a8c2878e5f00523314292836303f60e32014cde904ca0b142cf8cd919c21b1c24484c5066a1c6c364809b1a4a3b3c12a8ddf007638bc3308e9f08bd009636e8aac802b000c0048011000a2acc0098eb10dba389c6f482650d2a352c3bf8c3b058a167c66c8ce10d8e122426283350e361b2469288791d9e21844dd8ef906f606ac1518e5f0e6e18b44d384470106026c00a822d06ae0404317844d11f623cc022861b004a00b40174015800600140088ab30d2a352c004877f18760b142cf8cd919c21b1c38d86c90dba389c43c84470106026c39b89a7133618b40098eb11bd2099424484c5066a3494767886113763be41bd81ab0546013c72f832907d60054030802505e205bc7178a430d6600b401d4015800a000c0d582a306520fac09a887900121cdc4d3899b00222acc31680131d621b747138de904ca1a546a5877f18760b142cf8cd919c21b1c24484c5066a1c6c3648d25050a00cc767886113763be41bd850f009e397c1aa82090062002c2d1859d00521a0c05f8c51088e023c0418cc501360954265801480533ac47138de904ca352c162859f19c21b1c24484c5066a1c6c3648d25000a0a147678ef915660dec0148cc5051a020c04d84cb002a095462840319c4e37a413282c519c21b1c24484c5066a1c6c3648d251d9e0dec16582f102de228444f8a430d66005c0478cc5051a020c016803b1c5e0092017c03b1c5d00567138ddf007638bc72385150cc2) (ReplayFast.packedGroup 5 0x2a8440485f9006e04643ae84a08037006c292813b081a063c340401b800a005c4308aa90b1200a200cc47908ee11ac11280051376005c4308aa9000e2a8428d81b10a822a9c551869900020bc2005c46b08f211dc11280051376005c0208aa9000e2a8455280190016221419082bd055e2a9c01f8aa30d320034000809100360b2a005caa1044a2a940d880070a3611e423b846b000a26ec00b8861155e010455485410cf6011c5538aa30d32002c000838d055e1afc29d8199001a220409d80910d061ce41588589073100de00289bb002e2184550862f006e191434d4029800a005c5508039077a19740144047954200fc553404195662a840028aa908be1a3c557403f850e1ff41384005800a2aca019c0070a3606ac2a04005955200cc5538005044a2aaa019caa3154e2aa40028aab053e06ec2d480330aee03741c6403d805e187a01dc08d04b900e63468645123a118200dc01b000d00de01e88e7022600ea019caab045e036413440319bd200fa017c2c5006e2a9a013cec70e210076767802e80331a3400e400f81620062006c00f0019008e25c80328037229c4508490802f2ac4559846a80271a6c009400b81ba01ba004caa1101217fc4d2804c800f2a840258039000e2a043bf85a71565001e559845f1d9e00c41328de9000e2acc1128d4b1baa0b146888041060e131400580bd154e336401b809d0d221bf45508aa90072012c00d8227155e3a7c0238e2708d6005c00087770012008c0138e5f045208ac29b886113760bc402a8aa280372acc558846a8017002c01c8349004e2aba005caa1006200e40038aa7009601444308aa90ffa089c1a48aaf00a600040058aa7154200c401c8ab30096001c0298aa900022a8c114822b00a2218429b805513760bc2005c48110f226ec027801b11da025c0054055954e06ac116810308ee0e340dc80590d9d014e559846a80a32acc558846a80972aa401c8005154d011e53286ec8073001c5558225156500ae5538cd9005500c6559845f008e00c4554803904f62a843fe8651135a001c1138aaf0d1a043453280b4808f2aa401c8005154d00e60038aab044a2aca018cab308be00c40238aab155e009e5508aa50bfe2aa43fe89a5004e013438340319542011c555804b156600c42d385af0efd00c6559800708162acc55381ab08be3a7c55780471a9637541628cd9006e183c01883070b3e14d47678e27000e11ac27f84771546017c6928039054613e41aa86c91a2207943a681d1039a18fc119828d093619bc19a8d3707d2377403d8e5f06ea09fc011404b808e2aa45558005154d011e5598225000d00ae2cf85f68047)) (q (ReplayFast.packedGroup 4 0x2a9c003851b1556000400b845f155e2a843fe81ab000a26ec43080251236004c292879513aa066c00d8015031e261410c853b003208ac15c4025954e2aac000800d002e002400289bb10c20bc45538005000e2a84116842b0ea900865538009000e0014550822d08561d52004c00b001100065508001098d0026559845f155e0024555401f954211ac000400d801a002c555401b815e02cc245400d801a001c55985a1154d0036559845f155e00265528aa100921d745528005002e0024006401989fe0c841c6400f84e6010c130400380062a9a006c00f0c39000e0018ab28017002c2d48ab280172acc238847908ee002c55180e3046e2a9a005c00b0082001c00c84f7154611dc23c8045057a0c84157800d01220bba00ccaa915422abc00c801b0382012200dcaa9044a11e4003800b03b200645538aa10bc62a8c23b8045003608b4349846b0002007c2a0803508ae010455481d908c6005c5578021143611f41c886cc8043001c28b829700822aa40ec8aa11012118c1128017015201a41b983370b1209041c8806b010a00940b5811d083a0b640ca81d5076d007e5508809000a26ec00b88610bf2043c010847b0eba23b408a801f0d35006e554846b1542000400b800b155e001414b81d9044a26ec43080750d7e239444086830036) (q (ReplayFast.packedGroup 3 0x117c55789bb10c22a84235800100362aac5538001054600144868e2708be3a7c5578aa10ffa352c00481ab000e146c00689bb002e218411680331486006421583eb0652221411580a31cbe04d416580110352003c35380310b12253434083750482125c69c83b50f721d4200dc8e50d7e04ec4c28683042604ac2434015801a2a9c00b8005155626ec430800105e200245538005000e2a84116842b0ea9003e00b845f155e0dec74f8007001200144dd886108d6000475884d7003a003c01680270d3a18cc72f842b130e14ea009caab154e00240d580070a3600144dd801710c200040098199003221e429d40138012) (ReplayFast.packedGroup 2 0x1552000c55080010d1a002c5554001956600042d38043000a2a844dd814280032acc005801715562a9c006800513762184000891d003e0084178400199b234440048013198a0a34692802b002a2a8c0068d4b19b200f401785cd0d920024553859f007600144868e270136246c01180171556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004040004000000000000808008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004040004000000000000808008000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004040004000000000000808008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 99, 107, 158, 174, 182, 205, 207, 219, 234, 242] 0x404000800a000004040004000000000000808008000000090000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)

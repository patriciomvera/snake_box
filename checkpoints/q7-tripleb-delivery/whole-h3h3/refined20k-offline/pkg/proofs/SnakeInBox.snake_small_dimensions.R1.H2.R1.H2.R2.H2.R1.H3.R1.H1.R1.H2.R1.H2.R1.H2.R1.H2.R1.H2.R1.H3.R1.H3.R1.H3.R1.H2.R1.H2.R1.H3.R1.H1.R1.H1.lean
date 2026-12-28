import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0x10f18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee35c69857)) (.fork (leaf 0x18624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x10e1a1) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0xf61d439833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc53837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7506a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be35c4b857)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11018f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c69897)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x72064)) (.fork (leaf 0x1622bc56831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1a432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac3182b) (leaf 0x120890))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be35c63897)) (.fork (leaf 0x13224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432835) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x18622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xee1d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c634c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4f01e)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11318f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722d452835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1161ef)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11218f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x116a2b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x20220438841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1722d44a835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1021e42c839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x73066)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda1a432825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c63857)) (.fork (leaf 0x15224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae34c63857)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x114197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10d1ef)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11518f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45788f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6589b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1141f5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c60d88b5e862b27ec4e34313952e2a7c5b283f90945058e0b1817903dd0c3e3a78c070ea10c36490892316ed0c2644e8b66860f2d6c40c82ec85d72a5c54f82eb16c90c0e5b1873111aa05ec16a430190ee2bac52042ff97fe2d8c36181eb115621a446942fd88ae2f2422c42fb92b227cc4e642f9906a200a17bc793162a1f2a17ac96303d50bce3c98b6a85e3084c2b4415782ae1b3c5b242e58f260b92177c51716d50bb65ad89e10ce50bae1f884a685d32d94216843500ea118c0f642e796be05bc264825a85cb2c5c3e542e387520e940f642e183562d7a16fcae9153a2ce216ec00915462c3459f42db922a307448c42d995b22daa16bca21144607aa16ac925123e07ba169cb630b6e249446b42d187e6147a167c123024a07b2166c513057f0d0c1a081e8857b0cfc19e81e88577402480c426184c2393215cc2611c950ade1308e48856b098472342b384c2391210fc21f1ad50ac610f8d68855f087c6b342ad843e3592155c21f1ac509061208d5c855309046ad42a784823562152c2411aad0a8e1208d54849b09346a042a1849a34fa14fc24d1a790a761268d3a8533093469c428b801634c212fc25f19b10a2612f8cd6850f097c66a428584be334a127c24f196d095612a8ca684ff0954652425984b23262125c259192d08866448221049631ea13dc22118ed09e65ab829884ef2d4c13f415996a60562139c9c518462722138c95913e6270a136c87314de22a2135c1f50c16253c2ff426782322d72131ce5f113a3982130ce410002390a12dc1a716bd094e043807e84a332bc0498cb0849b34d41018d36848335446a981718dc62d7c0b886e516cd087e6af82091ac1086e6908d1f19e62e9c67a400b99be002c12e825f1a36086c6648cd919d6002c12f824f1a36086c68e8d011a0633cc67a8ce719ae0984663421b9a16342465f8b9d1981002e131826704be336c12e8ccd04b632f412a8cad04a6087c120824d04a2086c0059017202a30f2005c00b1895086e10d8c5884a30944631424d849a31c2120c2411901087e10f8c9084a7094c64f426799de337a131c25f04ba093c6828d0719e633d466f8ceb19b2332c130ccb7195e2e546584221844231940f88c6684430884634425f999e081c668425d849e096c65d424f84ba097c127824b0442322c6468c8518f231ec63a8c690272319a12fc2591935097612a8ca884b7096c12c82531939096e12a8caa84b3324c0018c9484ab32840fa8ca284a7087c1278c8e843f090410f8c7e848309341208c6e849b09441268c6084a309441299015202630ea129c00b1891094610d8c56849f087c1258c7c843f090410f8c6c848309341208c5e849b09341279013202230e2127c00b188d093610d8c548497087c1108c6a843f090410f8c5c848309041259011201e30da125c00b1889090610d8c528443087c62d8221048240348058c328483002c62042218436313a10fc21f0442403c8068c348443002c621421f98a2086e5ab8c4c80172d4c61f400980122f94005421580122f8c005421380122f84005420d80122f7c005420b80122f5c005400780122ef40054005800a2e1c0034209800a2e140034207800a2e0c0034003800a2e04003400180022dfc001420380022df400141f580022dec00141f180022de400141ef96b22d545b941ed96ae2d4c5b841eb96aa2d645b741e996a62d5c5b641e780162d3c00441e580162d3400441e380162d2c00441df80162d2400441dd80162d1c00441db80162d1400441b380162d0c00441a580162d0400441a3967a002a0d0cb370015066e507800a8333283400541979416002a0caca090015064e4538006831f228c003418790ba000a0c2c8590005060e42b80028303214c001417f909a002a0bec6ff000d05ee37d800682f31bdc00341778dea001a0bac6f3000d05ce377800682db1bb400341678d72000a0b1c63d000d058631b800682bb18cc003414b8bfa000a0a4c5fb0005051e2fb8002828b17d400141438be6000a09fc5a7000504e62d08002826f001c2cf8004826b001c2cb80048263000c2c98000825f000c2c880008243000c2c780008227000c2c68000821b000c2c580008217000c2c48000820f15d400441058aca0022080c55d001103fe273800881fb139400440fb89c6002207cc4e10011035626f8008818b0ac400240c3855e0012060c2ad000902e61558004816f0aa400240b5854e0012059c2a5000902c61518004815f0a7c00240ad84c60002055c25b000102a612c8000814f095400440a184a6002204bc25100110206126800880fb092c004407b830a001203cc183000901de0c0800480eb05fc002407382fa0012037c17b000901b60bc800480d705dc002406982ea0012033c173000901960a5800080c7051400040618286000202fc0b90009017605b800480a302cc002404781620012021c0ad000901060378004807f01b4002403b80d2001201ac067000900ce032800480630184002402f80ba0012016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d7411f8053022914666ce87651b3d0c061808b6487fb0ff40f4411b82362d7228bc1f1115e17342d644c38986321a19ec33d1fb9144e19e8fda850f0a1c68a425184a232ca251c4a31985144646a8b628a1f07f45d582008a0737a43ef8dea8a033c044d18f0289ff37a43f28dea89f709141f08689022d13e64f083eb138a22cc0f544f7952e236a27ac8b9138913c671382451c4913be6fb8de9177637aa276ceb3124e3ad2275cb5b01de2e8407644e790262002265caa909962d9a272c29508b5138e031806104b5138602d85d116b9137e4f789c289bb0f4c17a827289230b5424881ee835f06bc5af44db848a20b44178b5f16ba135c02c825a89a705ac4168b5e899b16c4469424596c21334122883916bd133641e8b5c86eb0dd45b544c596be1b8421e445588aa2d9a23cc4d708f10e4e0f885ac85170e4c776425d8db21f643e7424f929e252c0f5411f96ba099c5cd811e849b0e9c1d18b7484833acc1938eb4843f271c61289c280171314266821f048209546a7824d0016337c1278ce70516086c67e400b8516086c12e8d011a32002c69944cd896235e2262cd7b1b110a862588d7684ab0a8426282871a32095412e8d02898b34bc1438d131a12342c6968d211752347a143c25519fe337c12cc22119c50956110824f19d1088614384c5099a095412c84c3044113361288cb4898b128c66244c389862d7464185d11909130e641805b190912fe71980071c6912ee73680051cdd12e673d88b91cf912de25b8b5d1e7a0f8479d44b79e76281479e44b5896a2d947d68a9b1f5d12d67d6843f1f5d0cf619e8fd903923f5a19ec33d16c90a267fc82151ff5097e8008009200509761278ced04be128c12e8cc8849f0a2425a8251049d12d62518cc6896335b45b0870d1add098e730826316ce0a5c72f42e996ca0fc417444ad80960b82118cde9046237aa251ccbf014a3302250cd1f1a421ab435381ee83573ab47608ec31d663ad47538bcf1d3d069e370882d05ed01a65af81a700d206aa24ecb630b72278418b449b840e07b224acb6313c22d8c2dc88b111a5124e14782c104c9124643888da88f73e4423d8f9289173e442368f92890f2d945228c19148d120602f805103f511fe0e48b6488fb14645b54479852a1142238c70d16c10726577853116d5071e0e381c903d111ae338823b01e5115e0e4807e80b7174c02d8b5e8337118c23281ec82ff066c0bf81a116ed114e209841103d105765ae868d02ba1a2a225c52b07f2147a223ca4116c9110e11d880088833e445398f9283ff07ec5c881fe887f12dc5b442c5858a129a21ec74f16bd10ee5b484a9179a128a21ccb67051a118c218c45b175a11521b2c33706c910ae4f789f916ed0cce2a78332883f25944e144178ee61de45bb432f80d207b217ac96505e900e65b087090f362002014c0390052105c5b1402980722d6c014840916ba00cc012802704ce0cbc08f402996ba2d8c01c8b5b0066009401381f10052047408f8b61106620645b089e107c2201420189c6882f2d6c4f089fb115a271a204cb6110321c1441c880288071e443c78401916207aa1f5c96307d50fb65b1818507d722c44e243e992ca27121e4c4c707910f9e5b0882f0f2620121f2c81910010f8e4d789a903dd0f663f58b7687ab2d9c446817b079f29d453c8b76879b0b5446a43cb9b4636da10ecde9043a37aa1e4c2950621047608e8b5c878b2d84382880886f70fcc1bd43c396d210141dfc4c9071506165b18181030a234a1ddc48116e90ede5af81b1175a0b821dac70907231b0c35e438f96d212845ed84a4871712845b443899f8208347e1438793c20e221c1c3f90a390dc645689ca868b3c041d58f0286273e447c98a7f150207ba181c3370a2d060e19b851882e72c14588830c82332d745cc8118814b02943148b5c82db3b5c77441639e92082c7a541459fc60e0a01ec87716c900a65b4838716d62d7c1978b6300722d6c019803d005200ac012802703e2051418d8bdd16c227844568819138e19d4139831502c2051c5ae8119048a0d14402878f0f2a07ac0c081870306234c46c8a9f05aa23ac29784a70a2e13242a8837116cd0516012802b065e2d7c1c38b6b16c600e4019803d0052009c00181f1062605cc0a28b6316b627844568314828b2d6c5b189e1062e2d7408c80a5048a2e645b08819115a19d446a8161123e07bc0bb816d0e12058c3ea814503d60604139416396c6235448f8163060505ce0b98b62870f00e45ad8027004a00cc197838716c627841c4c8ad06290e1e5af8b5b16ba04641228b610f2620641c2cb611009084e1098fec8707084c7f54363915a271a197c36316c600e41978b5a86ff29b45358b7686fb2c345808b7686f714ac28e43758a3a2edc289436f94c62d9a13ec27d06dd0dc636c8a5c86df21ec5b241778e6a05dc399417b96ce297c6188a6282f305ec0bc873086cb14ac28b436397362d721aac52f039614621a9c52f0a310d461ae8bc306bd0d365af84d105c10d2e3af876316ed0d1e7c884671f250cf67eb853d1fb10cce0e5851e862f2d8c4698c1f11a1084e7f382131fd105ce18b8b5a82db05b40b987308663278418a432f93c222b418a432d8f3a1e6c0f5432b85ae2b4a194cb6312462a4446a431b860e2d8218cc8ad05f50c5e5b0881905d9) (ReplayFast.packedGroup 6 0x3a8a2dfce8f1d4512fe7478ea8897312fc25c45bd9bde38122ddcdef1c1516ce2588dd88b5f37146ec45719b8a377a1dac3b51b6d15be6bf8d9685330a646c844f19afe364225bc4b709e217547af44b7896e3dba278c4f1056a174c79944f189ce174478e44e78976171c78444bb8566171477942b38566170c76f42b3854a170476842a584fe13c475d427f84c612ec752426384c609fc15282b31cad098e1318e9084ff139c13f85bf1c39139e26185bd1c0d130e25a85bb1be112d625885b31bb512c625885af1b8d12c61da84c31b710ed615584b11b490aae14c82ab1b25094e0fa8013057a094a14cc2a3053236021c4cb61031a139a175c2eb16d10aee1018a1d0f360ed2158c825042a279c54e8af916710a6e2b8829a849315c412442358ae208d2140c56f0501088611082b084a308846878251096a349a151c22105460aec688433d87120cf22ecc5d9067917761c485dc8c3b17642ee46199f1e3e7a30bcf8d1f3d18567c78f9c8c1b3e347ce46059eca3dea300cf651ef117fe79382b88bfb3bfc78a45fb9dfa3c522fcceff1e2517de77e8f128beb3b5c77545f39d5e3b122f8ceb11d8917be7578ec68bdb3ac476345eb855e3a6a130ce1104c117a670982608bcf379c6fd45e59bca37ea2f1cde71bf917866df8dd08017002c6d742b19a1e0a8a110c2b104423392158cce119f5097e7f8825e85533fbc12f42a19fe23fd213dcfef1fe9095612a8d98801709540058d9a84b309ec6c142558bc20a8415882a904b209546a645e184f6361a2efc27b1b09097e7f9825e84273f94109433d9faa0cf22eecfd30679144e7e885128bb73f3c28943899f560e222eccfa90711128e7d384a28baf3e94251440b9f46102a25bc5d51eb50ae679c82b8856f3cdc15b41639e6a058c25b8f4282c7058c7a845d58ba6175479784b71e7d17560b18f4c8ba73c642e8cf050b8f3bbc2e2cedb0b873b342e0ceb709e33a8425dc2631d190abe72e82ae855b396c15642a79cb20a9a25cce550549098e15984b90976394c1318e62897712ec73844b9897239fa130ce2304c10a76710829c850b387c14244bf9c3609fa159c5bf056612fc70c84f11c5112fe25f8e368b7f380c2decded0b77375c2d9cdc30b5f36d4261cda10963363c155c2991af90a8e6928250853312d425882ab0546351c6918298896312c46b844b59a1a0aee6708cf6849731d4125428998e6092a12fc2bb04be0a247ff425f84be401a15dc2bb096a0a247fe44b584be40121c4c3891f7e12d47da438987123f22251c4a31f7a12d47d944a387123f1a205c40b1f7612d47d8440b87123f1215cc2b9096e3d1a15cc1631ea90ade15b84b71e890ade0b18f52856b0ad425b8f40856b058c7a742af855e0ad41318e6a856b12ec73c42af89723a1a156c2ad055e098c73442af897639da156c4b91d090a9e15382ad04c6399a156c4bb1ce90a9e25c8e82854b0a9415382631cc90a9e25d8e72854b12e4740426184c20a942788e30854b12fc71f429d85720a742788e2e853b12fc71e4285856e0a142788e2c850b12fc71d427f856a09fc2788e2a84ff12fc71c427b84f60abc12c8d4b054d09ee2588d7484a3094415682a5053a3522128c4b11ae5092e14284a304a209fc125827b09850ffe2058b6707fe28645b244579f6e132c7dc43e1940a0f845ae42cd96d6152c166409d83ea027422b414d840606240b4814c8b5b000445a889310bd16ae0fa86050bfd01fe0fa808500fd16a65b088350ffd13965b3854b09c9124e00084928b4f07d405e809d00fd16963ff8b6087072dac295838286cb0d945b5439184060e42123c245048d09b6002826c873b0e6c5e4839c84d71e241354399873e2e6c1cc41198232047205dc2070175146e28d8b6a8a3b14745b5445188a22d9a2d1c007109d1686000885e8b3f083455d459d94862d922cdca5f16cd16665338b668b2f29745b340f381e62d6a2cac67316b5164e33a8b5a8b2320145b0458f90022d8216ec9f905b9099600082648b1b236c5b1458b91b22d8a216c42d16c90fbe101814c8417082c1f7458983ea01fa076c0ed16b503de07b8b5a81df03bc5ad40f181e22d6a07ac0f516b500de0f88036835b06b45af4435886a2d92217c42f16c910ce2198b6488b7116c5b3445988b22d9a274c20d09d106a60d48b5e80e3000c03844a989522da2253c4a716d112962528b688b0f080c35e4257800e095a255c4ab16d116165228b648b07291c5b2458194922d922bfc8d316c515f610a8b388af7235c5b1457995b22daa004c009167d15de5698b6a8aeb201c5b04573947e2d922b4cadb16d5159e56b8b6a8acb2b545b54117822e2d7208ac11516b9145628a8b6a8ac71a3c5ae456183ea17fa2afc68b16b915763468b5c8ab7200c5b0446f8ffe2d82234c0090b050a7e234846f16e90a1e2de8b6284b30a7c1438d291a56348468f821b0ab60a1c694821b1a3e348469586991a16343c67c825919bd156e5ad812b1a12343c67c825919bd0a1e143855b0aba0a1c66f825919f6338414284a304a209fc12584c304f631cc5c58c748abb0a1c67a8cf919be09622adccf319f2337c12c43e39e020f8c781455596c2200460588048aa32d8440c80388a73276c139453585820b0c0f4453396be06240b4825a8a63270c61089c88a53))) (q (ReplayFast.packedGroup 6 0x181c2c783eb0cb11da631589d706b11d9e45885a08eaf1d5c5b0476396c2057c3ab8b5e8c7305ac31c40b196be09145b384d30e5e06bc2288031016207b23b0c04b047e096a3afc24d0eba0f9c5ae475d96c2197c2aa824516be06ec256475996c22d8c37a809301222d6c2dc82ec860f2d6c2dc83068a8b20b42a24757905a188a3aace9f1d7a3afc2768e8b0b7d1d4e58a85768ea32d74091809902351d3e45689e1138d1d360fc807303f911560b886e108a915762e7855c8e97049c0948b7486572dac58a832a8c6b2dac3a584130c6a114a3a5cb6b0a5e146c28e81cd057918d615e86348e8b0f4c4e688ad16c51d0e10d82a30dce34223a0c70b0b96195a36ec6dd06ad1c9604887250a761b765e883588d970cdc345c52f06b102864fd89c280fb028403e82e08cff18bc32742898cfe0a24365467f96ca0a247c586190e3e19fa230c28908c21b747618ed51d7a1a2a34fc2890d3d1cfe144867e8bb30a242ec45ff88c217fa15ac6dd08c20ad2205c289081512de22b86dd08c2092c34e84b71f0d058e23081628bbf115c2ef44b98d3a12e2131c4570d3a092c1318ea8854f1a7415344c388ae092c2618e0a855b1a7415645eb8d3a17aa12cc45704b1095622b82548567092c34e845705663bc213fc4570d3a092c13f45c18496115c34e85c08b67115c12585b2896b115c12584b48977092c34e845709750a9612584570d3a0a9476742998496115c14c473d8496115c2618e04876b115c12583b48557115c12582aa8547115c12582a28437115c125821a8963115c12584b11bbd178600585e08c3b0a2430e433d85120cf22eec2890bb9128e14484a28baf0a242eb46058dba1812300c6dd0c010ade23082b68573118479482b88e731b747b047358dba3d8a22fcb6516ea117c257843286130a4c1ca4297852e0c22353c8930d4d1cbe264816b04b51cb605b81ec8e5706a45d881b08e532da4268818b07150ec66f4822f1bd50eb61d683b116e91c96048853b06ad1c8e5b58793162e15da34ccd210d32347a128ced9068a0942390cb610f262d841f3882f18121ffa38fcf991f3611047bf8f848e37208c39947199f221bc47c947158496115c15583cb076a14646c6471191661c364eb89c481e32d6c0788b9101e91c067538e891d251bfe1448f8b0d9218642ee85d70dfb084c2ed81450ded1bee3e68c0d0f951be6539847716cd1bd640c809116b5002e22b8d7b0dea002a36ecb691eae0ffc7ac44579a86055c6a2428988ae2da2125c24b050e0a2234ec69d16c511867968f2b08c21b745ad46f79fee097a37ac25904a917262e486568de7131c2284049809200a401b447988f22d9a1bdcb6b0a960dea378ca8d151607ba377c3c707a22dd2376c6b50cc607b2375c4c916d11ba614683a507311b9e690812b1a3d064e5b28b6310e616340c985728dcb21a422346e38272157a21fca99087e2d92148c29104c91b764f58b62861f0c3c5af46d783360bf2290c5430a42147a36ac45108b20a3403c81ec8d2f2d8c16a86968d173b4c7738ef90d151b4e5b182d503de21cc2c6458b8b161632190c32103d91b3e2578b7486d70db41b584308d973e2c30c867f0d933e647cd83471efa3e12362cf851f2907066ce81c11b3d1afe5b3816508ca0bf235ecde90fd237aa35dc5191b1a13c2128cee104433bd4785421b8442086c12846b99d263a9a35bcd9d0ede367a077c0f3006603ba35ac08d07520d421d9cf0107663c0a359cf711f090aa63f681ee84f709ec15446b19b823722357cde90fda37aa353c8670b411a7e5b38f7f068e18347c48f990cfd1a76727827d1ca1118679583d31e59117e230845e8d1717f431485ff1e46180415b868a8d231a445b3469783de1244438858b97d6162a09dcd211a3e04ec0a081ec8d27161c0f54691852610c226ac4d508d113a60df84e88d1f3be4787468d9e1e3c8a169ca9705a51a2e3068f630cfe3dd4342cf891f310ef61de81ec8cff18742eb82130bb609ec0a282a888bf117c5ba467b8fb607ba33ccdc91bb919de2888c150af505f6303856082eb05f40ba87d28ceb14bc28a466f96c616e454b857e8cdb13441c5453f9032199223fc53f08fd19ae499892f16ed19a60f5865d0725199e2a585590aed1996382880a8c7b14ac31e466384ea0e941b046618f3a196432b832c8c5b0b543f3862c8cbf11bc60485908cbb1c4438781ea890f1cbc39584868cb70f0c5af46598e161c240f546578b620e4a32ac7090721194e4e989df06fd194650a8a1703d5193e43485a0892312445b1463b942a18ea0e4c1c90a56159a326c1b503760b8a325c1e9038e0532324ca6f14e207ba323c47107c919161ff83f1080a2d9457685648c8721a42d64641848a164231fc52f0c7b07242b2463b90da16b21fec3fb07f918e658a8b668c6f0a4c132437b86f62daa31acb6b0a5e073c23e435586aa2daa319c1d303a207a2318c26f04c91036207840d03d114f60488358886310c45b341c9839214f45b2462f943628740f5462d861a1f8416a462b93c62d8a314c3451e1d188e5b08705102615d22a2cb610e2211ba16fcb6708c2151422d421593be085441282de8c3f2d6c07b8b9301e117567b68f868ba73db47c042b59eba3cc415a45d19e0e3c6a2e3cedd1ded171676e8ef08b873ae476745c184c6) (q (ReplayFast.packedGroup 6 0x377231bc28f066a18c2311cb5b104612f22c0c94d0e19151620386368a2f1af435781ee8a0f11cc5ba44d38e0e145a25ecb5b13c216e42c944ad93b627121ddcf911f2611ec1dd4499891e1224170447581260244183403f807600fc07644678c3e117e05e80bf03d10136233848316ce07b453f804c86173c3c7cc8f231f120adc14dc7351ee900f614a8398800f0c2c00384f30a162d8c23a829b007a12640a9845e8933054c5b2429b96c60c2c10184f30a1a0a6c24c820305ea2d843c9819e8933024406a867e88bf055c54b844715820f94139429b88be142c27980070616080c24c850b09fa13cc0038b610f260a6a24cc1eb11660f944e2429b8a620f8413989f3058e0e6c049829a88eb2b342988c23159a142c279800706160f944e2445f8a1613cc003830b07d60f9604882c687ab0fac4e288b30659039e07580e703f10c2e5b08b5b040620645b189e10cfe09ca180cb670992114217bcb6709921162165c47514e62d9a164c27504f1045e08a8ba1022d0b1e31589d706b900f613e827902a600f214dc0a50ac10a0e45a85a1112222541cc427d84fa2d8a140c8b5014109e61b08b9306b509de5b0865907c9067e089810b033e2d8212ec82f0f95091e31589c482a305445b241c58de2000c0f641a78a8a2d820cfc8130cb2163a0b4c76116bd05462ce8bff0b0104f63c98b1515b903fe4338b6281f705ac22840b1814a028c0d3405b82a607e2026c00303dd001e02684990eb22d842b5856d09e6141c2868b63016203ec00184cb04062d843c5805b02e2190c5af84c10992067c0b4863916ce22b412680070ed6197c07f82150e4204f4418853109be2d741ea84fb014a1f3c12e867a80b7080c5b0878b0cbe190c07f824516be14c426089fb16ba0934025805a81f703ec5b0806103f207ec40e809703622d7c3c9855481f70fbc07d87930cbe0914416882f16be2d740dd81c481f72d8c0a98b65152e055c5b081b116be1c14456824d105a12f432f855b16ce2b3c5618ad1101e206c16e858309be0dfa058c20316c202c412382e30c862d7c0af83ef02a22d9407f8aed01f5091e3b982e2840b225c2d041c580961caa0d8c4c1049904665af804b047a06c207fcb61102619fa07dc62316be13245b38b15023102c63c5877305c5018e5ad813d046e03b202dc64d0361013602d87590ad615b4279850709fa14342858063093e2d8c3b182e300c622e4101804d16c2206433f8770809b2d6c02681250e422d72026c0630ec61dec17183a51172005c007820316b603fc07d8b5b0ec61dec17183a51172080c5b0877d02a619fc1f783e7138a270c0b880b116ba18ac4eb83e103f607e436e804d012e10741ca824d08b6029410281a705ee2d7c122804b037e0b8207dc29b152e2d6c3b182e3074a22e41018b6106e603ec030815708a2284c13b8c09103a09e431589c515a20bd432f85b1048e198439b81c5049909e61808b610dba03b413e8035088e091c561865e84ef0c0445c8017001e080c5b0867f138a18ac36e827d04ee111c1408ac30592197c2aa82c7048a09e45af40fb874e0e943b1801704062d841f780fb016219fc0fd81f9138a270c04b82050c5606544eb89df049a1b74106879304fa09dc32f8283034620a411a8b770fde08ca14dc2cb152e2d8403081570536197c5678ac315a20c0422389c50c5609f436e42cb87de03ec33f83e7138a270c31589d707c21b741ca827d04ee0a0416482c70616032408b40ff96b61d8c3bd82e3074a22e41018b6116ca1df433f89c302a60f8416580a516c20fbc1f3843302e22d7405187930eba0e8c1d3824d08be03fc5b381a705ee2d7c12284ac859701341ca429b848a091c018882d04b509e602784e2809b080c5b08b5b0efa19fc1b98721117227143158297002e003c5b08b5d0f0200c4017804b009a13ac5af82c7103a1c14165855b0536091c26982788f03032408b477d9026054c06a477b917209c23bccb61105a1e4c2ba462396c220b4311477596be06b45c681ae8ec71d8c3b9c14f07de01ac0fd476396c21e2c3b183ef00de091c32f477193c227123b7c1530859193e458864e8edb11c4253475f864a2dd2321cb610f16204c2aa406396c2129c0c4806316be1c4c41687930c4615d440e81f8849300bc08f40fb80c22d8440980d5847607e202dc75916c215ac2b684f30a0e13f4286848f0912016c1f780d50f26198432f40d596c2093425780fb01aa2d8c5b28459087e055c5098301049204bc08989630c850926123865f15860cb422388b310f61b2c31582488cc3091c326882d16bd092656889c4848f091441681ae8233284c56e40f9806a00bc0d640c996c209143c9865e80b7005c1018b6102e2018402d8b610f161d8c1718b6110261e2c3af84af16ca02c202dc1fb03f201ac40e809707ce19fc5b1824d095e03ec06a80f90a620f8417183a516ca2d845ae80c916c2016c0258b5f115a1554382879d0cc2195c32140c984e618ac4f089d70dba2d6c13e8277059e0a0c03882490192047c08e8119048a091c052837305ee10c233fcb6115a20bd4385858e85f31c1417c4643916218bc33f824d01aa0a5c321845a8dcb2d940f5862f0dc902c65768b610f161d8c40982030cbe15542c780b116be1c2c509863905ea2b723b5cb6110261e2c5ad830713c2) (ReplayFast.packedGroup 6 0x170a131c85519be1cd413144c399be215426145f58ffa17d20b6c7fd02d90ace3fe8cdf10aa1cd415945c199be21542e045b399be21542d944b599be215425a44bb8ffa215466f873509750a6666f82988e7b337c42a873c876b337c42a83b48557337c155421b99be086a1e5c855079512c642a8cdf0961178642a85e0801721540058dbf1ba5084e2778212828b13bc0a2486d8ffa3b4a435c8551b791f6642a8dba8cf71ff476a45978dbe165a022c045006d0a963ec867a84ff21543fe8cdf04fe170c32682a48dfb13bc2ee86fc90cf08746ea486396d60dd40e682be90c337d46e085ae805f00bc18843018aae0c0242fc85519be35ec1da485d844e2dd22ddc5bb0509108614380ec86af1084212835690b7196432b481182a620422aecb5d13f61572062c0c500f607b242cc06b035d0f6e1ed846890af108421283588fc32dac4a687e08c9b1e0474f44ef89de2d9c7ef8b211fc113be7ef85591fc108be6f184ee836f19340db824c845708bc11581ec90ab36c46d987958f2a2d823facf0b0fe9214e14d8f8890a322d445b81ea90432dac2a78364897b208425e484f8b7a12e2426c9e11166271a2e2c5c50ba1212e66f8b5d1a161b9c15545a183d61b3c2d046f182a60532151ccdf05461bc20c1c54f030521264eb824f13891e263c18eaa8ecf255c3b343558a9e0cdc29782ef17ba0d523c3c7870f1207aa423c3f90a351a660488b5a85470a8c10d86991a15172645985c881f72d9c206829501f521161d480990739210e5b088150aa921065b0878b0aa920fe0518396907b0a146f98e08907718ac1394839866a07a2419c33705391fd60b18f70872f0e545e88396853b0b8c374839b013207b2142c7350509098639a85e31bc609846fb85eb1c1a17cc14e816d0f0617dc75587bd1d82183476a87f50e7d12e639a84b890571cd414e45e98e6a17a2413c73504c109fe39a827e8b831cd42e042a58e6a0a923c2cb170f0a15da412c8ad16c50a267be8b67055e3e2414486191ee21cfc7b484411f31208e1f78403857e0bba108c8b30805083e108820f04b5207e03581ec80870e7c0218394903b27ec4eb89c680ff073c1a1809f00fd205e2808eec8d6337dc27785030d6119de5ae8059023d12465b182d5092216dc33b48118a7607e237cc2cb0df207b21ffc3ff16d11dde6ce87771b3d202675989351d69071637c81c4900f10fc5b1459b96ce165c616859a900b275c45689cc86431dfc3ab404d9f223e4c540804c84833acc75a82410641200e407881b16ed1c0e00281ee838b0b2c0e246f396ce1bcc263806d08b51bce3798b668db7043409087030d861b6c3fd430196ce05bc180437193e60dc2354c6df0b0d1a8e35186a906251cd670b823b1c29095639a82551002365212ac2551b5520066ce8d9f1b1a2ecc6c547fd9d960cec764404d9f2201347c947fb8c5e1a4a350cb650d9a21dc2b98c2d088d1a6e34d86a103dd025e0fc809703f51fde5da81f68ceb275c31582c7016e0d622cecb6b057a19d2129c45f04a5160e5b2859d182e160a3facee51f323be47c48f0f0faa0a6a256c24f0959002658d80088fe72c842a58596898b2d7c2e784c48fe33c2c78685011dda17123f7c4e100d11fae5b188690cdd13165af883f098906de0db81bf05c51f9e6f4822b1bd5179e1af8b9706c1146e5b5852d0a35178e2f385e31bd237ac6f08bbb1ba918165b28aed088d164e4eb894d139d05862c981610b2906c626781b08c0309345ba853706b517fe2ff860485730ae430242a785721802142c285054d1cd612a8dac8c0b1cd430242af8e6a3dda156c2ad0d3a0abc74e47e5855a3a623c1c2ad1d2d0ade79282b6847708ec4138b5a8dab1b545b3470796b6049422f80f48c6f14d40f483fd0c6d14f629d853c8b931c1c2e446a791561a9a397c1890e5d141e38284710cb50fd61fa82930c6113de27b8b6284a70034129429185820a42269c5b109a5122e7c88f930916141a026c48500990fee1fd833504de124a395c72b16bd180e3c186030c36158233bc67716c5197e32f8b608c77252c31d456f8bbe15ba2b4cb130ad11f8657885668fbf2c5c2b347dd88a609923edc89b16cd14fe41687930a7d1f5e43b8b628523101c14847d59e460ada3e4c057006d1efe43b866e82372d7408d8b8d02391ef62ff86008f6f11045b347b5916a22dc38f47399e16058e39c8f1f02c51eae40c87a08f531c7c237445988b213d220bcd9d082e367a3d3cd9d0386367a028c05100be07f23b5c76b09f51c7e3c8878f03d504b6010801f1a42347c09d812d16b61a645ae46f796ca3d9c7b88f8b0c32187410986f7028a176c38f85d68f4b20bc5ae47a396c220743d0c55b1822163a346cef90d1a0ada3ccc34706262d9a3c6c4ed16c51e067598bcf1d6917462e882b48efb2d741ee805902391dee5b08705105a15d23b9c771080322cc200476b80b22d7a28dcb6b0a2a2f5428d476396c220a440885908ec32d744fd855e8eb3181c3c1867e818303040f647439baa140c38dcddd1be51c362dc871a8de32d6c67a874288b3275c5b144518a5e147a059c45101661162367c95712b607aa33fc95b0c4a158227fcde91bd613fc3f78b768cc32d84196846e85d32d9429d827505d10a7e0938129053e0b3a31cc4b30d9d13be6fc84ef1baa)))) (q (q (ReplayFast.packedGroup 6 0xbda4a0c65503d524fe3e68c110f9d24f618888ad124e163249dc8b90cdd24e65b184010cdd24de54b87b4926b15245ba493396ca2d8c54b86550f6b2d8c612894f049e100426642818502253c4a58659105e27ec10f87b508dd24c65b1894f129619644fd821f11661c7c3ff492d8396153c17743db8a920f6a388c7110cbd0a064968c090e1620bc2c882810e3d24be0e681cf0a6924b64fd821f0f6a1ffa3c3c8130f0e163a38dcdc90e36220a388c78f0e22084442446bb8ade225435d87d88807072c29686f10a9e100a04acb5d00d20252495cb6502aa07fc03d8432925306240e6816b0e6903ee5b3854b01f502d605780b50621246654d84aa92072d7403f81e9000e048c04c877c842f085c4814915929a09cc4eb8b6292272d741ee8116922311c41c5490989a21ca4483838a8987130c7c84907831207a2481c15503fd24060da81bb03d923fe3c588130b1d1a9e51086a69013159c61885648f0320542c745ef9d3e17cc2f78eb31d6a2024755892d0f06145c0f9cdf3105507860f981e105dd166610d82a31a1622bc67a45258a4a1e021b7c599180a0dba46bc78311ad1b8e5ae882f0dc51f4e41487d28997132c5b448fd96b633d442548fb9d8217d247cc84f0a0612e247bcb6b07e6152c17748f1897216cc47848f389da3a2a478c503109d118674f8dd516c63a2423047d78fae15fa474c87711b916f62de84f091cf289c2bf48e59d3e13b42e148db8c4a2672467c517000608aa12fc87902c5084e109825e90e3026408e473f854e3bd4306873e8b9f1e5c427415d8b9e0572431cf0b056d169e3f28eaa83a7074c2d346938cba1a4a004c9fd0011193e328864f03d50cce2978337066502f65ae80bd119d0a963bf82a50f5d0d4e19b8352859b152c43182cc8e871d0c44146e396ba189c50086e310e1236610d84f091af3aac46acec110d522f6297809103f91cfe39f8f0b117a3e62469ce8910b9115e03f84568c1318243b9413d942604f2468c9f31009233e04f811c8bfb23242fe48a99b8237242b888a890fb3bec787485d897e13b444f44b99b8212d442788670971209e11d80f68f2f37a46f5823110b907167c881c51f251b6e15786f71f120d1c7cc861910f903ee009800f01f5094e009801504a5126e085849a8bd304c43cb86da855b17a4156467b904e0ab22f5c5e90bd50a8641385ea8427084c15045f58cf617d2464c67b1dcd21ae33d8ee484ab0954435482b9c1e20aa3eccda90fb115662ac8b2116cd208e4118b6a9147228c5b047ff8ffe2d82181c30316d50c061808b6686ab0d545b5418383062daa174c021003a0ba2457c8c916c101fe05e807e86430c845b042fd85fa2d9a3a0c8af0e811cbe3978b5e8cab1e3c50b86df0ca90fd619a83f482b3055c0ac40c580be0312437cb5d0e9621bc5ba4085839e02140fc469b9a42347c34d813a8e7b09141334515810a0352277c4ef1f2502762968514812b0b3c133408981120272041c095010512e639e84b8919b023c05d487b90f63e42261ca771f250a1626182848d0b17dc77c87bd1e1e1f547be8b6716ca3d9c220868491970f2c2b844e78bae102c273422184420ada436cebf10d9232641788a2918f09142ba469f85361a7a461c5031be50306060839e8b7b342c10d427b82c63e647b885d71f0a0cf47ca821304f504ce69081331a3d12b61ee834289370484256446189da1182242c5bd09710c4e7c88f9306261214241849a8d37001434d4117822e2d7243fcf890dfe18647b88f69088221fa3ffc82f0ffd23061578f888b7b144c2de48bd9f120adc14d48bb852e0e5a3c0c54305dd1d5643687810ea922ae753889e9153218410e8df2914f143427981f88d3b1a745ae48a59c1a20aa37ccf910df23e4a451c77f102a1642450c2af0ded0c262a581e9057e0c22060c0430082030244acda70fb10d0e1a18894860714bc181489f9d7a21b230dc2270f9d16ae30d85aa871b2d742a1838d0e96046a44ec9d704e522660e681cf03d1225e1f089cc8a0b07342848504912b027c1ca487b90f63e4a447c3cb1b95144e1e585ae84f709ec20581458a260512445ce951d4d222675e886d1dc1221e11580050a2d11867768de10d62383441587831bba37cc2f88eab1c123b04142867b1d2617d4753846090c3372c430488185363f3444048619baa1d0c6ee8860910b3bd439c48839c120a122c4c3cb1b963772041c0830b1117f677c85fd0c521ef43ea860d053622067c4887f9f3221f62eb86fc8a53028c2944505839e14140f48265851e0992342c60d05361a1439f487b890612140f645b58b6a14422a2c3410a8921e67718ef5068a3c2a43ac099023521c60f585cb072521be11e826688af115c0f441178146045a3b7cb650a5a1dba2e1c5bf0b85215608b8b5c8ffb2d843c9877a8e6b054c1f7466b9d6619ac75a469d8e96047a273c33d0a26139a02ec05d03d9176e1d981ed075f3c041d78f02845737a41158dea83df081c0f743918dbe0e42022c029008913be53b8a7d16ed139e109814504f5115e15f8492856b176c0a2428989de0a22125c7fd19be215439a82b50d3a092c22b84e71e3509863fe84ef04c11bde27786f68dff13bc37f44618ffa13bc230471590aa337c38a469f89de1a7a39fc4ef0e7d12de3fe885519be1cd425b45c38ffa) (q (ReplayFast.packedGroup 6 0x1dae2c885550ed512465b188ad0921124e20884928fbf37246f186b08ecb007c00c809905c60e6a023c05f008e0d6a0dcc76503722d7a3ebc23b0f2a163a3dac8ad16c50cd619a8293073112c61d48099024602ea203c2a30bbe365444a8dcb0962230c142430196ce0a4c20383008f2f3e6437ec5d70df91dbe389838a8ea72d74091887489df13bc7c843fd96ba342c373829885d7132417541c787fa071a3a5c7e30c591cf65b483f1099212a233bce8911c911ce382834b0ced07066ce8d9f0a322d7c0e08472822b029434381148db72dac3c987528d8b019c03787748c271e4c2bb45bb86760e9413c457d85c609e225accf516b62d7468586e7097111667bf86db16cd0f2e3ca877a850b0a8c2ef8d95112a13c41e588a91b8212d414288670b75115e3ca865e86871f9c34d420b8afa2d920c8c54b052a12b429a40db81b62d8c45c84590b022dac0c883f9080a1b145b3419181b60b041618b63117216045b58459129e252c32c895113ae06441a1873d0c2612343d0881916b61d2c10584570b6218243b7474b96c620745ae473d96c62d9443b8a970caa1ed21a1c0db05820b0c5b188b90b022dac44c8459129e252c32c8943043e0f844a884d116ce03ec2a582950a6a0bbc1a1852d16ba2d943ff8877152e1e3c3da460996c62a5c3eb45058a9a0bba105c24f0406115a06dcb6304162dac456858081a7034c06d815503ed0e3e3cb831d044d09964a8894d125908c63858709049e1822105cb63041608444eb87910f1e271c4e2894b049e196448686568417082c5ad88190b1e1c2c384824f0c122d8a105c33716c61fdc3ef8b5d0462082c1fc819113ae208c1c788ad04ca22cc052850508be09cc10f82031296253c486885b049d141645689d709a20fe44af8b5d00b214143be8287062e1444477896b1399020e04181e88a0b0fe413289130ad615b42968b5d00b2115c282890310c21dbc39a85250ab212bc0b8874b0e7a1f2a459cb5d00b22154122865e90c30994481850505dd0e3e26887f7071e08c242fc94311a1208e3ef83dd16b91fde11887df16ba0fe40c8818b0312115a354c2d70d51020e44c845f01051b1e36382a48fbf20bc32f47cd96ba016446382668417082c384870b049e2d8c44e460996b61824183420b84620fe40c884d10416201c253818b03121efc5ad87ff08ae2d72105cb630ffe082a3dfc8190b1d1d1e1228746841721dc4eb8b5d09a2082c14a8b670caa1ed444e477d817e00da3afca9716c51cee32c87a08e2305b42fb459d91321672234c24308d11bee41786fa84632d945b18a9713ae21dc268823116c624c4417871084632d74105829516ce19543da8272841701641ee820a844f37a46f582310456089c191875e871b206c1c646fb8f22197a378c6591279145640c851516b51b165b28b6310ee24ca350c45f04cd14ce11f8532882b08ec20a467790061cea309c899013916ce5b189e90f7e2d8a2becafb16ca2a5c35040e581d203940fb41c783d2071c37844cd93d216e418b4191832222745b14191832225345b544ab96d61e4c3ef42f796ce05bc17b4473837207b21c6c9e7071911b6239846d16e906d60da8b74882b1fdc06a438d95ce15f21b3cb6311661332193c07503ed0bc606f874c858b27ec428821e850308fc173424193ee14c20d5cb671efe0d1c362419d96b6184c1834191832220640ce88b913b6271424d894b0cb209dc608855a833b064440c893b07f209f426881ab08e2067432341ab92be12720cecc110ab5064613e819111722d8c4eb89c711de162a0c8c28116ba2d6c0c8807f07ba24ec1fc805904fa13445b189d7121202a4483845f12be080c3da827283230a045ae8b5b1bfe01fc67a893b0a5a0fe448a827d058a22e4055892f0a6a241c5b1851b040624a439a815313ae12340af858b1f42064405c843311de2a5c3da89cc83232d8c4eb858b02e23df4685821b0bbe2d7437386bb1226375412a8dcf1bc21ac44528e890f063c5c00585e3055a01647e682cf0efa19dc04c8245033a06440f682411b1a3674001832700e217c442f828710c215fc6bd8883152e16cc7498f6911f206ac42e85f505e202942ac828b0df61f342fe81ff0fda1e62178c2ef12a223bc4e642c5922a0a045ae893b16b612ac2b5856d09a201641ee80b500fe14b41fc827d16c6275c48480a9058a134413e8b5d00b20f745b189d7121202a41fc8899031600dc143895f062d0b164838823058a1054257838d05de0d9c1c0877d024a0bc43a5482389a224ec1fc8b6305022d7403f827d00b20f7448a84ab13ae242405489070a5a129c268827d16ba01641ee89090ad615b405a83f9091e201c25784230afe0e3414382ef006e0e0415f88230efa057c16742f184520bc2483c18b120d257e40384a692132d8c18888ad124e162a255c07f07ba0fe402c8b6313ae09f426884ab1212201c054820a92bb0c844aac06d00f21dd22c5c58b16c51d1e0b8874704b5252640980d4845b05541674229845a08a40f6493d8d861cca49dcb6505022d7413e893d11722d8c54b89d70b1a24ec5ad807f0a6a080c3da88ef13991aee6bd86ba927b2d94268827d05022d7402c83dd16c62a5c4eb820b052a2d9c32a87b51139244e5ae8059047e244a105c93d16c504a6094820a928f3e842eb494582ca) (ReplayFast.packedGroup 6 0xb82082cb65085a10bc1ac84af020a0f1c5ba40cb96ca123c0658906822f2d94062842f086609d4247848903da01dc22a40ff84fa03fc13c40a796c603f45ad80470a1613cc05384b100be0b1c13940a796c207f42388b6302b62d7c07e8b5b0002011c28584f30a1a15ac2b6800705ca001c5b081fd08e22d8c0ad8b5f01fa2d6c023850b09e614342b5856d06322bb4129811701922bb409e8b670466029c1db431989e6142c0238b6303fa11c40ad8b5f000214342b5856d012e0324119804b04e60b1c17181b703622162172c1fb15da094c08b813d16ce03241db81b7058e09ca14fc5310d12197a08bc7090e16014c0f48117113a13741ac42338a62308c5af89c5058e06c40db82e083fb2d843c9858e82b703f45ad800109e614340acc32101aa1ff2084c24706b103f60238b6313c209ca057c0af074a09e207bc62b04e5037626487da815f09f413a80fd0c0901ce42d81e9008a0b8c0f688a904f100065b080dd015e2d8406e87050e4208cc0ac80010a1613cc27e810900e602445b083a901321d941ad83a116c609f414b87930ece056a039c00708be01ca057cb5b0a7d01ce28684fd09e60244039885b0a1607f420480f7074a0d6c5b180af063107f6084850d10b6024428584f309fa15ac2b68bdd0ea2001c0f481fd088604945b080a5014602c45b383210ffa20b411d874d059e0a7414f828d05c9110e223844283fb2d843828267004a1e4c3fe87bf104d03de167800703da07a401480f704761ff2039cb610e0a01cc3bc823b102607f2223c3a506b602bc1d041098122011c28584f307c21d141ac835d016e21845b180bf008e0f845b0874501221c142868435115a225c223810908d61de2223c0bf0122110c08f802501e9110e167807306421ff411d88bc886b2d842a887bf0f3a13e21eac06700de1caa06ecb5f0e4208cc00080470a1a2d8c06e8019000e0324456877116b6216c09288c281bb00040ac82330e4203245af80470a1613cc2b5856d115a1dc45ad809101ba225c16381b705c6218403380530e55037602388ad0ee22d6c5af850b09e60f545af850d008e22b43b88b5b10b6241c28584f309fa15ac2b680991046001c02988c3024e10d424b84c10efa093406e835c886b02fc5af80530d8a0254171835b015e0c621eac85500a621841ae883a846b0b3c461423396ba1c820acc04702b1068e07782e282b322745b14001808e000413989d716c50006023850b09e613f45b08bdd00022b0c0ac827d04de02a45b28b63152e2b9456f85850cbe22b424e80a116b62d740488319069205d4382853104e62d7c0d188290856194c542843082eb2d845b188ad01422d7424e8b5b0b1e14c4221880f034613ac18682870af5056e5b081a7105a19820acc0470a1613cc5b082730c560d640498091060e2d8a000c0470a1613cc5b0811700021bd41ac862b04e5000608b80470a1613cc5b0815b02b22b740008b610072163c2c8870b0cb205d426e835882b7045c0008b5b02b62b741c2827702ea0d643158272845b0dcc08d417581261f0c2b0415b8f262d820acc09106b218ac1ea8b62808f2d845688047105a197a08bc27d04de111c07ec75f16c9032e137842c808f2d8c5b08ad112c6259432c87bf16b625340488ac1159a13cc28688ad01962d9454b80fd0e422d7c0658b65152e22b45b08ad112c6259432c87bf16b625340488ac115922b3428584f30a1a15ac2b6804716c22b444b189650cb2204c2c74047822e08ec06a874d117a055c2c1844704fa0d642dd8279008e18ac16783a7036e0b8c00380030ff60564122823f047a056c0ba82350da61fb4119411796c22b444b189650cb2163a07ecb5d0b1e27ec47f80d5138e055c315844704fa1b72065cb6115a2258c4b286590196204c2c740cb96c22b444b189650cb21efc5ad894d012222b428584f30a1a15ac2b680cb01fa163c4fd89c701aa18ac21186dc81fb2d7407e8b6112c6259432c87bf16b625345af81550846032413c82e3036e012c24c40fd83f2110a065c8f916c22b444b189650cb21efc5ad84f311ca1c84463822d115a231c0658b5f118e05540ab8b5d16c22b444b189650cb21efc5ad894d012222b428584f30ad615b421483590b7609e431582cf05c606dc3fd80c881972f742b6856b15a22d7c5b0896312ca19643df8b5b129a02445ae80c902a6143442d8ac90a1613cc461826f086a163c1ac88d1078e18ac5ae809116be106c13c80c5036e012c395811f02e211bc06589c700e20f8427d80fd022e029430d860091f32d7439048e5929a09d42dd48d1847607f2461cb5d08be230a3fdcb5f16ba012c54b872b023e05c406587fb00e216c44938510918f14345b08ad112c6259432c87bf16b6024427981f90885230e0f48053023d0cbe020832e88ab01ac3ba42e588aa0b9240fc81f0ee922ce24487748737208c28584f309fa143442d886103d20e6c00383e1011a271c10f862b06b916b616b81eb05ea16b2454c0af073121d64a6853890e322e425348238132027c411486796ba048c4384253813e094a430c50d10b60ea4411485b813e094a411c00703d120764f789c6887f10fc253480d96c2203441485908fef20c416e45a996c219742d4431987320b1c18c47e3929a275c1394593915a164a282c50516d509964a6826516d5))) (q (ReplayFast.packedGroup 6 0x142e2638b68813b02745b544fd8c1e27a434a84fb8b72206433e444b8002112a279c2551af60962201c40316d50ed608686a8808f0ed402342cd859a2daa0d9c1b30e950a061408b5e818b285406240af902602ba25dc53316bd12c637d8b6089571efc5b04499925a2daa24bc52516d5103e3c08b6086a7103c494433f86a62daa043c33f010d124e04684b089130d042494115848a04521c6ca9d071911ae3d08b6088ab254c353426784ce3c02223c56916d5110e00e8019038110d6011801f038110ce37181ea82fb25940be44098a522d72203cb651ed21a7a1f1c30d08560b6a1eac8d316c50efe5b58b69101215945b383ff077d0ef648383c28743184c5b5439b8f0e2d82104c20907c50cb64048b6a86332d8432c878685cb204c420429f806a03b214ec8c505aa22fc0b0428389761742133cf0307660ef212bc78b15da15e2119c04f05c10816360870c83fb09f42c541fb84de10ba018c1af0062096a0e9c9fb043d06c6047819b87520d720bacb610f16067c3c3415b96d625642558c2f0e4505663ee81e8810f021c0e94009905e2a8c0044117868a3c3a084c47f0a5e15e2082c3e1138d03f63898b6081970f540fb807700d61caa062c869040900060008b5d0e4101f6049835c80e7284c5b2405f84fa0d6a000cb6100022d7c02f879316c1017e416865e808f101c4414045896a213c003c3b1038100065b18047000207d400380010a1a216a003cb5b0aa213e2000c0470a1613f400080070a620f844f9876480032d84000809301220c1a000c001008a2b3c5b0882d0cbd01160238b610e0a10d45ad84f30a1a01f40ab81588003011c1298047020a2f742b6856b09fa13cc2858047022e017c0008abf159e01cc5b28b61018a0a7c4568045098204240f4845f0192091c029835d074e1a72022c04716c222b45ee856d0ad613f4279850b022e017c0008acf053e2afc062807301962d94022824706b2198c05580fd019101164568bdd0ada15ac5b084fd09e6142c023811700be0004567829f157e031403980cb16ca01144568270808b0114123876d06ba042425783a3074e07a422f805310dd011656780470a1613cc2868b610ad615b4123835d06b2198c0db826f0eea117c07e8045048a019c4a48574808b142c27984fd0a1a1d9442d800703d201140f682e311520d82082cb5b13c209ca065cb65120e09bc1ac883a80e72d840628a1316ce0324039890708e22d842c7881b0cbe2a5c06288ad0212091c1ac869104fa05d4544857280e7132429889f300e60b843ba804b02ca0a72062c09301220c1a02fcb6101fe017c0ab86cd114e031423887a2818b017c06584f302ae1b34286809703f6011c28584fd17ba04141398a13058e1a440628b5f0192011c28584f30ad615b4025823281ff024c0488306819713cc023850b0ad615b4483810503d2014c48380c914262d9c1db807384e601b60db82c680bf056c0ab8117008e142c27984fd17ba2d9407f80cb159e0a7c02f8b6101260244183405f80be2d94084405f83d2014c45689f30ee21d945ad845f019201cc08f8275059e066c244843300da1cac02f8266833703f4064415b808e14c2093cb6703da066c4a24117808e0f84298410596c6011c08283e10a6104165b188ad09e601f40ab81050a1a03fc366809703f6011c28584fd0ad615b408b804b04e609c416386750eca06c40db881e822f03fc0238b630192041403e86cd02ae1434279850b0ad615b404b823281ff13cc03e8157020a2d8c023850d16c222b43b88b5b129203fc3cd87090b1d03fe0238b63115a1dc45ad84f316ca041428584fd021207a409380ff075213cc285804716c604145b2810903d22f7403e81570196045c4568270822f011c5b08b63115a1dc45ad80bf0f26011c5b188ad0ee22d6c03e81570022045c039889c81ff03fc141412783e22d842798105008e2d8c456877116b6142c44e832d022e0b92084c8ad04de2274084411796c622b408280470a1613cc08b8b6504ea014c008804716c622b43b88b5b020a01f40ab84f30ad615b45ee81b704e6032418c84990865045e16389c4820b2d8c5b0809301220c1a039c0070a1613cc27e850d17ba10b4217848d0912255403940fd88be07a40298094815f08ec37a81f8814f2144050407d80022d74390400181fa2d6c048800080bf01e41674001822e2d843c5819f0a1a13cc00080fd16b625240538b6502b62d8c023850b17ba00e4129807d16c2011c5b1815b16be094c08b878b07121434279800101fa2d6c4a480a716ca142c2b5856d17ba07f405780470a620f84064829f0a1613cc13a826f059e017c00c804b000e1a82057c42d091202bc082875d00bd01f6172827504de0e84137804716be2d843c583890192142c279856b0ada12242578273058e3084138839b049a06dc029812700fa095a1d0c43304e60c66023853107c20a7c28584f3058e30845af80c90a1613f4286856b0ada09c43b2839b10b606dc00380530e56230c03682ce85cb13741ac425393ae09ca0fec07b00ee01ac459843280bf07b402f82c704e5045e5b0850d09e6000407e8b5b1292029c0ad8b63114e045c23887a2822f011c08b862b04e5045e5b28bdd0ada15ac279850b16b614340ff80970fc604141378b5f01920d7424081b1022e001c0258707006a) (q (ReplayFast.packedGroup 6 0x214409c8b6b066e1e540c68b630b622a5c5db80ff098a10fc2c7413994262dac19b854b03e22d7c5b483ff039e073416681390ad615b4272443f903606ca09cca1316d62edc4f98b6914b229541ff8b630a8a24bc21f8723109a277c5ad81b3012204e448e454593e6246c0d989df0e4504e609c84c4873321dc4eb858c869f2d8c43b893680fb2da45098a5716d62edc0e6854b03ea21643ca8a5b0f9620c412287cf104e2d7c4208a5907fe0cdc1ba856b0ada01f40fa8b5f1172127c41984e480fb01f40fa8b5f0f2a06dc0d78907031a191c3da85450fae163c5b1827d069e0d24275881b152e0a1c0d9857a80fb01f43da8833066901f6483839913e6256c423867f00fa25c44e441af835e2d7a272c39905c306dc0d7c1af05c2059402582e287332d7c19a839903d2113c3df407d92b619fc272807c90b3284c0e58b6a908f27cc4ad899c904f1e545098b6b14b6295c0e5882690832da42648b5f16c2296c52a8a1510822d842648b5f105a1e4432f48418ca219742e6882d087920ce4f9895b138520ae6ea8512904f20b43e5482396c616e44f08510903f0f84298436996c21e4c23742ef86d20ddc1774809946e28f418b47fd913219ea132c94d16d614b413241db83b622543ec880111b113662f084d886fb284c1be47fb9d8621aa3f8cec3119117d676185f48fcb3b0446445c18b8221b22f6c7e50bd91fb63f28eac8f071e0c2f647e38f063ab23b3cdf510551c566fa88828deb37846fc44f389e63732005c4f30015095612a8dcc8bbf09546e745af84aa002a2b8c7150ae115be38a85ae85471c546e5421b854615ba0f3c2a30bbd076e10d856e834b076c0d281e716c60c34456858a888f111c5b546bb86761d9a2d0c8510b411a5634a8b60829f06240a7434d869a2d7a27bc4f716c5150e2a18b688d6308ec37a425784ae2daa168c33705a119ee4238b6a8caf043432b45159026145223ec47d16d518e63678240818b22c44ab80c48b3337fc2798dd50c72166433d86bb0d6113662f184d90cf51ac635888a48fbb086c2ef46c19baa140c3a843b58efe048438486c107691ac66e78de10d611a362798dc1001637342f146399baa002c2f285e30a0637046e6452196d2148431c46778cee2d8a203cf690bf21ef434684068fb7278439142f196b60f4c07940d7859e035c17847d380f607fa164c3a5059118e6260863909511efe029825a847b08f41218638898b2d8c2bd851104fa1da21f7c5c70fe107ee0fd8b6482bf13145af414f829e057c20983ee88cf2d6c010801f059e119a2bec3370af91d5677682508b773b642e385ba8bfb2d8c2768e9f1d121e0c7558ec10bea3bb47498ea7113e17f20b0cb5b0b720582252c47109490b2e7c88f9315160b2c0f742198eaa227a04dc2190752026a124cb6b0ad60dea019c033049114165b5852d07e6072c28247ab8a5e1ea623e8001080a147a2dfc89f10da19342df47a1909e1e7e2218777110d19b65b483890cd91e765b5852d11ed1a7634e87368f3706cc3e9830c869b01641a6479796c21eaa228c33708a11e1e20b80468d3f0a6c34f46bd8a5a12622f8cb5f1b1614643c044d98fbe229223ec47d17ba0bba1f4c9e107d10f6e1f089fb10a9082626c83da815b082413340ab815a02ac3b445ed8bda17c43268eaa8ca7152c419426984d21a9a262caa7098918b65b484d10ca513c615184f081c7038c08f43d98f2a16420d9c923124206cc1ec862c8b6b2d8c4f088ad16c61af435785b48da727cc3a745b585aa16d436946a7804600742be44f78d4e13da3c0cd9511291de630382ec8ecf093c0cd475f9bfe2292332c24d04f10d863cf87ad0ac10be617c8b60851b20b433240b996ce07b4171828d06c202e421846d580621b540d743879a160e1c67a44d7842a0c3207dcb6709ae03ea3a8cde11bed1d2e09988868e673a7c27688aa86f72dac19b837a83df1ddc0f7445388a60cca398c9e116c515e63c9857886fb0df45bb8adf15b9149e29381b688a3152c228472996be01645af816b09ae096a30dc1eb0802186a391c9c71852271237ac8130dea2042389c7090e160bd43b842d18a560b42386c1bb16e91bee3038594888f0b5c22346e9915a0c52371c5b90e65016e296805a88b31f540b182b908b1088e11486e30452088c26046e3898208940f646d78c8e2d82354c52b0dd9066e046819a8d4f305c28846a192c625945b0865902e9150e00085428d3f3e2430a87968d3b302439844e58c5609ca140cb5f0316014c14044c796ce131c20284e485a3152c1684695905a1ea2344c24f1139198e0b582fc899b13345b146618b62182232bc10b0802166a329cb690a6a0e2a2b1cb5d0c4e27dc417856283df1adc0f781c086df0dbc5b345a183d622442d0461b8d9e0312309c54b066e1ba2093cb6707e2132435f8b5d0872049c16784cf8096047a260c4c1099e2dd20d1c1a306b9183e13788c28c0b2d9c1f886d6888f2c4c2238c0f0aed18060b185bb868a3c2a2cdc70b0cad026e04d88cc8b2733d40688cf28b0b2a5c474423196b6206411845838d4613ba2b9c5590a96166a2b4c9f90e9d159632c8732878b20b41e2455196d20b0c394454396d2132420284a8846308c4235453393f6164a294c2f516d514962a189348a1b15542c7859116be091402c847104b5) (ReplayFast.packedGroup 6 0x3c3c22c8251113e1e3216dc2db122e0f8445d43f796ce0fdc33147cf87aa094210cce951d4e08623e5cdeb0fd237a23dfc8d511e6133a1dfcb6b15da1e2c1df473d90ae1cf212bcb6b162a095a342cf671dda0d1434247b98d4214c23abcd7b04350e661cc8b628e071c0c0e04755911e37fc3a146c78caa04f22e2ced9068a1712144cfcd0eaa058c157828906f61bda14cc88f05321d5c6c6469b886a1a6a09fc4cf0d1d04de09f880a826b04d409b86c68b8335ec35b85c08f330bd44e2474989c205c43a481ac8ef316fc77047479af60a8a09ec2f515da04f23a2c0c711450c0e3ea8302818f1dfc063470d913e1fc2225c50508951a1e2d38686899f3a4c26744498892113412d47019e023c0c05683c107721c3237dc88f1195133e3f684ce8b2f16e437d8318818f031c4568b62818f031c5b585968cfb1dc45b145978d421dc45b140c7905e031a0bbc17702c1031e2cb8245102a138433e8b6516c627842dc8a97018e147446e85b904fa21a413b86070b2a0344365468195da1a8409e467d8b2e091440a84e10a562d8c4f085b90ee2031c28e858b04fa060436e827701a21de22cbc5390936252c13b40e392ca2d9c58a82f505ae165a068c0d101c518be54b88228a3b238447689c688172dac2a584050a39095e5b58a1304ad05160a28fa108150bb64568104823f2dac12b856712ca18ba06cc1cb06a9031e4f0824509c2024c176867d018e0364340811e8d7b18ac4e646ab8d7a2daa351c7fd16d51a7e4a68adc8d3308443c788488d171a8c3cc86ab09dd1a1e38087fa8cbb1464447865c8cff1e5432f430b8c1a3be418586fc8cbb14646ff83210cb9087610e883c8cf73be42fc8f0f0f7a1f5434f465d9b82098a1f7c3ef02c5196e4f987448a8f151c2a08b748c9f0a9c34f463387c22012302c5011dda3bd22ddc0910d1516b65b384c90c09139e45c862b1389112e3608dc10fbd0f3674987e286cb0cdc1fc844b06c906ae14d8f711f1206ac36484e6829b003c319814c82c32d8c0b083cc897f3a5425f445596c604c4097811305ea224c3278b6508aa16b413e877304e62d6c315872487df0fbc2dd44a5867220e2193c46b0aaa03f432d418d96d21db45ee84a480f701ec19340fd831a03f45af465191f600ec2fa4621852a155c1ee883e8b83236428944cf91aa1fec01dc64d1d4d00be01d802e887b1f443a3893e877b2dac0e5867a873b2d7409284ce872b1e54122846e8437086c44a87d9100213c21a7c77f0ead0c0e15c8163022d098e465883d0e2a052e10e882a829335ec0ed4117855e21fc37b407d836e0d72016cd7b0add004e5098b6b072a17040a4854b16d2004c6ff856d0ad628545b08dc1005a188474f8f1700fa3e847e683ff1af6096412a8117142e0c3a08bced9066e0d1418182cd0a8a1e540e781cd08ae375412286870f62342c6f581db0ea2372426c88a51bba20f42d385ed02da045c76c825904aa37fc68581db09b20cdc2a28dd50ea222946e48ddd107a17b40b685a71b1a236429783450992152c78b814b0c4a09cc77686130c5617dc0d881c10a26213c74a8ea70ff63be478787d5057213940c6890708d60fd413141178ca209dc0f88b5b19ea1634373856f07ea213c5b18e891d2a13b442e8ee1022d0c3e5b1834f04a505265b0807d14b629545af882d0cbe0c3c0a485cd0ca10b365b5854b060620b422b401396c200b452d8a55142a284c1ff839d0ca207c45b48b6b059a004c00b83bd08790e7650a8b61005a284c1ff810b0cfe2d7c3828694872b2d8432e807d072a00b42e08a1310262d8c0a58149014a2dac4568b6909920e24298833710660f0c1f0856b0ada0e742aa8591036e1a6233fc1f50cfd1a6612281ae8cbb0c845af43958ca22d843bf819e805b28545098b6b16c222e42e0807d014a0ffc5b18337005a284c5b58b6300fa02941ff81f10cba1532016c6510e3e052c31289c30ee20f845ad854b0a9a0e540e6865d0526117c01681150cbd197629788b9113207340e7869906120f84082874f0cb91a6645c87230fb6197634c80aa887b042c5af865d08791eae5af81b70ee919863308b628f4b10043ed44ad8a960a5425646218c42091450983ff0cbe1e542a642bf857e2d82310c7a5142a18842e0807d0f56284c1ff865f0f2a15323d5cb61014a1ee44168b5f00b209dc5ad83dd10a91e965098b6b0b8201f405286250a960f7414a833707291e7619b85448c4301f42e080a514262dac313854b07ba0a541cb45c196ba1704328862100f919fe5b5854b16d20ef41a083748b83284c5b58b5d066e17043858b608b832da43ff87950a961eaa2c6c3370a9622643d542639ece342c40988191b822d6c67a84b50dce3a5413187ed0ff63be478787d505361bdc0b18f0b1dea3b8444f864d0b8115365b5854b0605143615e854489b714343d2859084bb204c32f846b08e2136a08bcf671db223542e185f90b761ef477d811702c61f54450407d80fa285c5ae825d067612c4053425d96d2284c03e8b6116ba296c52b83ff04b915162a681cb0f5509765b5854b0a5e1eac24c879504b901f603e8b60887b1734416843c887f093c29c407d80fa284c1ff8b6b0a960c0a15fc6590f2d04e615f879c80fb285c4208b691426296c52b8795104e2d7c42c87cb0f9e0914418807d0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x241c272824507b106165b48b6b00fa3a245b184051f9a37fc7768d7b030a3e8444782db08b23a4c225430f822e213a144c77f1026163c384830e83af01f45b5834f0b3237fc5b480d11a161f746c681490bbe1b044528e890f062d8c0638b5d0efe3c5c2b688131f9a3bb47b483131ed201f41a785991bfe2da40688d0b0fba36340a485df0d822294744878316c6031c5ae86e70efe067c78b8fcd1dda036c74f88ad09da1e2424d88fb19ea1d1c3a18e930fb21ccc3de803b0faa0a740b188790cee2d745b5861316d6152c1b28b5d0dce342c20281d709260a22189ced9068a05b42fb87bd047a3a7c27682b10f12235477c8f0f0faa0a740b182510e663a4c3aa8d7b11b108f62b5856d080a152c26484ad007a0fec1d383a3036e241c0d78775048a08f40b5857503221db214ec29b1ee23e8437f4289838235ec14e425f99ea0ff208bcb5d0dce342c016407d96d601f406c8b6881a31dfc2ad407d80fa1dfc417865e80fb097c5b28d0b1af6031c03e8b5d022e0c846c688d91bfe3a242818dd504b216bc2f282a103b6177c36088a50f063b640b68b6b0dce2d8c7e68f17115a3e8434284cf0e86223c3a38443086a33d4297857d13c2034212fcd0b1af6031c03e81170642363446c8dff1d12140c6ea82590b5e179415081db0bbe1b0445287831db205b477683450bee2dac19b8b6316d20fe418c854904be3a7c276878911aa3be478782b1111e0b6c749873304a20adc15c8fa11e2e0a22158c3370a560b24221843503fa0f44354425f96d601f45b483fb07f215443514117864236345b18b6704162da406d807d104a13b46ff8e890a0637546bd82590b5e17941508d0b03b6177c36088a50f063a7c3c488fb018e2d74373877f1efa3f34776819f1f423c5c234849b1ed233d4151874308c23a4c3ec8f911f261ccc3de8a7f090600ec0f787d50626045c33b825e80fb37fc74485031baa35ec12c85af0bca0a8468581db0bbe1b04452878305623b640b68eed068a17dc5b58f1700fa3d9c3de8f7d16ce2d94220860d0efe06140638b5d0dce2d8c7e688ad1f421bf47cc8f8905361f547878ef9099e1d0c4478747088610d467a852f0afa0c0e4f080d184fa19ba03ecdff1d12140c6ea8d7b04b216bc2f282a11a16076c2ef86c1114a1e0c1588ed902da3bb41a285f716d60cdc3bf8b69030a3c5c2b5856d17ba2d8c7be8b671f9a031c29582c91f4207f418180c716d62da42b6856b056214ac19b82c91d1235ec0fe8b670efe3e846ff85031baa09642d785e50542342c0ed85df0d8222943c18ed902da3bb41a285f7030a0d3c6c68f1716ba1b9c7be8fcd07ba166c3a18e93099e3be478787d50572045c0b1825107aa23c403e86d719e901f66ff8b5d00b2363406386e71a162da44788cf511460244122834d01a201f2181c88f05b63a7c74987890e66094401d830283fb2d8c45683371b3a110c21a81ef038206dc2be891f011a0b1c0fe459b866e14ac1648b5d0dce342c4478747088610d40e086a90b261d4a158cb6b0efe2da40cf8f171bfe3a242818dd51af609642d785e50542342c0ed85df0d8222943c180c716ba1b9c5b18f7d16ce3f3406d820b08d23a7c7b484ed115a1e247d088fb093633d415187430fb217f43de8f911f2629fc24181ef066e2d9c5b1877f16d62da40cf80db1f423a246ff8d7b04b2342c0ed85df0d82229474f8789115a11a47b482b1041606141a78d8d1e2e2f742818dd50b5e17941508783018e2d743738f7d1f9a3bb444782db1d2617f43998f911f26130c01d8a7d0faa045c0b188790cee23c467a87450ad21d8c1f1449b89361ff429c45978e863a4c399455b905e197a234c6550d11061668588fd11b20612225c73304a10ef61ef8468870722b40e9431996d60cdc1c1431391e20ef46ea430b89da1ccc77688fb0fca00ec77c87d50bf6193a16dc6ab0e850a7647886ab1ba906760ed82a3111e33d446c8185908636320c0caa105b504b61a28ed91d123df45b38eed020a1d0c2218777099e0c4c1854105868a3bb476c8e8903ce16bc10d85df0bc60a8436088a50f0605b42fb87bd1baa342c7be8b6709e2223c3a18e93099e3be478787d50fae045c096816311e21f3a063c0c70f162d6c40a819f16c627841f58596818f2d6c18c877f19e6079c2d78b5b102a15546c687570bbe178c7d08591033e2da45b58185066e2d9c202854b1f9a13247bf8dff1dda2d8c74480c7033a278431188ad0b2e0a845b28f691db2041434183470d7e112c21c83450ca6211468588a5038235ec13981331e2e1d3c0c08047053a19ea18cc8af16b90a76477858a818f2d6c40a8b63060e278445686070fd60c6432c859b018e156a0c2cb6316b61d3c45687710ad22d6c1838607115a16e44f088150efe203415f8893030e06040c2858b153a0a74475830d0db22c2453d8a688ffb252c18c42619dda3c5c13047e39e2e058a381c743099d1ade35b87770e0518a64f889d3138d00ee776862900763be23ecceed068a17da01dc7e500761fc2356cd210d5a347a3ebcd0b16ba375477687d5022e0a6c0b18f8904a218641ea86fd11e21f5c7cc467b8bda1efc0b6867a86130f841ed805306111f5e099887a8e7f3bb477086290e7d1f4634888988f7f3a7c2d387be8cc73a7c3c48ed91dda1efc7498ef91d4e) (q (ReplayFast.packedGroup 6 0x934227839e80773f2c196832b15c604bc0ba865f122220c445c8d7b1e2e1ee43b887990f7a03440ca8cf50e86105c4788e9307aa1fb4128803b056e058c14e410580fa02f43c5819f076a0bd41908b69009a13242a5844d0cce0cb45108a5514b22b8c0ba865f07122034064825d122220c422488b909c2135c48b40bd9bfe342c3ee834f1b1a05242ef86c1114a16645b4807d00023f2c0638b5d0dce04d41a28ed9009a37543c58eed16c63a243c1816d0bee3c5c0cf810715da041454b811f1efe15647d08115052a0f7402c8397017a027c7b380c90f7a1cbc29a88ad0792249c4118cf50e8e1d0c74984cf1df23c3c3ea8459053609447c4885d0c321bf47cc82cb1af623c208ac07d16d20004083878b033e2bb408f8fa116222c140828f17026a0d147768ed90b3237fc68587dd0292177c36088a51d121e0c0b685f716c63f2c0638b5d0dce064477c8f0f08b209443998e930e8622b410a878b0d42137c3b8841719ea0a6205ecb5d00b20f7426483f10d7e10e416783fb03262d7426483f10d7e10e4167829507ba016423c845b017a05ac20c8535094d041e78b8135068a3bb476c85991bfe342c3ee81490bbe1b044528e890f0605b42fb8b6900fa00047e58b5d009a13240638b651ed20fc41a387bd022a3dfc35f860d1f421bf47cc8f8905361f547878ef903220f741fd8059030a2d941fd8b5d07ba0fc4264843908c60ba42a983f7020e1234257845f027906161678193069e2d744098b69009a132403e878b018e0fec0c2845f02d609720c2cb5d00b20f740c24193817a241a0c8ce8916c63a7c27688d6830b02541228384822b3c5c09a83451dda3b641a785991bfe342c3ee81490bbe1b044528e890f0605b42fb8f690f7a2d9403e878b033e2d8c5b480011f96031c5ae86e7009a2c541da82f51f42159c195865f0712207c064818519ea1d1c3a18e93099e3be478787d505361bfc7b8816304a21ccc1fd80590e52117c08a8360827b13241f886bf0ea62d7414a805905be0f244378323063a07b209ac07d16c62534129412d81f60642094c2e3066904160008256809b01f4026881307cd01365b3807d009a2d94340404d9bfe140c6ea8d0b0fba16bc2f28e8905422d8c0638b5d0dce04b47be8b6700fa1e2c1da81490bbe067c10a82f5027a3da402683371e2e3f2c196832b020a2b8c7d0880d115a1fdc26f818509de105c67a829908c1013603e8b67076a031c0968b5d026a1e2c0cf813d1ed22c5417a81c91bfe140c6ea8d0b0fba16bc2f28e89054205242ef86c1114a1e0c76c816d1dda0d142fb8b630dce3df4164804d00fa1e2c09a8b67162a0ed4063812d16ba067c17a81c9059204f47b48b63042a37fc2818dd51a161f742d785e51d120a841a781490bbe1b0445287831db205b477683450bee204c3738f7d101a197c064881f1f4220c478b87bd03262da403e878b07120fe406382c916ba13441fd843b0cda082402c84db069a12cc2738069012a06dc35a86ed08be0cbc0dd8065025214820c9ce9f09da22b426e84df0f121dc435a84ef11aa33d40e0860d1df20a6478787430faa3a4c14d87331f12064a026cfcb06563e8430181051d3e13b445684dd0f121ad446a804d038219f477c8cf50e7e0a642cb410580fa1e2c096813516ce0ed40cf82f50656197c4188b630db60ffc7d0832d15c63f2c09e8f69042a0d3c6c68dff0cda13d478b87b9030a35ec0ca8cf5082e04120c9c25104f504d65b3807d0f162c54578869f1442204c5b1894d13ae067c16b865f0736182c13585ab026a1ec4248871d0f5d04b603e878b025a0f9c4178c090b4904b61a785991bfe342c3ee8d8d0292177c36088a51d121e0c5b1807d16ce0ed40638b5d0dce2da400082571ed22d947e58b150f163bb43f0819f1db20bd41a2816d1f420cac2fb8f170f7a061467a87471af604b20c2c8ad07d103463a3819d19ea105c3d689e1033213ea03ec07d16d22dac19b854516d60cdc0688b6916d601f4202854b06e903465b583371bfe2da45b580d11a161f741a781490bbe1b0445280c716ba166478b856b0ada01f47e68eed16c63a243c181851ece064c76c83450c2605b42fb87bd03fa2dac5b48f17030a3d9c1a785991bfe034468587dd1b1a05242ef86c1114a3a243c181931db205b477683450bee1ef403e8b5d0c262d8c5b28a97018e1b9c2b5856d1baa152c7e6803d00b20f741d481c1115a075c0c883c9124e208c67a87470e863a4c2678ef91e1e1f5414d8d7b11e20f5412881631f421bda0fece9f09da1e2446a8ef91e1e1f5414d852f03fa0784749873304a2058c7d086f683c336343aa8d7b11b1075e264818902d61eaa0c9cb6316ca2a5c3668f670b3237fc5b480d11a161f740a485df0d8222947448783018e2d743738f1710263f3406d820b13ae2bec43b8e9f1efe133418b88ad0f1233d42db81930e8e0a943a186111d261c647d0830a830b2dac1a785991bfe2da40688d0b0fba05242ef86c1114a3a243c18b630efe2d7478b856d00fa204c0638eed03ae0a2476c8345047a05b42fb8e9f09da0ac43c488d51df23c3c0c2807d16d62da41a780d116ba15b4295856b080a152c264835303c20b6c1fa833504de127c24687ab088a10da16dc0c716d22dac0688b5d102601f41a7854b06ca15ac2b684c900fe) (ReplayFast.packedGroup 6 0x1e0c4a583ed1d262a743f686510076075a15bcb5b16c622b43b8896513c20fac15f42899a1633cc14441a982ca06a2155c4b1057d098e6e08d7b0436372408282ab107a0ec46e08263107a0ad635786b685371e4c3ff403b96b600ec25e84ee811f0cdc04783a906b50a260f38dc104aa07843ef41d79db20d140eb41b99b82342c0ed8dc91baa377467981e704aa1f7c5ae8b5b03e61d9c14d856e8267370468581db1b9237745ae8cf3051220f438a8005045604cc2b741a9837206a2144c1db1b9233cc5ad8ddd107a1c543e5828885632d845af829716b506667b48fa103323c5c3fa42af84aa05f2152c4ff090904e609c8b6a821b043408584f8854723543c6429d96d6153c0e5852d066e11f20a5c1f302961d9a10cc2191dc10a6e356874a85332d8c43b8a9709990a5e3828796833f3dcc0cf428d833a185c2208f7e851312842b7427b945a239a13ac3470f6d09b65b583370a0909ae0f385f084cf2dac4ac878484c3076c1c3821a84bb13c41c388d8811b02341d4835e84af09d4392425396ba342c373810484a32d9c0b2847705f908ce0db823305c508f612686ef06bd08566bd821a84171e0438d41d187be13520dac267037e06d20cccf6916ca066436485d7029a07441094209829a084a0dac701000606d20fecb63006227cc0fe870b0e121b3c45689c283fb1dfc409858e83c335ec0ed41d78bee23543de868f0c1a1f5444041d1867a072630b819d068e3df20e2cf71033106ee74f85f311e61e0a0dacf011e06099c1e083b9036906ae2e98f96834b0abc30a419f855e3e2a0cec29b0c29066614d8f8a832b3bec78841939df217ea0c2cef91e2106062d785e482fb16bc2f1400b8016178a0bac5e10bc505be7e5861c82d73f2c2ee41699f960ad20b1cfcd0c39053e7e685dc829b3f3415a40938126158209ec4e516bd04d626d8b60825b16745b541238a6a2da208fc3c516c104560ee81a481b303645b54107839a053a082c571018f086c15140b382da17e204dc82f0cbd02262de851280fb151c059403b8b061a9434540399a1623641468d8c80632da403e878b007600c432286a0806301f40188b6900720c0401d816f0aae132406382f7020a2d7404d81890316241c22f84a50111026e5ae80b312ba026c172816881370b3c04d81ec820b01f440983e6807301f401c878b033e1b1a01cc07d16c600e44fd87b880732d8c03e878b102600c43208105018e244c5ae80a3042a00ec2ab8b690cbe0e2432186a10f720b9c19689f909c22b8c41484d70071041601880c716ba028c5b2803b00fa2da4000808705a21ee40e8830881a3223448f826c817b104c0a6404d8c561ba201dcb6700fa1e2c0cf86c7007601f45b3878b033e0ed417a403b806201f401d878b16ce0cb40cf832b0cbe1f141b0403b96d201f40188b6500020fe41994039915a06041f1403180fa204c1f3807d16c603440638b5d026a02f40188aed0f16067c08f8fa10ab23f2c40986cd007603241a28eed1db20c842cc8dff1a161f740a485df0d822294744878302da17dc54b8f670d8e16bc3738b69009a140c01c865f07121a8437287c30c8a0efc0fa860302fa22e467a87470e8604145ae83450132048c78b89c30ed6198a082cf7f09921e3436a81c502d6098429a8e9e81a301f43c58813018e02f40188aed0d9a00ec0648a97033e1b1c0488b69009a13245ae854b077a0cdc30984050642067c01c83890d420c9c40f86e50eca07d436a816b02ca0b3c32982731186012c19a80ab0a4e0eda01dc07d018e04d405e878b033e00c40488813009a2da41f884c900720e2426e803b09522f441ab403b80720e2426e873c8063013401d854b1f96156401881351db201f40638b5d017a16646ff8d0b0fba05242ef86c1114a3a243c1816d16c6085437383450f163bb432f86a11f4220c42b38d7b15c63c5c06887b8807701f40188105020e2b8c01d8fcb026a3b640638b5d017a16646ff8d0b0fba05242ef86c1114a3a243c1816d16c6085437383450f163bb432f8fa1106235ec78b80d10f71041e01d8fcb16d201342648b6507e200c409a8ed900fa031c5ae80bd064216646ff8d0b0fba36340a485df0d822294744878302da2d8c10a878b033e1b9c1a288131dda00e432f86a11f420e2c4188567117235ec5828f170f721dc43cc8407032a33d43c384ce81a3101c0688702820b01f43c58b69071100ee5b4807d0f160e24063813516ba02f45b4804d09920ef45b2803105623dfc1a28eed1db20c842cc8dff1a161f740a485df0d822294744878302da17dc5b183471ed2078474984cf1f420f0c77c812d1e1e1ccc15382510fc6183415b81aa806301f45b18215009a2da45b283f106421e2c0cf84c9162a0ed417a810500620594232845d052e0a5414988250fee00ec03e80c716ba04d405e878b033e01345b483f1020a059426483bd076a0c8419b838909ba150c3ba84b3036e02441a8403b865a0cac36d8ae303ea295452d879b120e03243f78916806301f40638b5d026a02f43c5819f076a0bd41a28eed1db20c842cc8dff1a161f746c681490bbe1b044528e890f0605b42fb8b63042a01345b28b6907e23da437384c91baa00ec5b4804d09922d7405e83bd00fa1e2c0cf83b505ea0c8440983370712032440f85430ca612cc257875d0062))) (q (ReplayFast.packedGroup 6 0x18f4164827702761e7478b87710faa33d4429826303720bdc33b8219028a05dc136832281872c54018804316ca2c5c74483451db22d9c1a38f691bfe2d8401784ed1d3e3bb47bf8c1316be362c1908dc1001613cc15085f30e2214fc04d8cf504d60ff43ef865d114a1ae40c88889049e08841538853033a0bdc0a28f950d663c5c1c2404380862c540188ac916ca2c5c19b8b670ab22da42998b5d0c66211409380c880872d7c5b0882d1826197a017cb6916c22c540188c1301362d7403f83b701f6048c1ee833d16ce0a5402c831100862b242ac8001098e1014379850701861e5c0f682cf012200bc41d87a301d90ede5b08c1316be1c14416846e867b2c542858b6680eb01d43e94043866e2c545b38b17052a304c2ac804307ba026c5ae430b85d20c2c19e814483fb07f45b0409d87f202721d7c8d511120eba1cdcf6716ca3a7c3df868f0faa1ae44448ef50e72071414681630736084a193c2f7064e0c2a1dac2e511aa12fc19683af8632060c1d743b38d0e193446a43a7915a274c40e431386020c4c1d3432196c207f41908b5e85c3133c35c868f11121f5477a8739057223040d282e0875f1ef43ea860d10a60b860b183ae828b0b840a28212875f0bdc1d3c14d04250e7e77a820908820662169c2d316c5050e76c888902850e6e0a6838b85ee0c2c2208f7f0d650e262db88e881130224427438791b208720aecb5d13f605721c2ceed068a22120cac87d0c0a06521c0c7170b4508f604886650a6e08f2016cd091af623642e08d0916ba144c34d802c841735ec12c868f06363c0478183b30d7226bc35b820a86eb0d14776870d049e1f5415c888906e90dee444878c86eb3bd439c83619182185c0b7821302d20d7e17b830b05121aca19ecf95051206aa104cef5032a1f5415c8739034a230410441859dda1e2446a816d0f7a18340b18213029a0bdc42987d50d1e06141d983af1dea070419e888886af20f43cf821c86ab1f541a7c85305ed0a261448f68801713cc005433f8dce00c219ec6b9043b1bec10e882b0e29050e2e3818302850c6e34781830a020c6a197c8f30d710b6e74f888b05b50cb625f8778845f08bc40b819284333a7c10c4327868e3df4359432385d23e52104c2f70602082216dc70d11e60b6a18ec2d711e60b6218dced911110c661a2822e848703f412143158d660c2a189cf9506110a6e19b840a84870a6c5b041d18486154c0e8424b84963dcc25b416b9f3605aa0a7cf9b029d0c2e7cd894686133e6c25143079f3205aa180cf99029d0bde7cc894685d33dcc7c242e79ee21752172ce950fd9058e7d0816282df3e840b742e19f4217620c9c5f5032505b60b6819285bf23ec2fb422f8bea17e2063c0c7045d0b6e2df87f085b316fc77142d7913e3b8a168c23b0b1d08ce1198b5e835306a45af409b81362d8201dc92b007502f600b80bc856f0ab40dd42b5914a13640dd42b19af6041214ec6cf05390a5e14b8b60853b27cc42889c2818303041884277803e006c5b381650b59051e1708b5e821b2d8c45682b08063051c086879516c62d6c5b085b90636103c30387050e122d7c3d28030849f3bb41a2868e815302a4318414796c622b45ad877116b604345b0803b0f2a2d8c1838267028e09da102c7211a1505de77685c482cf2dac102857682870d14431410d96d22d6c0a18b6b16c214fc0a18b6b16c22d6c5b189e116be059c0868b6316b627840a18b6b16c20fac0b38a130f262c5436d82d912ca05da086c03b102a00c44ac810d0b720a720bbcb63049e16e440c8a97147215920b3cb5f16b62d840a18b6b16c62d9c0bb878b00621b5c0b342b18c5e2d8a0bbc03b16c2050c5b18b6b152e05da157c0d1119d099e5b18a9710d21252102cc2f0acd04365b5810d088d059e3ac8b6b12b2278413384f509f20bac0b382048553148c2a087a884433bb41a2822082872d840a18b5b0552050c5ad8b6316be00c43ed88b116be2d6c0188759057d0aa65b0882d11450a765ad86070ce50a2613a8f6684db171c3004183868a21f20bcc7e90551050e0c1817916d22f742a68b690a5e05e419b8b6700762d8c54b8b5b0b7227845b083ed08fa15641aa8142849f20645b189e1152e16e4378893884630ec415a418396d205e40c184050a99060e0bc8b6716b62d845b189e100762a5c297833f0306156445687eb02872d8c5ad89e1115a050a0ebc8cf04fd06e66e08d7b1baa15bc3d084b882f300ec5b18a9716c205de5b18b5b0b7227841f68819115a05dc1f4865882c31e5c29c870b0e12093a09ec381062100ee01d8b5b16c61d3c611833080772da401d8b6104622d8a099c94b057d00ee7448cf303ce370415782b116c22d9401d816104da375414485eb1bfe22943c18b5d1af604cc7448e930fda2d6c40c8ed902da2d941f88b6316d60cdc1a984c9068e13b47b48f171f4204f45ad86d316c504f6776854d06f609242a58795039e0f642b6811f0c8e09140eb813d1efd05865ad8b63115a27841f583e9057d050e5ad881916c616e42ca817702c2196436c8179028624fa0bbcb6316b616e40bb403b96b62d8c4f088ad062a2d6c5b18b610e9e27bc45687db1dda1dc467981e71b820abc7448dff054215a415b89e11e2e3df45b384ed1ed22d946bd85b9060e2da47d08147053a37540dc82bf0266) (q (ReplayFast.packedGroup 6 0x11445b188ad03260f4c17d8b610dd2073422f86130b1a152c048807f066e14bc09482cf048a078c30f828700bd05960f081a102ca132401881fd012214bc037877502fd078e3c9812a832706840f081dd0b1a014c000840508a20734018845f16c622b42a5809100fe14bc5b0879301760e9404d819281eb0b3c0f6802901e9064e26481fd01222d8413880c9032604a20f0cb63018607745b0803101220cdc29786750d4e09cc13e80e3915a271c2c5851d11d6238c32b80e28187077476c8b610062068404381fd115a09c4776834509da3a7c6ff8dd503be33d40f380c31d120a842f987111efa3c5c37387931b82026c0bf8d0b1b1a0ac40f0800707fa22941ab81910d72093c44487d5070a0ae446082eb02ee06e433b41df96c622b409141dd929a22745b1415d96c62a5c0ae41a196be05fe5b08793105a197a0aec5b7062d01463a68050810f021c5ae872082af0eac05d40878062028c03f808716be08fc000815702ba22b45b1415d883e0f6c029845282af0bd45b38455000201fc0ab8b6105ea2d9c17e86df0575055e0f581f108a5021e17a8b6708aa0c845b082fd14260004018815d12ca2b442d4855516ba14bc0488087082a114c370815703e21a4a0aecb610f260bd45b38b6102fe0b7417a8b6704e615540d082fd02ba078c0ee81df06f9057617a82fd00620574000830303ca09cc2aa81a116ce2a9c1a58a8f0b3e1b840bd88e311be270a181c55504e60c2c5b042dd96ba20d432f417f906e0b720aec2f516ce2d8417e803104e61554338823b0c56284c0008a6b14da05fc17a8b6716c20bf419080310396000423f8aeb01221d3405d8333066e0b8c20884130346000c22f864916ba20d40ae417f95ba2c340bf8303061719c40d0823b0c560c840e5852f06660cdc0488411082610543a6815709d6117c14381a313a211ca181cb5d106a157217ecb6507f2000419942f5800210140e5845085e32d843c9882d08dd047640c86e281a72d74433877d023a034c0f642518d720942175c61706150ade68581e0856b09f435342a796c613b474f8e891dda1e241a282de816f02dc2dd427795be2daa045cb5d1b3e36740de87a7086a110c0e082cf0ea60f7c04540bb8a5e0cdc1ae408b81162d743a983ad01320f5c05d822916e909ae0fe8dc11a12052433c802d0e29047e3ca811e81df1c5441e81270add01461ae80ef00a21cb2128c8890f1908c627e8cf4845b1bec017422796d6002c1d041b383662daa10cc8d50ff6193419742058fbe0ad20d9c00b0af1066e5b58793001625340b3419584761dea0b9c07916be1c1403c8b5f105a0da2033c06b00ce07da03cc1fd16d213440b98b5d00b21e4c0cd84d102e62d7402c809100f214bc0c94079812213440b98b5d00b21e4c0ca800b08fe14ec08480730ace2d941ff8a1d16ce0bd40b281a705fa01e4064872a83372d6c36b853f019201a20cac4d100b2064e3c980c9030220b432f4181819601a423882d080e714ec039810882e71e4c04d412b84761642037c06f025505461c7831f044d052e0ed8b5f1b1614641c3400784aa1f7c3a880070f0104a61678128825701dc0fb404d809a2d8a094c8c3073a04a202fcb63005600a417582e300be15fa093c7cb068504563e586af0d2d02e654b8925071100be6e081f30462052a005cb1700160d1476c8dff162a00c405c8b5f03fa37046c684f3022a1f7c4528c1301362d7437384d91a163c5c0178eed1efe2d8c27688ad024633d413185ed0e22049c0958cf5006207f45b386e70c4206e2095ce9f0b4e0dd435c8e88824f3dfc1728375097e3a22091cb610e261e5a005cb691bfe2c5401880b916be07f46e084f316c204543ef88a51826026c5ae86e71a163c5c005802f162e3bb47bf8b11160a21d44a680db19ea3a7c15b82630b4e227432f82731d1620a409189d90d720b6c33581930b860b640ca87d505720e141b0412383fa37043e387b31baa37ac18741158292081207dc31d0709030e0c0817d0a06370412a40b996c21c1405c404796ba1b9c6858263008e07f46c540b996c220b4609846e8087133c744402f805e22b45b1402f96c60cdc56480c301722c54018804316be2d840178abd158e2b245b38b051826156403f80bf1386103413985811076277c2dd827d16d2197c2c688290d2209bc2158a8502a1030e0508b5c81732c54018802f15922d9c5b280b916ba02fc2c0883b0b7609bc2c68b6881732b24050404396c2304c416865e805f2d84609802f105a197a017cac916be091c58a8b6700622c5c563802f16d2101400084511826026c5ae81d10dd6184c564863f066e2af42ac80430b760c0c5ae803101220cdc5b384050b76066c1ae827d074602e45ae8031083a09dc1b58431059e08b205cc15104a20b3c0d180b901e208e411b802908da1f42021c5b313ae2d841c68877152e00c45888b05182618241cc8115050e24840b981b3100603c4414857502560e02017cdff005e2b1c5648b17162a00c46098b6500860cdc31e82c90122030c5b4827701362d7416780fb066e2d845648b0518261dec29f823b101e206c17881a30c3e1af41438329085503ee6c68f7f16ce2d941a38ed91dda0d142768e9f00623a2468587dd03fa370412a817d054217cc3888f6902921f7c4528191049e0a9c3068b69066e) (ReplayFast.packedGroup 6 0x3ac189403796ca2da41fc81a116c60c2c5b38f7d115a19340188b6116d215b46ff83211af609646e0825502fa3a241508b6507f22e4411b82390a5a3da478b8337074e00dc5b183371efa19340188b6116d215b46ff83211af609646e0825502fa3a241508b6507f22e4411b82390a5a3da478b81471baa1e8c382870b0e1203f45af8d8d01b63b641648007114a1e0c04a812f030e029c3b980f716ba342c67a83510dce0b9c0dc83a30776077a01bc037154e2a844878aa31216363432b89c3043e1d3c4e38ed919ea0f4c33a82c713be086c27887df114a1e0c0368b610e121e8a036c6bb0382051c1d1821d1baa0eec27f8513036d00de5b3803116c22da45b2852d06162d8c19b817f0ada0fe45c8823904761e8c382870b0e1203f45af868909a20b2404a88930fe605c439a81350ff21eec0368b6500622da41fd8b5f09a22e4411c807f00b21eac22f81e90a6a0d44074803680db2d743b086e900da1d2218ac36506f202ea189c24d017506de42781de812b00c45b08b6916be036c2688b650e3e0b3432f8b5d048a0f7402c834d012a06dc066835086172d945b483f9021d04ce09081330a710c263ea8302860f35ec10d84f1060e07f42818b5f107a14642c443079b820862093c2630d720dea016cdd51b8200b4093414d8c2e0532093cd0916ba213c09381b886073da45b281c503920c9c0b1430196c6134c4eb8b610e0a09cc4a5869485fb370410e8250840306e42558cf483ef07dc5db820084633bb42ed868e8167133c05941419af609640a482150f02342c11886b6824b04940a0856285f719dc18e838485eb2d941f981a08243042c090868916c503ee74f86b901f50bc67b381c505ee05ba15dcb6103a622dc166416d9efa2d9c5b28f6708820aea0b5ceed0f7e093c0b6816a85131ae44448ef50e7217fc46081e30c2e0a2418a816285d71f542ff82ea84e31c3413842ef9d3e0b6c445827085d73da45b28b671efe0d1c15d42e99db20d1405942e7915a02843b88b5d1a1633d43738262843335ec10d84f10431020e2da8cf480ab2d7429783dd059215f40f6826f10ce0154041408d86760232142cb5d1a161b9c14242e184b6138c03281f881f7170c07d42dd8ed209bc22f4257848e095a02ec62b06a219d402e42cd8e3e026a0d5cb1f11b505361748209029a0a240d5830882d71ef40b542bb8c1a0aea0b5c60d02d50aee1a78162843319e41ab41d18e1a086435c8ed901b63a7a0d2c24f02d70d540b1414f834a0bdc0b1405180a20d6207acb5b017e03d20a6c14d029e05aa0b7c14d03a20c1a0b1c14d02c605ba079c23b0ce203ca157c8b91389082e105824e800317fc000839e853f101400082cc85370fe4000840280e714bc0398b6a8527285c1c8424b8676092a138c31b049d092e13e896b0bcd08b66e0822c842737fc131414b9af6052a0a6c14d042509265af81fd0d1905a65af81fd1b8213ca0a6c1690002053202fc00100bd05ce0b98b6a84870bc45b5400b80162daa104c00106250796000839a83c7000417041e180020eba0efc001076907760008208830b00040c2414f8002053a0b1c00102c507460008300835f000414d41998002066209cc001027104b6000812c81b3000406c41a780020bba0d0c0010a99065600086a283270004124417f800211f20bdc8e516d505963fb8b6a816302c45b54147800212620a2c001092d04a60008820822317a45b5410f8002146a076c58116d503260648b6a81bf000431a40c385762daa05bc17b16d502d64b18b6a815f09c45b540ab92ca2daa04ec94d16d5021e5098b6a80f32b945b5405f813a2daa000cb6900022d845ae87930135012605b835c8003068402f805909a20f74043803116c201fc3c980db0136241c2978079009200c402f81a100022d8419b852f0f26026c5b183dd00b213441018413039a147c0bf80c909c62154057837708d60f94385891111721e62024c45f03d214d43a9804903da02d42be40878002068402f84110682134416083dd00b20a3c1888b610f26122405a827d0a5e0fec03c8b6516c600c416789190122249c3da84c5050e0c445b18927021a2424488862b05a203b202fc1a103ba14bc19b803100fe017c483826916c6030c01881dd034207f419b807f00be241c7448e9f1bfe021c1218d0b0dce37040ef8cf503ce09546bd80c7114a1e2476c81910436136412985ef04c61ae418c8b6309da22240c18f170faa0ae4456852f04d203f41a28b610f2637542a5817f1b1a06e433b826d074e09c432f858f1dda0cd40bb88311052206c1d483ab033e0704055819f09da13bc0d282f7028a3e54173824b055e3da2055cf7f05d5017e01881a10002024429781e1080a13245b188ad00be02ac01881a103ba14bc19b805f04d200040f0854b099207445b188ad0252059416781df0122051c01881a103ba14bc19b805f000207842a584c903a22d8c456812902ca0a4c0ef809101be04440878271072d037e0d183d1034200040f0854b099207445b188ad00be037a0a3c271066a051c17181af07a20a7a055cb610f26069c178870f0ede02ac3cc412996c21e4c11c819501bf09c406481470669017e01881e103420004202845116c6073403f8b6103260f4c374805f02ca037c0f182451185017e0ee81df006207840d08001080a)))) (q (q (ReplayFast.packedGroup 6 0x244004852d0072134404a83d9013604d41228b5d00ce0fec1648234812b07342848551057900e63ca809b16ca00c4190852d066e0b242768e9f1bfe047c1248e89054217cc6c681cb1baa3b647b48dc11e2e342c3ee8149000e19e4452819105d21ef401c88ad13e611ac38587090d9e270a01cc24f0faa0c0c1c288890d7200e41ab403b9b82001c6bd8258807335ec46c40379d1212fc19682d91db2036c33b40099ed23c5c0188b61064237fc6e08d7b04b2095400481d51bd2072c6ea8751114a08ec1e58b5f02fa0ab474487830f2a026c01c8d0b03b619e41ab80a90f7a0f345ae86e716c6363401b81cd039e2d945b483f900761f5404a8ed901b63a7c276885f03a23bb41054095864237046bd825904aa37543a888a503b619e41ab83cd076602540c1403b8642370400481cb00621e545b08d7b0476026c01c8dff1a16076c6ea867906ae2d743738e8916c60f2c6c68b5f006e07340e78b6516d20fe4181803b012a3b6406d80751d3e13b435c82d6807700c400487950396026c5ae86e716c6342c11d83cb1b1a2d7c01b81cd039e2d945b483f91bfe3c5c01d83ef070a011c31680fd0b1d02a674483cd014e3b641d982e8814f2d8c5b480db10be0a9a04ac3211b8235ec0ed8dd50cf20d5c196878d0402222407e86b90c5a3a7a023cb6306423a7c369804680eb2d845b48dff0642036c0998e9f008f33d4036403b9e2e3b6442f8384806f3da478b80311bfe0c846e08d7b04b2095400481d51bd2072c6ea8751114a05f4156879516c208ec04d80391a16076c33c83570bda00ec1e58d8d16ba1b9c01b8cf503722d7c5b480db1d3e222c17282db045e1ef45b18e890cee217c16c82fb049e0884181403b806237fc1908dc11af6096412a800903aa37a40e58dd50ea222943ca8b610476026c01c8d0b03b619e41ab83cb1b1a2d74373803719ea06e4172817d055a17b47b48f171db20ecc74482e9065a1ef40c187d5007600c4004879501362d7411d83cb16be14240ec81cd039e2d945b483f90a5a24bc0238b65091e241c054842c808f011c066845f015214f2023c0090f2a011c122812a808f00c419080090f2a072c04d8b5d04760f2c5af805916c22da42688f171b8235ec01c8dff1a16076c6ea867906ae096412a81d51bd21d444528d8d0dce00dc67a81b905ca3b641d98b650a123a2419681830faa3da40be82ad0bda0ba43de81cd00d20c0c136827f0886015201dc67704da0c0a01bc23b001200c45b083d9048a1e5c384870b0a122d9407080eb07962d7c3ca809b039a073c21f860f0a7900260188dff0642370401d8b5d1a161b9c00482630296025467a4009806e3a7c7448dff064237046bd825904aa00ec68581db0fbe22943c480090cee05f41508b6309da17cc78b86b905b60b64023885f02863b6417485ff04da0c0a023c009006e3a7c7448dff064237046bd825904aa00ec68581db0fbe22943c482db0d7205f41508b6309da17cc7b48f17054e093c17d87bd0faa0c0a01dc03116d200ec2b680371d3e37fc1908d7b04b2370412a817d1d120a845b184ed0be622b45b28b91046e08e411d8f691e2e0cc41c180a70dd20be467a8ed907a6363410d82f5062613c43ef8f7d08f622940c2403b96ca2da41fc810e80132d945b483f9001215b4087400996ca00c45b483f9064235ec6ff852d1b82002421a803b0fce085c0aa8075100e213c6ea842f0a2609f424e8cf509e2011c6c64009808e36345af8b63115a2d940188b6116d20fe41908d7b1bfe2e4411b82390a5a370404a8cf509e2031c0e986e90c520cdc1e989df058e0bd4171812906262d9c2218dd5041a002415240c796be025467a8d8d00622da41908dff16ba342c37380d90371029e0638b62812b2d8c4568b6500622da41fc8b910a5a033c07580e10e9e0cc419b83e10236069c0998350808f2d8438287a2806f00c41908b63008e031c0db8b5d0dce342c0c38147006e37fc5b087a30e0a1c2c3848d8d0d9e0254122812b04221dc467a806c812b00c41908b630616011c0638b5d16c21e8c3828b5f00b22da426883dd01fa3c5c0c380951bfe3b6401b8e891af6029c45287891b820a8c0c187d51ed2096412a817d05421e0c17487bd0ada08e45b28069069a21540da81991dea0a2c1b2406d837201b2063c0c716c106de5b28b6907f204a20c3c0951db2011c01b87a31d122d8c0188b6116d20c846bd8dff0e0a1c2c38480fd16be363431c84d116ba342c02c81db11b2061c6ea820f047e0f7442a41879b8219e41ab8250828f025478b8ed904da37fc1908d7b04b2370412a817d1d120a845b18047014e22943c180370f123da415182e903061ef43ea8302818f090425887a312ae1962053c3211b82096412a87df03b6086c6858cf50482255c1554095808e217c5b1406d9d12170c3c64047806e2d845b4830b16ca0fe40d081291efa37543c6804701b62d7c38287a2808f00c46ff83211af609646e0825502fa3a2415085f3068a0cdc7768b690ada2e4411b823916ca14b47b48f171db20b2438887bd00da37fc1908d7b04b2370412a817d1d120a842f983451dda1c4411d8f170a320be414b8b5d1a1633d447e86e703b6031c02382fd114a1a1c1278221051101b66c68007114a1e2446a824f0faa214c0e4828902c6086417b8cf508f6) (q (ReplayFast.packedGroup 6 0x213a015cb63005607c419d8b61105e37545b184ed1d3e01d41248dff1d120a842f988ad014e0c8407f8d7b04b22da41fc8ed9001209d42968d8d16be370478b86e906620b3422b867519ea255c00383071dda229405487bf0d720d140d08889007100ae45680a080530d141648eed000e1c44452802783c6086467a85b50b720222012c025005200ac01380a716d201d45af818b001e0c84296800900620244143805516d20fe4190803116c20a1c048800916c62a5c012802900ea2d7c0c581f10a5a22b4034862b07a20f1c074865b09ee15fc13d880912ae256c3678a350d3a19640358b6900ea2d7c26584c901ba0dba035c78f012a161c5b381710da206b416a806f037a070c103807d03d901a65b188ad16d22d8403a8b5f03e201a42648b6710660252034cb6900ea2d7c0c5802b00620fe407584a680ab0cdc164822b0112134403b879501362d7402a83dd0d8a01a403580d301ca07dc0818857047606343e64089814e0d1476c8eed00ea09247448b691bfe0a846c68d7b04b20c846e080d91baa0cdc018852d0592001c45287830e2202440048b63152e0fe478b8e9f032213b4456824f098a1f5415c891f03de1e0433c883d0d7222241c280e1019e06840bb87950cee026c04440eb814e02442968009084a1b7203bc07516be029c5b484d1064200c4048852d001201dc03a8b5f16d213440188321012200241fc852d01d207e421384a680ef0d641ae8049085212040ff81ed00d701dc03581ac814f00c45b483f901d62d7403a8b5f01e62d8c4eb80a704ca0a6c44b80bf0811029e5b08b6900ea2d7c06d8f171bfe03ac004829916ba1b9c685832119ea098c6e0816902921f7c4528e9f1d122d8c42f84ed0f12074412787d5040a029c15c86b901e6275c05c81151baa045c42782fb0cc203bc7bf808081df002431d80ee81e722b45b140ef801204844a040eb93f6087c45a82ba818f0fe406340e19efa0202067c009033e05347bf8441029d033611782e88197097c5ad40c7880a05b204ac0090caa186a040c8c10c2e0d7c0b1407596c201d414f8b6880f70b1409882ba80eb2d9c3828075154e1b844168b690012115c23580810b9a01ec34a4081801219544288aa70e0a1b844168b690eb61c9c334807b912615cc297833702fd01d6085812f0d29019e0e2828d0716058a01ccf7d03b9002601c83011b1a00e404a8d0b00120524040400980620c84048800900ce3a7c74486b916c613b401c8b6110be3c5c7b48dff04920a842f98b6901b2375403d88a5054e1ef4776878904e21f54181838505ae2d7c6c68b5d1a161b9c03a409596c622b40e9408196d20c8406c8dd51b8219e46ff83571af6236202dceed16c613b474f8e890d720bbc02d407b82d236346e087df0ea20ec40a0405b85f60c22004c00916ca0c840e6805a80cf2d8401c8b6901b62d7c416806703e22d8c34c865e80cf00e45b08b6901b62d7c5b18067106a172434c865e80cf2da45b2863716ba01fc018403996c200e202fcdc103de075a028c3d30ed219d413782cf08be03ca01dc06d07dd00e619b805100761e545b180391812206422b83950ffe20b45ae805f16be2d9401883210a5a0b245b18b69012200241e987690d6a09bc44c80f500a6032a02fc8ad0e4501465b28031066e0c8429682c9068a00ec0e581cd039e1e545b48dff0072206467a81e71b8209540be8e890542302476c8f691e2e115c1ca87ff105a2d7468582b716be363437387df0ebe098c3c184cf0166093c3de87d500a20b3c46183fb037219dc01b83ef060501465af8b6507f200c41908091001214b40aa807b019607ec029889880770c845b2852d16d20fe419b8dff0072206467a81e71b8209540be80311d120a845b18c091036203c76c809100123da478b81f910221d3402f8d7b0ada15ac10d87df114a1e0c01d81a102520b245b38f7d1baa04ec33c88ad00ce0f4c16387690d5201441d1826f0836108c3c6803f08be3e445ae8d0901de15bc0af816b03be134427485ce80cf2d9401883211af6086c6e08b6907f204a46ea86791ed23c5c1a28dff03ce09540be8e8905421f7c45287831db23bb438887bd03423df45b389c701023da478b87bd16ca2da41fc81a11efa2d9c76c819700ce093c3ea88530392058c17b89f909dd02062c5827d0b7602043ea824f099e0d5c026884a81033da45b288530392058c17b8f911f26130c53e842a80cf23bc0c8403b96ca14b45b48337006202440bf803b04de0de41ad403b86422d9419b8031001202444088039103200c4004832116ca14b45b188ad13e61c8c4e183d312ae014422f8b5d0e820b3201cc09500723a245b2803106420244004881116c635ec12c8dc104aa05f4296874d03f2143c5b483f91db23da478b833700be05fc6ff856d0ad60404150846b0e0a1c2c38480fd1b1a00ec36789f30a6100ee77681a102520d141648b671efa375401d88a50f061c443de806716d23a245b283f91db200c41908dc10322133c268821919ea2784456874f0dd223bc5ae882300fe14d44af4067849e1f5442980010392058c17b8f911f26019c20d8a7f01020d6c0f788cf0f1a1e044448679107a1ae474f84d1046502565af870508d5019e0188b651f2211ec20d86ef0b7500e65b187950642047c5af81cd039e2d945b483f90062) (ReplayFast.packedGroup 6 0x3a7c2d3878d1d121ae40f0401596ba0034048852f16d201d45af8009002a062c16180bf0f922d8c1438a97066e19d415a8316802b0cdc00680910a5e2d8400480490c56196c5b1895b152e1a9c00a827d16ce0d9c04a40259efe2d8401281f116c622b44198094804b3df400ac00d0a5e2da42c6833704d1004e06c8b68801b003442f8b62801b009c67a802516c201d45af8b6901b63a7c00a8dff064237040b48d8d001a342c0a487df114a169c102803116ba1b9c0008f671e2e06e444582db019a1ef401480011ece3c5c00a8b6100ea2d7c5b480db1d3e37fc1908dc102d236340068d0b02921f7c45285a7004a00c45ae86e7004e33d40dc82db040a222c06687bd001200ac220801301de22dc385846b043e093c40d880f13f227bc3ea837f033a121c178839311da3ad407d8e8b13ae1612015cb6116d201d45af80011ece3c5c00a80db1d3e37fc1908dc102d236340068d0b02921f7c45285a7004a00c45ae86e7004e33d40dc82db040a222c06687bd1af6375477680091efe0d1412787d516c63a2417d885313ae22b427680cf0d660a3405c85d10412045416582b2805305b412787d4804f2d843cb870b0e1210fa012c0d916d1005601880250dce0052012cb5d096201ea00acb611bfe0c840068d0b04c6058467a400d896201ea000c031000235ec12c80a71db20c842968075049236346e08f1716c237fc0068e9f16c63a2427682a10be600543ca81cb039a22646ea82bd04de16ec0128eed068a0b243888007114a064412787d50572026c5ae8d0b00721b9c2c9812700da0e140bb80ce804b000400a81cd057a14b444c826f01222d8c3b488ad0e4500560008025002a04e45b3401596c22d8c4568001064200940138833057a024429680090caa0054062823b18121d3421980510e45009e0068001014e009415e80551baa2d8c2768e9f00ea09246ff8e89054217cc0048a971af609645b483f91db209d4190852d1b1a370478b8eed068a0b240d08711000e3df44528026804b00345b184ed1d3e01d41248dff1d120a842f98009152e2d846bd8259014e2da476c8275064214b46c68b5f1b823c5c0a98353017a1ac45b38f7d1baa0cdc0148015915a2d8400480c510661cea006cb63014e2da4190852d0012005413389e1057e07d400688b9125e14d4157866f02a60cec13e80e70b750036012800c802b33d40008b6900ea2d7c00a8189005600540008b6900ea2d7c0c4802d039e18da016c01500022da403a8b5f03120af419080fd08d62d8c048852d001203542148769115a1c8a015c02b0c6d005667a8b6116c601d45af8b6909a20c8404880010a5a005401680a716d2005449788b916c2024410186b108d61c2c01d86cf048e0c5201dcb6100ea2d7c1248e891bfe0a841908dc102d2363410a87df114a1e0c0538b6902a602f46ea830701523b640218091125e204411c83531efa14b404b810705822d8c2688001001209d478b8eed066e0d14164819503ba04ec2b6848d006e06e468586e9009a0c143b486a906261074274402d857a14d40fa802b007602143d1870b0e120a7200acb6300ea2d7c0538b6909a20c84048800107f214b40048025057a003400a81cf025a15b4015802d16ce0aa401d8085012e1e8c3b684af0dde215a01dcb6907f214b40048429084e1da44388722805b073c0fa8b610a5a002432a80c508021964391846b0ed210a428a402b8642005403a82491d1237fc1508dc102d2363410a87df114a1e0c5b080a700022da476c800904ea2d7c78b8eed00fe0a6c1a2858d005a37543888f7d060e133c01b81dc804b2d8403a8b5f014e2da4268832101220fe42968009039a054c3588811012e11ac11c876d12221094257856d066e08f2006cb690c6e00066bd80a716d20fe476c8009064201d40b48d8d16be370478b800d03e2003c0c58025005614d402b8dff007637545b0803116c61df45ae8d09059a20bc0a488d90262115c3ef84d90cf218e445283571dda17b4054834503423a241338b671efa133c67a868f005a1f5401b8000807703645b4402b96d203645b184ed1d3e01d412480091bfe3a2415085f3152e00c45b08011001e07c46bd80a71db205a46c68b5f0642370478b8dd500562d7468586e708be052446c87df0cf222941ab819101521ae444481830faa0ae4022833b0072255c4ad86cf0cb202543618f7f023a00ec040404596c201d45af8b6309da3a7c1248dff1d120a842f983211b8236346bd802b1a1623640a48dd50cf20d5c0b487df114a02a478b80a71db2064435c888903061f5415c800f006200445ae845f115a2da42968337008a0cdc0048b6100ea2d7c5b184ed1d3e09246ff8e89054217cc1908dc11b1a35ec0158d0b11b205246ea867906ae05a43ef88a501523c5c0538ed903221ae444481830faa0ae4007803100222d7422f86e7115a03fc012852d13e6196c4e6804906b2278413e8cf50e0e03c4169806d0456017405683ef086a0a0c0674045870a0b2407080cf032605dc04586770a261dc4022405581b22da201dccf5007500e603a8b5f16c613b474f82491d120a842f983211b8236346bd8d0b11b2052433c835702d21f7c45280a91e2e029c76c81910d7222240c187d50572002454b803116d214b41c282c901c2033c0c98177011619dc28984b50b6a))) (q (q (ReplayFast.packedGroup 6 0x3dfc25a803703061f5413f83ef010100465b480750021005e00386d280272da403a8b5f099212ec008c2810a19003e007801116ce2d845b48405000a08ac0038031024a02444678de90a5e002419b81a103aa16d45b18873123e22b42c584c50c561082008c0070022256c5b1800d0062024400288cf000e0024068865b02ad00460048b610caa001400388cf0022044c50a88650b4100460048b610caa0014467803103d6024419b8011001203445b14011800e003429789a9031e0d743158366801f002454b8b62800f001c5ae804d0021001e5b48dff000a003c0e0800716c6002454b852f035e004a007c007006200441e38b69000a124c03a8b5f07a20064111800f045214bc0d78d7b0039003e03a8b5f0a920ef2003c031001a00445b1862b000a14bc5b4800917ba15b400780070032124c1d4808f045209f454b8d7b003a152c0d0833503aa127418b828708cd001e007803100fe00445b18091066e14bc5b4807516be002454b80170a9622b4003805907ba14d401e829507920d240ac892703161df414384c4800f00345b480751bfe00140e08b6300122a5c190801717ba06843ca809b01b237546e08d8d1a16052433c802300023d9c78b83451dda3b641248e8905421f7400388a50f061c443de84ed03c9008e03a8d8d1a16052400483211b8220f410e85b50195005e5b18009152e00140e08dff002701d4124800d1d120a845b4832101b237541a28eed000a3b640008f671b1a00246e08f171af609640038781114a19e43c187110f7a05b43ea824f099e20f40418218801f2da42b68bdd006200441e383d10642024419b80050a5e01d45af800f002e073408381890b1a05146bd801d03da004c01a80e903f2018407c81190981004e0188b6900ea2d7c6c6832101b237546e080051af60964008852f039a035c19b8bdd028a041c2b681c103da1e040258679004600047b38f17001a0d147768ed900ea09247448b691bfe0a846c6832101b237546e080051af6096400388a50f061c443de8017001e1634009824f0faa05b2011c071037e2404377401d80023d9c78b800d068a3bb476c8075049200c40088e8916d22d7c6ff82a11b1a0c8406c8dd51b82001412c8007114a1e0c38887bd078e0f441d88493044a2dd43d387810cf220f4267824f0faa05b2009c00d0062004474483d11db2064426781511079004603a8d8d001a2da419080d91baa3704002801319ea079c0038dff114a3b6478b8e89004a133c12787d500023d9c78b800d068a3bb476c83211b8201d40b48d8d002633d410a8dff09b22da406c8dd5000a079c00388a51d121e0c38887bd02da2d8c0048a97064200c401180011ece3c5c00683451dda3b646e0807502d236340098cf5042a37fc26c8b6901b2375400281e7000e229474487830e221ef400880910a5e0cdc1ae83a30d9609f40d881c1080a06bc0d0856b0ada1e5404d80cb062e087414384eb046e122c0ce801c804b2da419080d91baa370403a8d8d002633d46ff8218804700047b38f17001a0d147768ed90642370403a81691b1a004c67a82151bfe13645b08b6901b2375400281e7000e229474487830e221ef40188b5f16ba09ac41784cf049e1f540b680c7004319fc0d0401396c60044006803101221b2c13e8009115a19ba008c01113c22d8a008cb6900023d9c78b800d068a3bb476c80131bfe0c8406c8dd500ea05a400887e70ea2229412482ad1b8233d410a8679107a17b438887bd001214bc19b81b100361be43ca800503823a24267824f0faa067400ecdff16c22da400080751b1a2d7c1908f171af6026c17884b5006e0e12008c0131bfe1e540028321001a14bc19b81b103822d845b480d91baa00c40488ed900023d9c03a82491b1a2d7c0048dc11e2e04ec00882871af62d8c7448a9704b222b44f082a1098a001c67a891f114a0c1c27888cf0f0602a426785130f7a093c42787d5006e0e14067817700be026c6854011800a0c84006852f066e06c40f6878d1bfe2da406c8dd5068a3bb476c80011ece01d41248d8d1b823c5c0088e9f16c63a244f082a119ea17cc0f38711000e1ef4452830703c900460098795001a00c4048852f066e0d741d18b6900ea2d7c268804f125e0074008828f0e62018c010807516be013c5b08b6909a2003401880910a5e0cdc1ae856b0ada0934192831107ba2d74417865e8043037c1b68311064a00fc11c8524803b2da4009892f00ea2d7c02781cf00622264483877d16ba004c3ca809a802700245b48321001a14bc19b817f0a962d9c018809106ba0eac06c8dd5068a001476c80011ece01d412481691b823c5c6ff8b631d12278406882a119ea233c10a87510cf2229441e8783099e02cc12787bd0faa05b2002cdff00ea0924006801300620cdc190852f0d4e3a241508b6301220124315827d16c22da406c8dd5068a3bb40048021003a1be43c6800500463b640008f6702d22d7c6e08f17152e0574456849d0a2e162c67a8751042a229433c8783107a1c4426787bd04621f540ce82f1070a222401b86b9109e3a7c08b88ef002b2d84417865f0422271a009c00d00620244009852f066e013402440138062005400980251a160024010801d0df200047b38f17001a0c846e0807502d236340a484d90fbe22940dd8ed91baa19e46bd88d906ae) (ReplayFast.packedGroup 6 0x640188b63115a009c00381fd1db214c40048b5d004a370468587dd04aa1dc467a82b70fbe3c5c00680210062000c5b188ad16d2009c0038b6503fa11d40058011000a11fc07b86dd04de3b6412b800916ba207c0128dc11a161f7412a877119ea0adc3ef8f17001a026404f802b0382241c6c680cb045a0054268804d069a07b400e8059008204f200ec03116d22d8c4568027000e2d940fe847500160044002847f01ee1b74137800916ba027c48380250056003478b877119ea095c76c8d8d01960adc6e08d0b0fba09543ef8099038208b400a834d009a1344001881f06a200741b98377018100861ed80591bfe229400a40199bfe22943c1871105d6098c09f401580623da477683451d1207f46e08d0b0fba09540ba82b70fbe17ac3c187110f7a2d743738014800700c45b188ad16d2009c0038b6504e611d40058011000a11fc07b86dd04de14c44fc89df1db2095c1d3800916ba207c01287711e2e0034010803116c622b45b48027000e2d940fe827308ea002c008800508fe03dc36e826f068a14c44fc89df1db2095c1d3800916ba00946e08d0b0fba09540ba8e890ee233d415b87df0bd63c5c276800d1dda3da419c890700060f6c025805900a608ac74f81c70be6375438886791bfe1ef400c402186a2007442a809f120e000a00ec03116c622b45b48027000e2d940fe847500160044002847f01ee1b7413783451db2095c6e080091a161f7412a81751d121dc467a82b70fbe17ac01c83ff1e2e13b40068eed16ba3da4270804b00b2014c32b82e304563a7c01181550be607d432587111baa1ef433c8dff003307cc41e8789061e016a001c031068a2d7401281fd1b82342c3ee825502ea3a2467a82b70fbe17ac77686e71ed2029405180990056363415880cb005e1e0c38887bd002a00c4008800b03fa134402c804d1216241429a843d04b607b439482e109c605c40328003025607fc00c8829079e05e200ace9f0322093c3ea8303070a37fc093400d96c622b400a40098022026a003c011000e026c5ae400780620044005803d0026005c32c833b16c62a5c048802116ce01cc004829300920074200800d000e195c2d884c5005a0e9c491830d100620a409b40218022002c01e8013002e196401d805119ea35ec5b180291b1a09740fe8dc104b2095413087df1e2e13b40238ed91d12008401880250022002c01e8013002e19640fe82d116d200ec0288cf51b8235ec12c825502ea3a245b182610fbe17ac0148d8d04ba3c5c45684ed09921b9c02383451dda3b6419d8a970122195c2d8874109c2342c129872f005e1e0c388804f0c5600cc47a8e9f03221e2412787d50572015435c8889007e0e147bf806700e63d9c0c082dd034500ce0188011001600f400980170cb22da401d805116c607f404882d1152e22b432b85b1009e18ac2758e891b8235ec12c825502ea09843ef85eb0052363412e8cf50e82094c0178783004a13843978f170992011c76c833b098a15ec039853b021209f41258f7f1ece28ac512808d074a1cdc7c981c103520a14171816b00660a4422f4021803a026c01886551efe00846e08d7b04b209540ba85eb1b1a1b9c1a28eed0022342c1298055005e0f343c182df007e12fc6ff865f0f8206e202acdff04c501465b18a9713c216e408e810d05fe147432b404f8a3a1442014c011001600f401484d3003901360008172809300040d940478002066a022c0010485002e000800a808700040918b6a807f00041ba403d8002059a01dc00102b500e60008226806b00040bd402d80020592015c001016100a60008110804f0004076402580020322011c0010655008600080c2803b00042944019800202da00bc0010169005600080ae80270004055401180020bca007c001013900360008276801300040434007800201e2002c56700032d8c000800716d20c846e080d91baa19e410a814919ea342c4f089f7002900060008f671e2e2d84007807502d200345b480d91baa1bd40f98249055a3a243c18b5f002200c46ff883d01521ef437380070012001432a80130d9e2d8c32b85b1152e03fc4ad8337088214bc76c8d8d10a21d042768d0b098a23d474f81910d7222240c187d5033a0bc402383ee802700245b080050caa001c00b8007002600345b087910c4a024c05d8b630c5622b44e2401793e621444e1401396c200240028655000e0eac4f9889b035621444e1401196c22d74417833716d214bc00b800716c20024002865506f20044367801316c5005e22b817e80270cdc003852f16c203fc16383708023001c5b08b5d13ee189c41785cb0abd001600389f3000a2d8c0188091003e0064297833705c60b1c1b1400596ce00145ae8b61105e2da42028020800b00140e08b6716d201d45af80090026006c08386f91af600446ea801d19ea005c5b1401d9efe00047b38f1716c2003c1908dc100ea05a46c682590f021f7c0f98dff107a2d7c1248e8905421e0c05487bd0c1a003476c84cf16d213c4289884f006e060c3ea885305ee05ba009c01316c61b4c003401396ce2da42028013003a1e540d0401d96c220bc32f40139af6342c0008f671e2e2d8400783211b8201d40b48d8d19ea08543ef81f316d22d7c6ff883d04923a24150878301521ef40068ed9099e2d9c00281ed0096004c6ea833f0382)) (q (ReplayFast.packedGroup 4 0x112000c031001a00240038b651d122d8c0fe84ed115a000c0078013002e3b6432c80910a7600040018013002e19640088005095633d2002c03116c6001c00181fd001e0d1476c8f1709da00347768dc10012342c3ee825502ea2d743738f691d120adc3ef85eb000a10d40268e9f1af617cc4258711045a1ef40c8824f0faa0c0c1c288890d7237fc1314005806207f46e080091a161f7412a81751d120adc3ef85eb000e2d94001800f0a7600d41a280910026005c32c8ed906762da478b800d1dda2d743738f690022002c6bd88fd020a00bc3c180050e22093c3de87d506060e1400c84431bfe098c01b801480332d8c17181ed058e211417640019efa00041a28f171dda07f46e08d0b0fba09540ba8f6916ca3a2400d801f009a21ec74f8dff054217cc15b87110fbe1ef445280188003000422180311af60d1478b8eed1b82342c3ee825502ea2d7437380111bfe010c1508cf5056e1f7c45287830e22098c1e6803f002a12fa000c031001e0cec5b182e3058e09e413e800104e6038c5b540198c1a06440d24015896a3634416846e8017004c00b8659002212aa002c03116ba1b9c6858e8903fa084c2674003806207f46e080091a161f7412a81751d122d8c456877119ea0adc3ef85eb1e2e00347768b5d0dce001c0138ed9068a) (ReplayFast.packedGroup 0 0x2d840008b5f0e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000802000040000000000000004a010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000802000040000000000000004a010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000802000040000000000000004a010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 85, 87, 90, 154, 173, 183, 207, 219, 234, 250] 0x40004000800800000802000040000000000000004a010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)

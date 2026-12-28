import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a25442815) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x6a0940a805)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023e4708d9)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xa213424845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f4788c1)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (.fork (leaf 0x16e2cc53837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11a884)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d2344648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1de39c718c7)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15229444885)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23846c8d7)) (.fork (leaf 0x106a0b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1ce2a453887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbe57523a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x105147) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc28831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1111e9)) (.fork (leaf 0x1922a444885) (leaf 0x132834))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb0559232)) (.fork (leaf 0x10d1b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (.fork (leaf 0x1ee2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xf21c434849) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422644a819) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1131ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c234464891)) (.fork (leaf 0xfa1e43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a24446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1c236450899)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5d83f)) (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1f5)) (.fork (leaf 0x13225c49817) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc36831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2cc49833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf21a42c849)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10613f) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1622844888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c888)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c44819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x820f41081d)) (.fork (leaf 0x1d62b45582b) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2384688cf)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18a25446885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a31446885)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc76871)) (.fork (leaf 0x13a25449885) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc057923a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322540c815)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46c879)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1121d1)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15a2a452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb7d68236)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762d459893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3205404805)) (.fork (leaf 0x1d22a453829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225442815) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10615f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb21240c809)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a2334658c5)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c23045089d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444887) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e2cc51893) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x19231c24847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1b634c49853)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1422444788d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xba56d2d8)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb4561234)) (.fork (leaf 0x1ea2d452835) (leaf 0x1847012aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a16d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442805) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a25446885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc3a869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1ce2a453827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x13225449885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10915d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e25c49817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb214424847) (leaf 0x3205c0a813)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b434831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb155b2b4)) (.fork (leaf 0x1161b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43584d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23643c859)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbc5712e0)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e438869) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13225444819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e234464851)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b886)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1201c02803)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16a2644a885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc257d23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda19431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c230450899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a454869)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x119802)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19e32463847)) (.fork (leaf 0xf61ac3182b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe21b42884d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c44888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f238)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1822c450841)) (.fork (leaf 0xe21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1422644a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfa1741e81d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15229451885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e2304588a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a25449885) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e21c434831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d2344648c7)) (.fork (leaf 0x1da1f43886d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744d88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621441803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e46c879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x820fc1e83b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb85692d0)) (.fork (leaf 0x16e2cc53897) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x19a32c4584b)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c43883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a2cc51893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11221404805)) (.fork (leaf 0x15229444829) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744a885) (leaf 0x1378be))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e21c07807)) (.fork (leaf 0x1d22c454829) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1131cb)) (.fork (leaf 0x1de1fc37867) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844e891) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15222443885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae34c49853)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c4a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14226410819)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623c4688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb3d60234)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x19231444885)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1c23646b899)) (.fork (leaf 0x10c177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x15229c43827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbed7623a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16e25c49887) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423845) (leaf 0x19e23c2780f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c230450821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1141b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae32463847)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e2bc5588f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21c434829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1b22644a889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x202384688a1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe21a418829)) (.fork (leaf 0x1622b45588d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c234464851)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x202384608a1)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df5bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e21c43786d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c22844c891) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23a464869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1762cc51893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x19a32c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4c018)) (.fork (leaf 0x15a29442825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a22844888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbad6e238)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac5182b) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411822042804) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d232454889)) (.fork (leaf 0x1822c456831) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc34859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc74871)) (.fork (leaf 0x16a2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19216424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d459895) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ce38c33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x64048)) (.fork (leaf 0x16e2a453887) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e474879)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a2a452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb8569236)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c23045089f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762d459833) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9211404805)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815f) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xd219431825) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc36851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16e2cc51833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21a428849)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a22444788d) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c808)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x112a23)) (.fork (leaf 0x1422644b819) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4582b) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744a81d) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a25444885) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x15a29446885)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbfd7823a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3045f83f)) (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b428831) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1c436865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a626c4b893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d474879)) (.fork (leaf 0x1b22844c889) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a27446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7567236)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x12e23c44887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a20c02803)) (.fork (leaf 0x15229c44829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e2644b817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1a23344684d)) (.fork (leaf 0x1e21c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1822844c821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13222442809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x119882)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x5a034)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625c4a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22844c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x188709610)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d88f) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422744c895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d434859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x13a2644a885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b895) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13225c0c817)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1a232463889)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621c41803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x105177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1d42a835) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1b632c4584b)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x9a11406805)) (.fork (leaf 0x1d22a452829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc458123c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb60168c0c86030bec180c30317f90bee17d8301855a2f9a17dc2f505f70c045ea42f5854e0bd617d8bba854f2ecc153c2a71769054e631815382a63182010c02105eb0bfc17ac2b305eb00b417ac30305eb0ab417ac30105eb31dc17acc7905eb318417acc6305eb00a417acc5905eb03cc17acc3f05eb30b417acc1d05eb303417acbfd05eb2f9c17acbd302a72f1c0a9cb07179103ce63180f398c203ce61880f3963230ca014cc6300533184014cc4700532c7c6244021805200861818021805a008617f802185660086156802185f6008662e802198be00866238021989200860a9802197ce00865fe8021981a008660e8021985a008661f802198820086618802198660086615802198360086605802197f200865f28021804203ce5dd80f3979e03ce5e380f3979203ce07982f58c422b2a010cbb3004300845da41538602054e17d815397a6054e5ea81539792054e5dd815382a62ed2014c2f500530bfc014c2b3005300b4014c30300530ab4014c30100530bec014c2ef0053310c014cc45005330c4014cc2d00533074014cc0d00532fec014cbfd00532fbc014cbe700532f4c014cbd500532f1c014cbbd005300a4182cb9f17490c0e1568303860a2fa2156cbdd055b0ab45ef42f585fe0bd617a8c2e85ff308417fc00318450bd615982f585ea307a159cc1105670acc60942f5805a0bd617a8c0e805b0c24016c305005b2ffc016cc01005b2fbc016cbe9005b2f74016c02d17bd0bd617a82ff8612300a17ac2ff05eb0bd45f642ff86060bfe17f8bda86070c1c181c30317890c1e1858307860e2ec2185cfcf06173f345ce430985ea0c261828bea85eb0bfc17ac2f517b10bfe18182ff85fe2f0a181c30706070c0c5d743079f9a0c1e7e58b9a860b0bd4182c30117ad0bd617f82f585ea2f0217fc30305ff0bfc5d643039f960c0e7e48b9886030bd4180c2fb177d0bd617f82f585ea2eaa17fcfc905ff3f1c5cb42fb85ea0bee1778ba885eb3f1c17acfc517290bbe7e282ef9f862e4a170c2e11efd0b961708f7c85c73dec170cae11ef1002e0058e3085bf002c71742db801638b216cc00b1c550b460058e288597389c005cad71c490026004800b96ba002a164c00905932d6c00540078012001e5ac800a800b0014003cb53000d0b1e00282c796a2001a161c00505872d3c00342c180120b06597800a80070014001cb17000d000600080039626000a15dc00105772c4400142b980020ae6587800285670004159cb0d00050ab600082ad9612000a153c001054f2c0c001429195c60a4656c8af2851f2b84147cad715e10a3656c828d95c62bba145cad705172b8457642899346002a142c9a100150a0e4ce800a85032664005427f932a002a13ec993001509ee4b4800a84f3259c005427792ca002a13ac963001509664b0800a84ab257c005424d92ba002a125c959001509264ab800a848f253400542459296002a121c945001509064a1800a847f002c11fc941001108f6005823d927e002211dc00b047724f40044239801608e649d8008846f002c11bc939001108d60058235926e0022119c90b000d08c64848006845f241c003422d920a001a115c903000d087e46d8006843b2364003421b91ae001a10cc8d5000d085e4698006842b2334003420d800e08364628004840b001c102c8c30009080e003820391820012100c007040322fc00241ff800e07fe45e800483fb001c0fec8bb000907a6450800283cf227400141e59136000a0f1c759000507863ab800283bf1d5400141cf8ea6000a0e5c751000507263a78002838f1a9400541c38d46002a0ddc6a1001506de34f800a836b1a7400541b38d36002a0d5c699001506a634b800a834b1a54005419f8cea000a0cdc6730005065e2f08006832b177c00341938bba001a0c8c5db000d062e2eb800682ff1754003417d8ba6001a0bdc5d1000d05e62e7800682ef172400141758b8a000a0b9c00302e7170c00041718b4e000a0b7c5a50005059e2d1800282c31684001415b8afe000a0abc57b000505562bc800282a715dc0014151889600220a7c449001105362238008829311140044147888600220a2c43d0011050e210800882831074004413f8836002209cc41100110496207800882431024004411b880a002208cc0090233100c00541178012045e200800a822b002408ac3ff0015044e1e98004821f0f440024105879e0012070c3cd0009033e1e5800481970f2400240b5878a0012059c3c3000902c61e0800481530ea400240a787460012052c39f0009028e1ce800481430e6c002409f8732001204ec3950009026e1c9800481330e440024097871a001204ac3890009024e0028093870e001a048c00501230e14003408f800a023e1c18006811b0014046c37f000d0216002808586fa001a03fc369000101f61b1800080f70d74000407983ca000203bc1e3000101d60ef800080e705f4004407182f60022037c179001101b60bb800880d705cc004406782de0022031c1570001017e0a9800080a702a4002404f814a0012025c0a3000901260508004808f027c0024045812a0002021c08f000101060468000807f01ec000403d80ee000201dc075000100e60398000805b01c4000402b80de0002012c06b000100860238000803f010c000401580820002007c03f0001) (ReplayFast.packedGroup 6 0x11bc221c467051d11063fc8ad2887f17ac21fc603051909961328ad0887b0b0c21ec4af072d10be3a0842f8e9610be140840a82932b9c0a4c54d02930524217c46f051d04ce325813382662b4a216c67f15991096254842596661292210c68515a90c961928ada883f1d0420fc74b083f0a0420fc9bd052110761da841d875a0a2a1cec39d083b28fc20ec24b083b25dc148441b95ce106e04f841b814615420d3c6df034f069c56844199de210660028ef2882f1ab438741498a9a05260a48550882729145724411937e29da207c9190519077e57381df9546077e55081df83be103e0f48aea881b2a84573440b8e320a42204c76f0f5d101e5218407971228fa202c76f0f5d100e5738403953a100e1158aa28803050414743ff8b7222421fec8ef07fb2394146405b80b60ff62c98ac887f727041fdc45f15b9051e0a383fb829e129a1fcc16907f31a0456643f7969a0fde22c83f785f6128a1fac4a707eb2d3425143f384360fc60bc828c87db07d41f6c6b30e190f9e487828c87430e841f2c6dd05210f8e4b983e392fe0a421f0c2a507c30afc19b43d38e360f4e392829087a30b7459e43cf91662b7a1e6ca1b079b284c1e6cad1079b136c57343cb88660f2e21a83c98b321c121e3c5bf15b90f1636283c58d5e0a421e1c0c1020d0f0635b83c18d520a421d7c8f9075f23dc1d7c8f1075f041c1d7c06515b50ea62a98ae6874f0b2414743a58e3a0e9635787488747154457343a195a20e8636883a18ee21f721cfc6bb073f17d43d4433d867a2b521cecae5073b29141cecb8514850e6e7e08fd085770aec759439985763ac21cac2bb1d5d0e4e15d8eac87230aec75540f381e635a21c7c0f31acd0e360798d64871703cc6b1438981e635821c3c0f31abd00860108cf881e303c4670438581e2337a1c1c0f119b90e060788cda86ff03c466c4301860232ea1bec30119710dee1808cb686f30c0465a4371860232ca016c02d19510db60168ca6819b03346454369819a322209dc13b18a50d9e09d8c50818b031461b4365818a30d217fc2ff184d0d8e17f8c2485670acc60b43618566305209bc137180d04d609a8bf486bf04d45f942ad855a2f8a1aec2ad17c10a9e1538bb886b30a9c5db42ef85de2e9a1a7c2ef17490d367e18b9086972b64440434995c61e3219ec68f067b0594565433790662b52198c7c104c500de01b8ac8865b1dbc196c3270653133456843278ede0c9e3bd832384c62b42190c6b30f510c761528262863727cc5234319915e2b7a18bc6cf062f1b64148431595aa0a72189cad306271924189ca590fe90c464dd8311886a0c3e385830d8daa0c36372829086170bac18f430994a229ea17dc46d05f711d414742bb9d4e0aee0008ea881e7356c079c2bb1ab900b6066802d991e00b601680f285eb039c17ac0e905eb2b4417ac28b05eb187417ac2c30519033609d80cd819a0bd2016c0cd005b00b462d413b818a04ee09d8c38819b04ec066c2fb1879031661880c5986602fe05f80c5959a03162f980c58c02031656580c5818a2b2205fc0cd017f02fc184cac9061317e456542f598ae0bd663782f598e20bd60148c50827704ec17ac2ff185104ee09d82f58566306209dc13702770bd46044137826a04de09d8bf6826b2fbc09acbf10117022c09ac5c11599022e04581358b7a2b22010c0f10043008467140f199aa03c61608cd680430084078c02d01e30bec078ccd101e332fc078c30701e304d4078cc7301e33164078cc5b01e3311c078cc4901e330ec078cc3101e330cc078c0f1026f187c5654135860204d60108135827604d617a8135856604d617d813585fe04d66688135860e04d66698135997604d61828135994e04d66468135826e04d65fb8135981204d609a830998320c266148c3c860f32fc183cc61060f2c8c6314305997e0c1664a83059656325a09ac13b026b0bd409ac2b3026b0bfc09accbf026b323409acc8f026b31ec09acc7d026b31bc09acc57026b04dc09acbf7026b302409acc19026b30a409acc39026b30c409acc33026b04d4182c65b159904de63e813798f604de65f813797de04de5f88137826e0c1632e8acc80430c04010c02119790c066578301857232c2010c02106030bec180c02d060332ac180ccad06033254180cc9706030c04182cc3b060b316c182c0f3060b3234181cc7b06072c9c63e40f381e631ca180cc9706033254180cc3106032c74619402d85f600b60168c4085f70bec180c2ff18550bee17d83018566306a17dc2f505f70c0460540218276008217ac13b05eb0bec5fc413b82760bd61568be482770bd409dc2a702770bbc09dcbcf02772f4409dcbc702772f2409dcbb902772e9409dcb9f02772bf45d04021804204ee17d813b860204ee016813b85fe04ee159813b992604ee079813b98e604ee648813b98fa04ee63d813b97f204ee605813b983604ee615813b988204ee62d813b987604ee61e813b986204ee619813b985204ee60c813b981204ee5fb813b97de04ee5f8813b82760c0e3308acc81e700b4079c2f501e70ab4079c2fb01e70c04079c2b301e70bfc079c02901e703cc181c153060730fc181cbcf06073164181cbe5060731d4181cbf906073154181cc0b060730ec181cc1b185500b6016830385fe30b2016c02d06070acc60e402d8602)) (q (ReplayFast.packedGroup 6 0x314016c2ff005b0acc016c137005b04d4016c2ad005b0a9c016cbcd005b2f24016cbc7005b00b407bc59b159500b6177802d827600b6062802d85fe00b6159802d826e00b609a802d855a00b6153802d979a00b65e3802d805a03de66680f7997e03de1b380f781ee311a177c2ef06030334180c02d06033334180c30718d50bbe01682ef999e0bbe1be82ef999a0bbe1828ca282a7054c177c02905df0d9c636415382a60bbe15382ef979a0bbe15682ef826a0bbe09b82ef85660bbe17f82ef818a0bbe0148c4c854f0a9c177c2ef06030d34180cb8f06032e34180c34f06032e7c180caf7174100b6180802d805a0db61b4836d98fa0db663d836d86da17e664a85f9964e325a2fbcd6d0bef1d9c6b545f38be617de56985f78bee17e656a85f99bfa17e61558dfa8be717cc2fccae70bf337f42fcc8211bf517de6fe85f7858a37ea2f9cdfd0be70adc6fd45e59d9a17961618ece8bc33cbc2f0c0071e61177e7a285df886a3d0a2eecf4d0bbb00247a745d99f4217667d185d98bb2176e52d8ad28bb33e8c2ecc5171f41175e7c085d7940a3e0a2d1cf8b0b473e342d1c5a30b6b070457345a38b4616d62da8ae48bab26242bb416f88860ea20adc16f02b7056c57545d38b22174e35d8704804b00942e9c00f15d1174671985d1907638d22e7ce450b9f391c2e7c8590b9f2134575400d806a0036009800d801a2ba22e6c0db0b9b037c57445cb8d661c122d2c2990b49172635981268b8f1f6c56845c58ec2148229acacb0a6b015c29ac5290a6b029c29a45c3800a0a322e0c4ff0b8313342c445bd8eea16f61058ad08b6b3e2c2dac4cf1f1916c67db8fb88b5f133427f45a9852a16922d3c2970b4b1c8456945a39f16168e1e68f8c8acb1dbc2b245a18c7a2b2a2cecc470b3b183c624459381a20e5a2c7ccfb0b1f1b7c67e44398db62baa21ac435087310e42c7cae50b1f262c56d458d95ba163644a858d96fa224a097c12f15d115ae2b58ac88b132b9c2c4c1c10b01160e15681348b032a8c573457f9c6615fe4228e348afb181c2bec60d051915ee5528ae68af32b9c2bcca9f0af32de45524553953e2b9a162c2c50aa515de35a85778b221c122bac4bb0aeb12c453e456d95ba15b61aa856d95fe0d6a2b4c8070ad3203c2b4cad30ad307dc568445d93e60c821e3c45b078f11741e3c3c70e81127e35d849e8acf2b2c2b3c5350acf039408443cb8b320f2e4c48704824f10c4093c3cb15b5047608e8127824e0a2a2b2cad10acb20043ee41a1834215960cc828e8a6b2b2c29ac5290a6b142c29acb150a6913e626684f88abb07dc2aec20b0f610b1615f82c590122b4a15bc2b7058b0b142aecad50aa720445684551941a0a42057cacb015f035c057c0af0221152e424854b90a213922a3c9010a8f23f427c41318262151e099828a84c7205c131c80f04c72b44131c19904c7081c132402b95ba00ae1a8802b80560d6a0cecad1033b09840cec263033b037c0cec19d15d113563bc87aa882b2b2420ac573082b2d8c2b641c189aa07065118ad0837306e40e0c1c10829150e56885438416098a2a0c35115b906b60d6828e8a770edc145453995ca14e6072853981ae14e61458539895e14e61db84fc895712ac5684537815e14d6061828a8a2f294c28bc51715cd0d4e1a98adc8a63291c57244d5879a135626a8ae48a3b025428e452f95a214be130852f8ef614be1058ad28a5b28fc5724529959614a6084852995f20432130c26115a10c6e572831b941a0c6a292c4fd0a4b2d7c27c452389f22b92290c6b30e81147656e851d85ee0d4228dc2eb06a114665738519855e146626683a28a2323a4288c8df0519143e572850f930628fa056c0bd015b02b4145447b847a11ee11a847b88f6143e2738ae68a1b2b44286c76f0a1b206c3ee450b820e2b2a280c2af0a030a94280c2b10a032b9c280cad30a032944551431b86362b92278cae709e32944278c80709e32abc55143bf87720efe1df84f195be13c656d84f1915e21a218fc31f15b513be56684ef89c613be57584ef8cda13be0b8874289d3272c274c9c50521097e12f8ad089cf276c273c9e10521139631f84e58c8e2baa1f2c6d107c9138e2d684e38b662baa26fc5bf09bb26fc3a044db915e136e45984a089af02fc26bc0c10f61131e56484c78b72131e41c856a898b273c262c9c90521130e1b784a087db07bc1f644c195a2130656984c18ede13061d084b38e421fea255c76f15a5127e2fe87a88933060c24cc18d08850e8656883a187421f7224bc9ad092f1c843a1448f95ca123e4f9848f957628fa245c5fd09171aec3d8448991fe0ef61de8ada890b1294242c425090b07d4382425d84ba2b42241c97f090725cc241c70109070a44241c74109070a043a544819592120657f803380662b22234c4691dbd11d62348edc88cb119479e447388ca3cfa238c4691dc111b62348ee288d711947a044699db211a61638eda88cb3ce4232c2c91e75118e5688463855e0972230c43f08c30a34230c7730f61102e390840a88972b44225c2af0895106620c8ef688ab106477a445388323be2228c4191df5113e7b0844f88f63d8a226c801089b201c226c809089b2b44226cae70897133412e4449959a112621f8449851a1126321866c888f1a24223c67f0221111600384148887) (q (ReplayFast.packedGroup 6 0x4dc662437d994a0df223acca306f90dee650837a88e7327c1bd437988e60de2159cc9b06f104de159813688e73274159c2b318fd04ee1598c8281e304ec078436786ce03c2159c2b318c911c663482b38566312a236c2b3189d0a9e153858287373ef41cd434d971a0d32235cb8f06990b86170862a85cb0b9435142e385c6168a170c2e10c690b9617286a485c70b8c2eb446988d2196a232c4650d59115622a85dc88d311a432f446588ca1afa22ac4550bbd11a6236846a88cb11a4239445588aa1192236cf2d0cc511a679586c088ab3ca42f0445188a2199a229c4530cd1106620c86ca871f0e3c363445188da1142229c47108a510662348418871f0e3c22a446d88da3bba238c4711dd911a62348eea871f0e3c774446d8be611b2238c5e508e111a62ed8468871f0e3c23a45f39d9619ba2f2cec90ce1176e76385e4871f3b1436742cb9c1e0b2a1c6c6890c7d0e2e349867287131a5433a43878dfe1baa1bfc7130be50dc636c83719bae1bf21b2cdaf0e2d03ce079864686c70e3c34e4361871a1a7a1afc38b0e510d761c4872a86b317dc1accd45070d0bfe660837e826f32641b840c5826e0312159c2b306c904de09b82fe85670d641b14137826e0aca1acc36106b330141acc35f06b32f2c1ae434d86b20d361a68ba28a2f145c2ed47f78c4a2b6a3fac3b70feb2b443fac76d0feb0ec43fac28b0feb07ec3fac4eb04c11fbe2cc87ef8b3e1fbe05f850a8fdb3eec3f6cfbd073517062e08ae4862326ac188441780ca105a2adc6c90ab5120e37d8482873b0e7457247758b321dd22c9c2c30b250aae15482aa8c47166431141b9800e06e2290c1f50a411f8e3468ad48fbf10d44c7415b8396056a27bc4f715c90ab61568acc8227044c56641c194a60702292c52515c91f7614b8ad48903120401b40ab800602aa143c28715a5096e12d8ad08a9b153457347db8ffa2b4a3ecc7f515a51f5e3fb8ad286af0d5c56e47d589ee2b923e9ca9d15cd00c60188ac88fa3290457247cf8ff62b4a3e6c7d515a11f2e3ef8ad08f931f7456847c78fb22b42336c66d15991f1649a8ade8f7f000445147bd800a2432353c2c10d4d178e00185e285eb036417a42c9859225aa3d1c2c711b90ae64358ada82b30ae40ac454f8a9e2b9a2aac55515cd1e764378ada8f2f001c4aa410d821a2b2a16ec2dd15a913ee27d8ae489ff13fc5724407880e2b923c8ca4315c915ce2b98ac88ae315c4564410982122b2a085c10b159504460888aca8297052c566435586aa2b721cbc2c3072d0d6e1ad8adc806b00d4564402f805e2b223c7c86915b51e364338ada8e7f0a0c39f478b95a61e2e0d9878b836a1fea3c4c89115b91e1e56587878182041e02c81068f0b22bc4f6478395761e0e4f98a768f0326043c0c97505211dd6565877580b61dd62c88775815e2b223b6c0d70edb039414547678586233a3adcadb0eb70ee4185c36f061701641854759854a1d66157875995a61d665288ae68eaf02c43abc0cb0ad91d56572875595ce1d56266875587521d5624684fe8ea70a943a9c2af0ea72b4c3a9c30915cd1d464e8875193a62baa3a7c9e50e9f278c575474795ca1d1e26684fc8e7f09d430045b587ca1c321e6c3cd0b691a060b686818d022b2a39bc5f106411cb64fa872d957629da1a8c08b06a316ec1a842a7854e2f322fbc5f71add1cae2fb8d708e5317dc6b9471d9b8a372238dcdc51b951c5e6e28dc68e2737b46f846ff9bda37ca37ecded1bdd17ce2f98e008dd717cc70146d98be637fa2f2c5e51da51b3e2f28ed08d973bf478046c79dfa3bfa2f0c5e11e651b062f08f348bbf177c7a346bf8bbe3d222eec5dd1ea11ab62ee8f528baf175c7c246a58bae3e1a2d1c5a31f1d1a8e2d18f908bb317647d246a18bb23e9a34fc5f71ae91a762fb8d768d3737146e646999b8a373a34bcdc51ba11a566f68df48d2737b46fb46899bda37e233ac5f31c0919ce2f98e068ce3179476a466f8bca3b5a334cefd1e05199e77e8f048cc7178479b465f8bbe3d2a32dc5dd1ea9191e2fb8d788c7f17cc704463d8bb23ea2016c02d19e918d62eb8f888c57168c7c9402180423442267c769099f1dac25041898e52062638e8290830306040c4c189051d02a656580a98152133e051810c879b133c1e6c3cd15c9105e02c841780d2105e20b8ac88ab721042adc9b112a915662ad85598ab22baa314c6250c532dfc314c4350c1d189e35d8ac889fb13f4572462591ea2b7a311cacb0c471644311c59f0c472b2430bc0b90a15184e3838613834a1c12307c4f715c916564c285958eda1c122c2c5950b0b1614575460d84ea0a4218ec31d15a1182e4c2860b931a1282155c2a505570aac305cae70c172b44305ca111541181e38286078e1e181e4b9860183660a422fcc7730bf3179c3d8456f87ca1c3a299ca010f511426324844086db1dc43d8434f95ce0d3e2848ad2838307041a7c533154906460bf84408317062c0c8c19108810cce35a83338b6e1d02195c76f0f610c1e32183078c920a32182c56f15910ac61588305904a2b42180caad14f50bbe19582ef86662ba2089c0b50227044c0a542ad81620ab6070814a82d305a4156c6891599054e38c8748826b19fc565412b82560a2a07bc3e50fb903c60a98c6a80430084016c0f1005b0bbc016c13b005b) (ReplayFast.packedGroup 6 0x22f638688bd8e7e1d2245dc3c10e1922d62db8ac8916725cc3e848a581de1032451c9ab114726ec14848a188161f5a374c98915b50ac61588ae68b8718742e1c5c305151b9e37486e6866b39ec19ac3351cf117a62f488a18bfe0a3244fc1b70e150f0e56583c390f60f0e38383c395920f0e02d83c291372b9c44dc6431137226c18346e78dce0a4244ec8390f11226e077889b941e103201fc353007f150401fc03f113701ec574412382461db244cc28b11331db444cc1fb04c1225e5288a7c85df037c177c0db05df0bbc3b648958eb229f2449cae711230aa456948838172220e31387a891032b2c440c10d11032c14088487d8c9a21f6322828c90f71c3443dcb610e0d21e62ee8d8490ef2b9c43bc91b10ef275c2bd48739c6621ce1768e3490e31dc4438c6ab0f5d10e636b8438821f043c1aa4543864e150e2a18ad2857f0afc2a1486f8be22b32436c80710db15a4436cad310db0afc191486b95ca21ae3a0886b885e21ae4bf831f848a14b2173c2e7072d028619280a181420c7a434cae710d30adc2a648679a5a219e0c48d2a90cb2b6c432c36f063d21666bd88598b7a35f21f3cf6307cf0bec7b042159cf6085673c8215842a0f9e4398aea834733f40d1c1a319f503be48a83e681db03bc076c0ed051506b60d381ac90a30b0427348038e92200e0a98802909b2b94426c9f9109b25fc296412998fa04a60948c7a842b39ec10ac87d1cf105f610a817d851a05f60be884d82fe1a9a28dc51b15b921264d688498e421d12037c06f0801211e2178ad2908b27e4422c97d108b20dc3cb483b884620ee214828e90673d8c419c4e71ec1209e3c083c889bb16ec26e4825852220963bb88258e321f3a411c52d1047092c209481b937e2a0a40bc843060920467b1881193aa3d82404c2f908890bc6178844490071c8414847fd9cf61ff643b8e788ff739643fdce550ff71b643fdce710ff739b43fdce890ff73a143fdc6950ff71a4c3fdcebf0ff73af43fdc6eb0ff710643fdcf210d351fe62698522869f20041a7c80f069d04fe09f828e8e63134c27e44fb876213ea395c3bb0e5723e4572437786ee2b6a1c8c3911d711ca67328e828ceb399473e46359c72392a1bfce391ca10b2e1bf82ca86e30dc416545a38b4618d22fbcd970c690d966cb836486bb0d746c0435986b236022adc55b1a6117ce68b8d308bcb156c69b45db9a2e34da17fcceb1a010b466758d06854f0a9c17f42b385660bfa09bc675026f04dc168c2d106ff0dfc2ebc5f70b4717cc2d1c5e506bb0d742c1c5db0ab7175c1c0c5a30703160c1c0c2a707010de64bc855a854f04ec1bc40c5854e0312389c2a70e25033615380cc8e370a9c38d4675854e19d209bc2a7026d0b4615382d086ff0a9c1bf45f7854e17da2f9c2a70be5179615385e486bb0a9c1ae45db854e176a2ebc2a70bad168e15385a28b070a9c2c14381854e0e021bcc2a706f111b6153846c88e30a9c238413b854e04ea38bc2a70e2d0d9e15383668cb3249432c471d93ce220a270c9e70e6106c6513899081e313840d840cd81e2033238dc0f119091c5e078871a86cf0d9c38b471386ce1c4a236c46d190111c62388c80818b0314640471b88da321a38bc471190d1c4e0628c868277031409d46a38d463eca31ec63d1f611bfe3518fb085c33dac17046fd9ed20b8234fcf6b0d3d1b067b4869e88d311a47af469b8d363d7a228c4510d811a6634c86c08dd7114478a42bb9d1e0aea34bce8f0d2d1b6674686968d9f397473a46cb9cb639d2333ce5d1ced002e0058e42871b199c1c646738cce19ca331c6630ce51b1e6c68da688eb36346d440f39a8203ca010c0211a510df60108d2686d30da41be40cd819a11d2236c46d18cd03160628c6688e3031423846ad9f6a3ee21a6cba1069911ae5d0846a88cb11947ae445588aa3d6a229c4530d591b062298f168833114c788438f88320e3a35fc4191e191ab620c8f12871f0e3c78746a5871e3c2a062c0c5189903c606280f088db0314236463d9f3e18f2351cf9d0c791a867cd86a08bb33e642ec42e19eee0b8234fcf7505c10b967b982e48d3b3dc417242e39ede0b8a234cf2708d11a6e792846888a33b0c22846999d82114215dcea505751a5e75182ba87333a841cc46959d3e0e621cace9d07291a4e74d839487273a641c946899d2e0e4a1c8ce95072119d633a8e4c826f04dc71d4675826e38da005ce2100150b7e70e82de85b7386416d42d99c2a0b62168c67505a10b2e70882d0826f04dc1654675826e384a1c6cdeb071919ce6f4838c8717379c1c546719bca0e2a1c4cde3071119be6f08388870f377c1c346699bba0e1a1bfc66906fd0dc66ec837e826f04dc1b84669826e376a333cdc30d2d198e6e086968cbf36fc34c465b9b7a1a62323cdbb0d3518fe6dc869a8c6b36dc38d462b9b6a1c6a2fbc5f70e390d966d8871c826f04dc1b245f79b6604de09b8d948be7366409bc1371afd179609b8d8281e7355c07943639aaa0d8a2f0cd5306c50d866a883608bbf353c1b0435f9a9a0d7a2eecd4b06bd0d762ee835c86b3351c1ae4137826e0d622eecd49026f04dc69745db9a6604de09b8d148baf346409bc13719fd168e6818137826e33a22c1c13719d90e1666483848707331c1c143818b060e0217fccc3070104de09b82fe8b07)))) (q (q (ReplayFast.packedGroup 6 0x2b4a006cac9001b0dac006c343001b0d1c00649b78862183a18ec3e5063b0c3418e49b195a226c626889b182820c8a4d4c1f50e91269e07789a7851a269e52f840c8a1b0ac4286c50d134f1f2c4d3c441134f087c18348219042269e40382dc934b23cc56f44018e3e100638a8aea829f053c20049a395a6268e3eb89a396ee1f6225ec057159510ae41e8796884f11bc213c427094d0bc625e82f188560bc241ac8350ecd268634489a1872621be493867486fb10cc2504369854221ba181ca5914f50086016802186fa0086689802180420c0e67d8303966233f2066c069019b0334181cc9706073254181c30306d1249e7488927924e3a4a4cfcee5133f267c4d0cadb13433b9c4d0c72b15bd267e772899f8c4a3b9a4cecf59133b0fec7ab402d805a249667289258d72339a034cbc900d301a4492cadb124b167c5e34069979201a64928069959601a60348bc6924b2f24492c59b178d0086686802086d31c6c1b4487390e624964928ada93370ee42914977935625de4518977878225da4ccc3b7133312e43a3403f81be00fe06d803f8eda00fe04d803e932f2d2427f498383f6260a076cc4701db03b4624414d86de263209fc14d027d26364c68adc85e738cc179c2f31c6926560c7844481932b74064c127019323fc064c70f01932b6c064c59b0193162c064c36f01932b24064c4a901930224064c2eb01930d5c064c0c9132b0c944cac14d132b061409f498f87ca263a4c9cadb1327166c4c9c58b132721944c9c2eb159126460448ac8931f233c191498d8112146a4c5c3b90fa9260e06b826091df2b94477c43511df25d4477c8ef0fa925f6285897d822225f6052897d80960a2a4bbc1b30e9505be0b78ae68e2f17cc1ac40c98b32032656d80c98b1603221b3c3670e2f00a438b40c99592032606489718b3625c62c58971959225ae175802e92d30c3438649678d1a2b7a47dc8fb12cf23cc4b3c7d512cf10c456d465198fa19463288c7a92cb1f5c4b2c1950f9d064e0c98965832e11024b1cad312c7102c3e744898912142a298c53112c72dfc20949619376258621789618d62228a46ecacb11bb1c3446ec70511bb0f9446ec05b11bb2374568495f86de257e56d895f91fe257e4ba83c0920726ec481c9ab1207257c4814935930e24d6477893492bf0ac44afc9ab0c1925761b7860a85630adc158431f84820c7a3bfc3e50eff1dfc3e443df85da2b6a1ecc3d907bf0f7c3b6495b89a20c8a4acc74312b32dd43a2495795be255e453895792361f12370c7350dc3102c370c71f0dc31c54370c70b0dc31b8457549558b6e2556361874091ff23fc386486395ce218e266886383f205ba085c3b102152186430886390c61c2a4a9c9bb12a726ac4a9c31712a7138c4a9c6d312a71b844514951875225462468522929f21442c4489982c22baa1f7cad107df0fbc44cc3eb113125363b783a0898710c4261494b9ec6252e4288f608dd73964375ce710dd73a24375c6950dd71a5c375cebf0dd71bac4a5c7fb12971a6c4a5ce3d12973c844a5c2d9129710644a5c66912973af44a5c62b12971a4c4a5cd9b12973a144a5cd85129739b44a5c5dd1297394c4a5cd351297391c4a5ce451297215c43340d5866a035648c80d581aa0a2a306c7590c1b0a9430649498d6624024a3c435128f262430749459d6e25161e78eb48eb72b6c3adc4310eb5214642882fa9287280448048918a1a22424a0ce4712832d14722493f9c6624fe17e8e34927b0c1c336493b86ca0dc249cc6ab0f6119364f9849e82671c6c099cc7d026731ec099c64d0265192e63e864b8c9631ea43cc66910f334d443cc8790c5524de6c28d9a90f321e46cd4935886a24d64c2860e925f1aec2b7478b9e0e1e2e784878b87de1e2e1f5828a8c1b18343c5c78b125f1404497c279052124ae623892b81ce3122494ca1f0fa504ce63181338e2604ce0998c46924f39ec493cb4b1cf104ce6318133959604ce38981338e3604ce624813398f604ce09982f4913b03bc48645bb95ba16ee2dd889c924b38cc492c8431c6921064bc884190821e5a490cadf124303bc490c5110f89246673d89199cf2246619d8919865e2ba2473cacb11cf0194473490d921a154a412c82515a5243612a840c9217134c130490992de24264bd8290920f33f4483c30d19f524161578ad092070f9456849018b6a24061f288ff96d61c3a47ec75914f923e63c582908c2b19a430acebd0c2b0b6430ac6930c2b38f430ace870c2b393c73442f58c2a0bd247ac8350f1123b64768aca91df0ee456d48ed8b2223b602d88ed95b6239e1dc850a91cb0f5c472c3dd0515224e52b8893949a224a306c78b0c19189e02d862780b2189e313870491bb1db408843399cf60ce619c8e7891b71db408648d98da62366370829091af311c46bc615189123563b68462919b366c46644d995a213663b684d984c2136626c828a8c8b193432248d38fe21d12468ca5114f9227656e889d91562272467c30d119f00240d648cd8c56233633482d891972b2c465c489119723ac465c10d11970a34465c0050ed923263618ac88c8b04c4322c645118f0b1c1464425937e10964e1842595ba10961ba842486f3001c1bc48c5942e14c221bc4370985230e41f8766810f020c043c08715d1230678388c192423c2245fc08b0e81) (ReplayFast.packedGroup 6 0xa4242cc47b104919e656f8679957619e6566867990a619e614f8679852619e653e8679937e19e656e867995be19e61b7867995b619e6478867986ea19e655d867982d219e63e2867994ea19e633c82dc90a71a1456f474f9af61d3e6be874f90b21d3e3bd8ad283b334b40eccd2b03b31c8c0ecc1d915a50f161e287258eee1eba33cc2b10cf32b4c33ccacd0cf32aec33cc7590cf30abc33cc8950cf32b9c33cc9f10cf3245433cc0ef0cf30c1c33cc9650cf3110433cc73b0cf305fc336437d83de0df22fcc30d04c915ae573856b855e1d521aac56d06ab0d542b5c35b0ad7022c2b5c56b0bf3210c564431795a60c5e3858317862e17e637085f98e9617e63ec85f982c217e646c8aea89a3108c268c4d109fd170645589c689670ac4259c75909670a94259c825096712cc569419f833e0a722d0c2af0af32ab4573445f8d66279a21cc4330fa9100e7b68403889e1b020e5ce470397214c722419f9596067e56f819f91e6067e0e5819f9156067e56e819f915e067e453819f9162067e1e7819f8b32067e0cf840383ea100e0f784038d66100e382840391fe100e1e58403824e100e4c0840392ea100e201843995a210e621c845f88be15e6451857993a615e64bb8579895215e60d98579836a15e636985798f5e15e63d88579940a15e6501857994d215e62f3857989fe15e61e68579899a15e6573857981de15e62bd85798cf215e63a7857982c215e614a87d888732b2c21cc59908731acc21cc1ef087307d421cc7050873260421cc9750873200c21ccad30529100e56584038da2100e1f284039146100e4d484038e4a100e33c843883972b940e5c989091d067e56f819f915e067e455819f95ba067e44c819f8d66067e22c819f87f6067e565819f91e6067e150819f93ca067e1e7819f8b32067e0cf81cb8866072e4fa81cb8946072e0e5840395a2100e2018579940215e6204857995a60a52201cacb08072b44201c5f908070ac4201c4030af31ea42bcca790af310242bcc8710af317ec2bcc8930af32b4c2bcc2910af30aa42bcc47b0af32b9c2bccaad0af303bc494440395a2100e5658403940a100e4f984039406100e27f8403879a100e29f84038b42100e57384038afa100e556840390a2100a0e5c9f503970ac40e5c9fd03970abc0e5ca7903972b9c0e5ca05039727cc0e5ca0103972ab40e5c8510b81067e56f819f915e067e455819f95ba067e44c819f8d66067e22c819f87f6067e150819f9596067e4f2819f879e067e2cc819f833e072e38481cb886a072e4c481cb9302072e25181cb839615e6568857993fa15e64fa857994f215e61588579855e15e6502857995ce15e627f8579955a253a0e5c85d039710d40e5c8af039722ac0e5cadd03971acc0e5c3fb03972b2c0e5c8f303970a840e5c3cf039717e40e5c1cb0af31e042bcc2c10af321c42bcc9250af30fdc2bcca030af32b9c2bccaad0af303bc2bcc5791267293c499c28d126715f4499ca210f45072e49981cb94f6072e52b89cc833f22640cfc6b3033f0fec0cfc1cb033d27f63ac89f493f71c144fdc74913f726044fdc97513f70a1430041cb8392072e0e5874893eb2ca416e419f95be067e44c819f87f6067e453819f9162067e150819f93ca067e56f819f852a067e594819f833e27d656889f585ba27d615789f595ce27d655689f691332b7c44cc8a7113322c444ccacb113323cc44cc2a11133279444cc5991133136c44cc4351133123c44cc43311330a5444ccb2911331acc44cc127113327d444cc1c91133067c44ccad111330b7444cc2af11332b9c44ccaad1133240c4fb419f8d66067e569819f8dba067e368819f8db6067e3b7819f8812067e451819f9402067e1f2819f8816067e52b819f92b2067e3ec819f8f9e067e0cf889893ef29ec4fbca7713ef224c4fbca0107c127d638789f58e1227d60fa89f5886a136a4f7c67f159527ae2048ad28b4316844f5c79b0b8d279e0fa89e783de1c124f2cacb13cb1a3456f49e381161d024f0c08913c317144eac9bf15b9274e53789d39146274e0da87ae93a3022c2e249cf87ca1c224e6c29515a527263c08710938f116c56e49c595a2271608c89c583f2271619189c5834e27160d08706938320044e0c80713832b444cfc4cd15cd267622c899d88521282492c4a3124b1284492c4590885053e1fd84a080db01b40a747fb95961fee02c85668e2722bc56f413394a21032034c06902651bae4ce86eb933e1fea352c99f0d4b26743754453933e114a1c7c99f071d175e4cf86a4826f249409bc069026d160e492858380d2175a1c0c069070324942c140f3924a03ce03483808043008407940c580d203122f2c0690e2511b6034846c88e301a4238413b80d204ea1b3c06906cd0e160348385924a1792168c92505a10a9e03482a6819b03341c2471b80d21c6a34cc99f0d31168e49285a380d2168a228c99f08a111a64ce846885ff249417f469b933a1a6a232c99d08c911564ce84548833267c20c46bf933e1afa2adc0690ab724942ad42cb80d20b2e49282ca86bb01a41aec92506b926e64928cee89772494678402d805a343a245c7af09171fac3a443e185620f861f283e18c1a2b421ddc76f09150d1e1dd87f6868727d41a1c4bb15c90ade15b834395ce0d0e4078343900e0d0e568834387c2)) (q (ReplayFast.packedGroup 6 0x3263c080c882d32b440b4cadd02d31a040b4c1ef02d31c0c0b4c4c302d32b7c0b4cadb02d32b0c0b4c97502d327d40b4c29302d32b340b4cad302d316dc21740fb938e03ee02580fb947603ee21a80fb936a03ee4df80fb935603ee4dd80fb938603ee56e80fb81f605a61f2816992be05a65038169888605a625b816989fe05a629f81698d7205a64ca8169959205a6340816983de05a656f8169958605a60b482dc8d031a04504c31514132b0c56f4681886a1a0651d86818faa1a061f28681959a1a063408a098772282656d8a0995be282647f8a09958628260fa8a0982da0b72340cacb0d03162c340c8310d031a04504c70f141307d416e499585f2265235cc6b914131ad4504c44514130be45644a07936a281e4d58a079386281e4df8a0795ba281e4e38a078096281e4dd8a0781f6281e1f28a078582281e3c08a0793d6281e35a8a079592281e3ad8a079596281e56f8a07853a10b24f5ca3b13d710d4064411781660d5a064cadd01932b6c064c4c3019307d4064c36f01930df4064c70f0193032408bc7d5022f264c08bcacb022f1d6c08bcac9022f089408bc2d511d9032656e80c9898603260fa80c986de03261be80c9822e03261dc80c995be032656580c9819227ae33f8acc92bf10d44afc4a712bf12a44afc1f512bf07bc4af40fb947603ee21a80fb95a203ee22580fb899a03ee15780fb8a4603ee27f80fb864603ee04b80fb814a03ee25b80fb83f603ee14580fb8dde03ee5568ade809726ac025c9bb009729bc025c9c70097012c07dcacb01f72b7c07dcabb01f72ab407dcae701f703ec4f5c3e513d70c344f5cad113d7112c4f5c4cd13d70abc4f5c32313d7109c4f5c99913d71db44f5c6ef13cb10a44f2c4b709fd1bbe0fc86ef95ce1bbe26686ef90c61bbe0678148884f1acc213c5430f5d03ee56f80fb936a03ee55680fb95ce03ee4e380fb957603ee56180fb938603ee53780fb81f6109e49e842783de109e2198427894e109e21386ef82d21bbe16e86ef8a7e1bbe27f822889330bf4564442782d2279207dcadf01f72ab407dcae701f72b0c07dc04b01f72b2c07dc9b501f726fc07dc9c301f729bc07dc9c701f72b7407dc05b01f727ac07dc1ef01f710cc07dc37d01f7109c07dc4c301f7129c07dc36b01f70dcc07dcadb01f7119c07dc47901f7164407dcac901f703ec24cc4990ddf1204377c1d10ddf01c4377c00f0ddf0a3c377c2f90ddf00bc377c6ef140f0204503c9e5140f057c57449eb95be27ae0b489ea93e3213c3d1487b95b621ee3ad887b898621ee564887b83ea21ea4cdc43113351c8e69687238e4634aa4f5cadf13d72ab44f5cae713d72b0c4f5ca6713d727ac1f649659d7e259622889658832259242bc8571c8d27ae16e89eb856227ae15789eb855227ae56889eb8d6627ae56989eb8e1a27ae39a89eb8f9e1dba4f2c6b313cb0fb44f2c2dd13cb0abc4f2c2a913cb27ac56840fb817e03ee0608320809726fc025c9c700972b74025c04b01f7279407dc0fb15bd27962c589e58b3220be3ad8ac881f72ab407dcae701f72b0c07dc04b01f726d407dc9bf01f726ac07dc9bb01f7270c07dca6f01f7271c07dcadd01f703ec417c39f105f0a7437bc67f159903ee35980fb93ce03ee37b80fb8e1203ee1f280fb861a03ee56880fb889603ee15780fb81f60b7237bc4c30def2b2437bc75b0def23cc37bc4330def015c37bc4db0def129c37bc78d0def126437bc2fd0def074437bc6ef0def0c8437bc7370def02fc37bcacd0def022401746ef95921bbe24c86ef80ae1bbe06086ef89021bbe03886ef88861bbe25b81b880971acc025ca0700972794025c9bf009726ac025c9bb0097270c025c9c700972b74025c9f100970c34025c6f700971bbc025c58b00971664025c12700972b24025cadb0097264c025c36f00970ecc025c3ab00972b7c025caad00972b9c025c4cd00970abc025c44b00970c8c025c04b105f0a2c417c757105f1464417c105105f02d42b646f78dee20be4f2882f93ce20be382882f905e282656f8a09955a28265738a09855e28261fc82dc8def26ec37bc9ab0def27c437bc30d0def281c37bc9e50def26d437bc9bf0def270c37bc9c70def2b7437bc1ef0def10cc37bc37d0def1bdc504c4c314132b7c504c37514132b6c504cabb14132ab4504c8f314132b9c504c78f14131334504c2af141309ec504c4ff14130c8c504c21113a527c64f289f1936a27c64df89f1938627c64e389f195ba27c64f88a0983de282656f8a09958628265568a0995ce28261578a0987f20b724f8c70d13e31c244f8c1f513e316644f8c4c315b5279653789e595a227964f289f0940f29bc503c9e5140f2b7c503c42d053927c656f89f193de27c6566829c93cb1cdc4f2c6b313cb2b344f2c40913cb2b4c14a49c795ca271e55d8ade927b1c1c49ecb750e11215e42b8e4491d72384475c8eb0519154e568855388ce154e22185538342154e0fc83228a9315242a945e9959a17a62f4893c927f1b0c49fc5fd0f5121ce49f887390e62b2205bc0b705152596790869a9133226456f494f8d0a0b72373ccfd0dcf1b9c67d493395ce24ce52888a48c2f015c30b49298d8624a62fe87aa91b3149c46cca0514f922c656f88b1855e2266429889982d20b7242ec62510bb23c429143c5878a) (q (ReplayFast.packedGroup 6 0x3fe56880ff95ce03fe26680ff855e03fe07f83cb8dde0f2e21483cb896e0f2e4f283cb8a060f2e1a383cb87720f2e3e283cb95b60f2e26d83cb8b2210b207fcadf01ff2b4407fc4cd01ff0abc07fc32301ff098407fc30d01ff0f2c07fc42901ff12dc07fc9e501ff140c07fc34701ff0ee407fc0f901ff03d407fc0ff0a3f1f1428fcadb0a3f23b428fc4db085b26244f343cb95a20f2e26683cb855e0f2e2a983cb88860f2e16083cb879610b656d842d90f610b61f1899a8797164428f41698d6a05a6568816995ce05a62668169855e05a628c81698a2e05a61e581698a0e05a60b4842d94fa10b62ba842d885a151e2a985478292151e3778547931e151e160854784c2151e2a3859389fa164e51b8593927a164e2c8887a8a8f0ee42a3c0f90a8f03d42a3c0ff0a8f2b6c2a3c8ed0a3f1e04384442d899a10b6214842d93ca10b6281842d946e10b61dc842d95b610b62c8842d93ce22c21e5cad107972b9c1e5c4cd07971db41e5c261079707ec1e5c1f907970a2c1e5c14907970ec41bac42906eb12dc2814169959a0a72085c9ab021726ec085cad102172b9c085c2af02171334085c9b50217270c085c9bf02172b74085cac90217012c085c553021705a4085cacb02171d6c085c0c102170dd4085c149021705bc085c0cf02170054085c51702170f2c085c10b085b0edc216c2f7085b12e4216c593085b2664216c51f085b29f44f9410b9596042e568810b8eda042e12e810b84c2042e186810b83f6042e49e810b8516042e2cf810a87971d6c1e5cad1079713341e5c435079726241e5c57509fd0dd6564837595a20dd6160837583f20dd60c283758f020dd64c7837586460dd649e837580e20dd62cf848082d326d40b4c9c302d32b440b4cae702d30abc0b4c9bf02d32b740b4cac902d3012c0b4c4cd02d300540b4c9bb02d326ac0b4c42d02d30dd40b4c4a902d312840b4c44302d307d40b4c3cb02d31d6c0b4cadf02d30a740b443cb85820f2e2cc83cb8f0227121bacad106eb2b9c1bac2af06eb012c1bac55306eb13341bac36f06eb2b6c1bac59906eb0dd41e5c2c1079707e41e5c7810797263c49e437595a20dd65738375899a0dd61b7837595b60dd62a3837586ea0f2e15783cb80960f2e2a983cb82de0f2e22183cb8a2e0f2e25383cb83ea0f2e1e586138aea13fa1e5cadb079716641e5c98907970f2c309c93d0c271e3c309c27b078110b64da842d938610b6568842d95ce10b6157842d937e10b656e842d809610b62a9842d899a10b64dd842d935610b621a842d886210b6211842d95b610b62cc842d927a10b6186842d931e10b6231842d83f610b60fc842d90c610b60a4842d851e10b60a8842d95be10b6479842d885a184e1ba86138936184e3c786139132184e13d8613959a184e148861393ea184e3b08612885b029c216c9bf085b2b74216c9c3085b15b4216c8e5085911a61b78469886212a2228c6d908a33a24228c69508a33afc228ce8508a31a4c228cebd08a31144234ce8108d31a24234cebb08d3114c234c4690e2f3c64790455395a2154e266855383de154e21985538aa6129a381c56d0e0712441d440cb81961c0e08285188d7331f435ccc7b0d73192c35cc13115a50e9e43383a783b20e9a29ec6690a7b0e1c29ecdd50a7b0d9429ec7230e2d0eae0f482c8860b1a7415acf1f02bb11947b34159959205661a68159803611aa064cc4701930364624404f870626e2025c429009712dc4ca4019816a00660588518802b26d400ac9bf002b26ac00ac9c3002b29bc00ac9c7002b2b7400ac04b002b10d400aca3b002b032400ac321002b1acc00ac0bf002b1ebc00ac305002b2b7c00acac3002b2ab400acae7002b006400ac013002b07bc00a4019886a00660fa80158986005656d80158f020056438801595a200562668015855e005629180158a5e00564fa801585ba0056566801581f227ba009cadd0027257c009c479002711dc009c6b300271ebc009c43500270bb4009c70f00272b6c009c36f0027130c009c1f300271ae4009c3b900270eac009cacb00271cdc009c39f0027166c009cacd00272b24009c98d00270bac009c08900272394009c325002700d4009c97100270064009c04900270054009c013009f013c0acc44302b32ba40acc13902b305740acc2b502b3056429ec53d09fd1ae64c986b995961ae63ad86b980b61ae656486b98a161ae649f86b982c62b32340c05b0a150c1612689d285db1e04176c1b511fd032606482ed95ce0bb65568ade81f70bac07dc2ed01f72b2407dcb65060903264e380c9809603264da80c9937e03264d580c9937603264e180c995ba032607d80c9861a03264af80c981921a0625b868188861a0616086818f021a064f58681936a1a064e18681937e1a0656e8681938e1a064d5868180961a064dd868181f61a06186868192be1a060648681896e1a06221868185821a063c086818d6a1a0656486818eb61a0656f8681853a05a62168aca819326ac064c9c70193012c064ca3b019303240b4c3c102d323bc0b4cacb02d32b7c0b4c29d02d319fc56640c9938e032602580c9886a03264da80c9937e03264d580c9937603264e180c99476032627f80c9899a032656e80c981f6032618680c992be032629f80c982d2032656480c9932a032622180c98582) (ReplayFast.packedGroup 6 0x50e31f8143818a050e33781438566050e16d814385a2050e0a185d19c7e174669a85d19ca617462ee85d19cda17466c285d19d1617466cd85d18d2a174631585d18c2a25922cfc94d15a1166e4f9859b940a13f2216c2bd085915562a78555967615522c9c4cd0a7115d672985759c9e15d673685759cd215d674583a6881f2444207456390e6158e2e88adc899f0a6456641f5894207d626781f48aa71dac0fac1f515a91536572854d931214b22a3c6a91145147e4d583c489af0a4c26bc89715a512162088adc88c72b3414c40a58a160296052811087e305041f8c3f10f9510e605f8439817210e646487a8885b13341d444278d1a2b7a1a3c3471599108e1e6842389da104a1ffce5f07ff250431a43a79d0e0e9e1cc83a786aa0e9a1f7c2b907df2df43c743cb85320f2e56983af8fce1d221d3c403074f25141d3cebd12c906464df8a7a825705ec0c8411f823e04aa1cfca8708250dd61cc837592ca0dd675e83558d260d561ca8355924e3a021a8c973078106960d2835183661d221a3c14b16490c4652b83c485d307541d34277836a0a4210fcad3043f29443e741fb95ca07ee1a387d483f32b740fcc83907fd06fe21c8ae4808f011c145416993362b920abc25902af09dc2c0415195ca05461dc89b68287346c0a1cd1d0287344c0a1c1a305fd05063e48141843e1f2a091c78d0247055c3ce410b8286042e0a083a882130ebc084c8f71595028e04580a38112028e3a080a38d922b2204fcacb013f016c08440958faa025605184fe80fb27ec47f40738d0a2b7a009cad100272b9c009c2af0027027c009cacb0027004c039c1f500e71d84039c16d05b9004e04f8013812a004e4da8013937e004e4e180139376004e4d5801280d701f42e640139596004e359801395a2004e5738013899a004e157801395ba004e009806b886a01ae219806b886201ae214806b8e0a01ae386806b95b601ae2cf806b8b2201ae186806b931e01ae564806b884e01ae231806b8a8601ae26b806b940a01ae4f9806b89fa01ae1db806b8eda01ae0a4806b80e601ae035848080272b2c009c6b300272b44009c4cd00270abc009cadd002703fc009c42700271ebc009c32100270c34009c52f002702fc009c10b002707bc009c3ed00271c3c009c2ed0027004c091c75b02470f8c091cac9024706ec091c5630e95042e565810b81ca042e06b810b81b6042e00f810b8986042e253810b8942042e56d810b88f2042e23b810b86e6042e47f810b8b9a042e458810b837e042e566810b82c6042e472810b810e042e285810b8296042e1db8122813f025404fc6b3013f2b4404fcae7013f133404fc2af013f26d404fc9bf013f2b7404fc9c3013f26ec04fc9ab013f027c085c127021703fc085c42702171ebc085c73702170e7c085c32102170c34085c52f02172b34085c0bf0217042c0a8c15102d3130c0b4cadb02d316640b4c9890e21054656e81519592054604481518d6605460f7815187da0546387815185da05464af8151932605462cd815195b605462488151814a05464c6815185d605464728151809200d2085c73702172b34085c2af0217042c0a8c1ef02a3004c1f6410b93ea042e3468ade81ff281407fc9f309fd027e0fa809f8ec2027e1fc82dc812b025404fcacd0539025604a809f95a2027e573809f855e226204ac9b5012b270c04acad1012b2b9c04ac2af012b133404ac9ab012b26ec04ac9bf012b2b7404ac10b012b03fc04ac169012b279404ac553012b2b2c04ac58b012b1ad404ac1f5012b0a7404acacd012b17bc04ac09f012b10c404ac423012b123404ac49b012b0c4404acadb012b153404ac3a9012b0c8c04ac463012b029c04ac0cf012b07ec04ac1f9012b0a2c04ac28f012b12e404ac151012b13f404ac09506a9027e568809f95ce027e157809f899a027e4f2809f8aa6027e291809f89fe027e25c809f813e0ba64c7870e82930524174c0cf02dd027e573809f899a027e0fd809f83f2027e377809f8516027e04f814882d32b2c0b4c58b02d31ad40b4cad102d313340b4c2af02d305a4174c1f505d307bc174c9e705d3049c174c60705d31c3c174c5d505d30f8c174c74b05d30c34174cadb05d30b04174c5b705d30c8c174c46305d30dbc174c46905d32b34174c1fb05d3110c174c4b705d30ba41a8c50306a30d441bac0a511c905a60b48375959a0a720b4cacb02d30fe40b4c67d05b903fe08580ff8d6a03fe56880ff95ce03fe26680ff855e03fe4dd80ff935603fe07f8169897205a64cc8169876e05a62818169886a05a62198169886205a6214816995b605a62c88169853a05a60b48375931e1c220b4c6b502d32b9c0b4c2af02d326d40b4c9c302d307e40b4c86302d3110c0b4c51702d312140b4c9e70cf103fe08580ff95a203fe57380ff899a03fe15780ff936a03fe4df80ff95ba03fe4e180ff937603fe4d580ff81fe05a63b6816984ba05a61308169861a05a60fd816983f205a61458169876205a61ba816995a205a62668169855e05a62a98169888605a6234816995b605a62c8816982d20f2e21a83cb9312148a0b4c6b50e1103fe56880ff95ce03fe26680ff855e03fe4da80ff935603fe4dd80ff938603fe4df80ff95ba03fe00a80ff821603fe0b480ff87de03fe35a80ff819e03fe1d480ff95be))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc296448982ca122631b84899596122602d8488898f016c263c057098f12f4263cac9098f1b0c263411995ce046608c85058a0a05ba343c2850fb518664de88448a632b44298c3230a630684298c1ad0e190a063a0828185021d2a070c53115c9029e57280a792e62312023c0e1008f029c02345a58b82136a2c2c6b30dd10cf602b850a81470224051cac90147022c051c9610147028c19ec40b0e890b4e0b1833c856f0b4c15bc553056f0adc19b44bd8bfa12f62f884bd897a2b22277cac314f50fbe1f78ada88af115c277c3fb09df13bc2c2c12314ed13be5618ade89cb1fc44ac43cf8d6a13721bbc3cf06ed11264da8a7e86e724941b9c44306e72d342534343940a1ea218bc1e315d50bf673082fd9282397a068c0d115a5086e5278a7a8247048c10dcacd04370a7410dcad504371d8410d421d95a6087611d821d94ae258a10dc12304372b3410dca0104370a7410dcad50437087410dc165043727cc10dc7a504370d0c10dc7490437169410dc2fd04372b2c10dcadf04372dcc10dc33704370adc10d42fd95aa0bf63468ade843b091410ec123043b2b3410ec9f3043b1e9410ec343043b29bc10ec29d043b2b5410ec9ab043b1d8410ec337043b0adc10ec165043b086c10ecacb043b1a3456f421b959a086e572821b8436087621a821d88660876214821d88620876386821d8e0a08762da821d95b60876186821d8c460876568821d89d608763fa821d931e087638b86ee84372b9410dc4ff0437270410dc46315a5085e1dc821795be085e3468aca8247048c10bcadf042f1a1410bcad5052505de49a85b482470dcc091cadd024727cc091c7a702471e94091c79f02470d0c091c2230247089c091c1770247085c091c29d02472804091c44902472b7c091c67f02472b2c091c62702472b7c091c67f02472b2c091c683024719dc091ca0102471124091c23b0247280c091cad302470594091cae502471394091c15102472b6c091c1230437005410dca690437086c10ec21d05fb1c5417ec71f05fb1cec17ec66d05fb0c1c17ec8df05fb213c17ec7c505fb1e3c17ec5870d0d087610e874a84370fec10dcad304370f3c10dc8a704370df410dc31704371c3410dc5870437254c10dc4010e95048e56d81239596048e4aa81238e92048e3a081239592048e38a81238116048e35281238a16048e01781238c4a048e17e81238246086e453821b89c6086e42a821b8b0e0ae2091cadb0247048c10dc21b0f39139656584e5936a139655f84e592aa13963a084e59592139604584e58d4a139628584e5805e13961dc84e585fa139656d84e5915e13963c284e58c4a139612c879c88932b4c224c803089310bc224c40b089329a410ec65d0fb1086e4258400842f2b5410bc68515bd05de501817782ee085e56a82178d0a2b7a0bbc177042f154c10bc165042f1e7c10bc29f042f20b410bc2dd042f0abc10bc759042f0ac410bcae7042f1f3c10bc735042f1d4c10bcaad15bd072627781c98b0a07262c381c98eb62b2a0bbc8c902ef2b540bbc29f02ef23240bbcad502ef154c0bbc16502ef0b740bbc2b102ef0a740bbcad102ef05dc0e4c22703932b4c0e4c9f303931e9c0e4c79f03930d0c0e4ca01039314240e4cadf039319fc0e4cacb039305440e4cadb0393171c0e4c449039305040e4c217039318740e4c21d0393086c0e4c61903930724272c11109cb016c272c73309cb13943e5c8a70f971e3c3e5c7c50f9709343e5ca6512c51cce3ed87338e6619b2224cad308930c1c224c4490f971ccc3ed45c79402171e15885c78b8e1f2e3e588cb84f2232e4b188cb94d2232e53289f68a132b4c284ca590a110f2e1e584c091931a1456f437382ca0dce3d383738f4a0dce3cf837386e6232656a88c9853e232614e88c98526232656688c995a6232650188c99402232626f88c9937e23262df88c98aa623263a188c9892e232633688c98fe2232616e88c995be232656988c98602232657388c9855e232656888c987ca14321b9c37315bd0f2e52b83cb94a20f2e4cf83a086e71e941b9c68506e72dcc1b9cacd06e70a741b9c2a306e726fc1b9ca7b06e71d841b9c3cb066d034652880d1900e110205bc0d1016d05960b2837386e62b2a45fc4cb09f902a605488bf876213f2458cad1116318742e340c7876a031e06388b187b60b9a44ccad31133102c44cc30711331f6c44ccb7b0fb1225e205874290f725c456d473982221ce605280468dd30164374c6e90d491b86057841c8d4b015c352c05b0e09115622a8f648d3f158c35244658e721b82170c46505c11a3e232869e805b00b469244bb805a348a066c0cd09750bd662382f598920bd649582f585ea2b42343c9130d0f245c57543f984160fe60fb87aa82cb05941fccacd07f31a1c1fcc16d15a90dce347837387f22b52006c373001921b647088ca90c7269c573460d8562183226bc29f09ad20e64fe8ad48ed723dc47d4717901e21b2216c42d15cd10e605d84388cfb2794572467985262b52313c97311dd0bc622b82f08c2b01943134425936a1092309c58b11d90afe3dd82be8097116402545ef93ea2b522eac553117d04be097828a8ba32b542e8c8fd05b90ffe73483ff9cd60ffe1ff8e60870713342cd41438e36050e23981438706050e4dc814395a2050e6d681439256) (ReplayFast.packedGroup 6 0x100c373c6e7107315ac41c46e795be1b9e2fd86e78bce1b9e56986e7937e1b9e18186e7851a1b9e47186e788221b9e50086e78f361b9e3d086e792261b9e70686e795aa1b9e2f886e7992e1b9e56886e78b3a1b9e37388878afa221e318888798c2221e2f2888788e6221e02788879a0a221e443888f8b8e223e0f782dc910f374c443c021110f350c443cad3110f1c8c443c02d110f1784443c9eb110f368c443c673110f002c443cdab110f196c443c671110f0b7c443c9d3110f2b7c443c913110f2b44443c6e7110f2714443cd21110f34e4443c5df110f27d4443cd9f110f18fc443c66f110f0b6c443c9e5110f3964443c667110f26fc443ca7b110f23cc443cf19110f344c443c8ad110f2444443cd1b110f1f9c443c7c5110f1b1c443c743110f0b64443c88f110f221c464ca0711933a44464ce7b0dd522b656888ad922622b6181879f87ca0fc23a7c68d15bd1bbe26680fe8d931d24364c7e10f5d18be2e5862f8d6618be4bd862f92de200a2bfc3e50e21086656f8219843215fe1b4857f8d1a2b5210ccadf043322b410cc5fb0433179c10cc9b304332afc10cc99704331e7c10cc6c9043329dc10cc78304332b5410cc79b0433280410ccae504330a5410cc62f0433187c10ccad304331f1410cc40f0433146410c42f385e615fa363c74f0ddd0ffe17983fe809f250402741438e9e050e4a0814385e6050e464814288a32324228453d8e9e14f234fc74f0d3f232434f41378e9e04de4a0813785e604da2c1c74f0b0725042c1438192820e02079c94101e50e164a08384872323241c842a792820a9a159c941056518d617986348d33232434c437f85e60dfa2d1c74f0b4725042d1455b9282156a165c74f05972504165400b85e6002a1aec94106bb1d3c1ae43598e9e0d62010c0210d8f1d3c36344758e9e11d6010847494131d3c6c24a0785e638f24fec8c91d7500b60168d3c819b033468549fb805a34fa4fac74f1b0d27ae3a78d8893cb0bcc71f49d385e639024e7c8c91d79271e4648ebe938b0334684485b940a216e25887ae831b391c0c6c85b1c89060e0c1818d831a0a3a4e1ca05138712c449b49b9886a13fa4cbc517132f26cc53d4965932e13f232acc7d0cab04a432a479f8d1a2b7a364c0ef0d9318bc3e246b18d921ac635882908dd72324375ce590dd73954375ce730dd73a24375c6950dd70aec375c9650dd71bac3cfcebd0f3f0bf43cf49b7886626de0f784a6934f1334191435b86b6269e1a989a186d6021a033c067051d15362a689a191e22b924cdc92b1595143e478850e93272b7c4c9cf19132723041ba498f988e263e5908c48931b393c4c6ce6906eb23241ba48f984f623e24b8c7291341257e066895f9282257e3a7895f85e6257e464895f9a12257e68f895f9a72257e2ef895f9b0e257e6cf895f8c7e257e2f2895f88e6257e027895f9a0a257e68d895f9a6a257e2ee895f9b0a257e6cd895f8c56257e1c4895f85b6257e71f895f95a6257e6ea895f8252257e334895f818a257e16c895f8566257e71e895f85fe257e72a895f8be6257e736895f86b2257e745895f86ca257e15d895f86e2257e1bf895f9cd20dd67438374929b200c4a6ca570781226e566889b8b7e19b242ac9b510ab2afc53d482b885e20ae5b6874881ef03dc56845638816158e42a8400897720ac44d4021805a00866a18020805b0334016c02d0977342425dc56309772b4425dc4bb10e7068c6894563819a158e01685638b1e3422179c56305e72b6c179c87305e70bcc56e49458d8a25164fc87a8819b03344a0c165197d24de35984048aff23242bfc74f0aff36442bfcd350aff0d842bfcd870aff367c2bfc63f0aff19bc2bfc2db0aff38fc2bfc6eb0aff38f42bfc2d90aff19a42bfc5f30aff18ac2bfc35f126d0bce2bf82f385e62b2249acfad126b230449ac6a1126b1afc18243a79cda0e9e72783a79d160e9e73483a785760e9a48bc4030dfd244e4d588fc84332b4410cca7b043323f410cca59043124465688911937e2446181891191fa0866146821987ca086610c87c691fb295c53d436d8d560db247dcad311f71dbc47dc3070881210e42187ec803b0d3400ec01d08d523ce78388f3881e3c2232ac65515a523be2d488ef8e3223ba260cad109832b4c260c76f09831f3c260c7210983102c260c4c111e70f94479c24b0e1123be3c089ce91db3964476ce7111db39cc476ce5f11db250472942b588320ad635f82b59e420ad2421c6a11f5921064c388418eca210635983c88d9b2804366c6cd10811266421849891bf16dc46fc6c90e81232e3a088cb83521d12464ceb711930ddc75a48c5937616d2450c6b311430a042da440d856210363ac840c91370ac416e489193f21e5a43cc7650e8121164558ada86a326ac1a8c9bb06a30f941a8c93d06a30d44387437d86ee0df2416c6590f291fd656987f5921a1fd644d88a082672b9c099c81902651f2e12587cb84f21c2a3d2c3cd0f4b10d43d2ca3109fd0b9e1da82e787ba0b9a25fca77097f09fc53e40c7897e031a3cfce4f0f3f1a4c3cfce6f1d091cce21a8733946e1f52312cacd05410ef631283bc8e2f0abc4484701958629da30bc61715951bbe56986ef9ba61bbe39188788c6f1de4146433d867a2b2a28dc36f0a35120e24186378e0218de0dd874a8a0b)) (q (ReplayFast.packedGroup 6 0x2b4c0d8c93703632b440d8cadf03632aec0d8ca4103632344009411f9472047e150811f8766047e359811f823e06c60d883dd94720f7656f83dd87ba13062a984c1852a130614e84c18c5a130656984c18e0a130638784c19226130649b84c184860f921eec68d0bdd0ece51c83b383de0ece4b385ee823f047c1d9cabf15bd047e08f83b3955a2b7a08fc165023f2b9c08fcf97023f3eac08fc39b023f16c408fc6ff023f100c08fc0bf023f17d408fc5e7023f17ec08fc5f1023f086408fcadd023f28e408fc1b1023f18c408fc6b3023f005408fcac9023f022408fcc97023f2b7c08fc8f3023f2b0c08fca43023f383408fcf19023f0f7408fc347023f2b4c08fc29d023f167408fc937023f047c1d9ca05076728041d9ca6507670bdc1d9c4c107670ecc56d43dd9c1a0f7664b83dd87ba1a2e08f859d9a2616762c7859d938a167668f859d93f6167638d859d88e61676027859d9a0a167668d859d9a7616761b1859d93d6167623a859d9b561676359859d802a16762ce868b852a1a2e14e868b95a61a2e6e9868b9b221a2e49b868b9a861a2e391868b8cc61a2e6d1868b8d8e1a2e500868b94ca1a2e2ef868b80161a2e32d868b85b21a2e260868b93ea1a2e338868b940e1a2e730868b8eb61a2e6cf868b85be1a2e630868b8c7e1a2e4e9868b818a1a2e337868b8d9e1a2e159868b85b61a2e17f868b93ca1a2e2f9868b9cb21a2e72a868b86b21a2e738868b9276288a318c1ef0c6320c42f743b387660e5a0d8cadf036328e40d8cad1036306c4318c9b50c632afc5204249949e29f20d8cadf036328e40d8ca470363004c0d8c9bb03632b440d8ca4303631acc0d8ca49036317bc0d8c29503632b4c0d8ca510363154c0d8c1270363179c0d8cadf036317ec0d8c0ef036308640d8c8d1036323640d8c6ef036303fc0d8c76b03630f340d8c7c5036315ec0d8c631036318b40d8c68b03630ddc0d8c19f0363079c0d8c9e7036322dc0d8c249036322e40d8c1b10fbd29263468ade948f28e4523cad1148f2b7c523ca431483291c520cae71481291e3598a478d1a291e2f78a47862a291e2a98a47852a291e0938a4795a6291e3778a45891629fa521c6b314870054521cac314872ab4521c5ef14872b9c521c55314871334521c127148703fc521c5ef1487154c521c31514870a54521c8ad15a529061848a4195a60a5251fc4ff147f025c291414d829a2b7251ec63f132d28ee1c4897a94732b5451cc68d15bd28d60108a358e3628d62398a35809e28d60668a359a3e28d64fd8a358bc228d64f58a359b4628d63398a35801628d672c8a358cce28d60628a35856628d61688a359a3628d617f8a358bb628d62ee8a35941228d66cd8a358c5628d63348a3585b228d65038a359caa28d63758a359ce628d673d8a359cf228d65118a35865e28d61b88a35802228d61b28a3587020d62517c125005d20ae205882a9457082413248cd919a281a514c2090515264e4f2899385b2264e7298993940e264e73689939c9e264e74589929437154c50dca1b1351284e5738a13955a24ca4c9ce691325086610c8a1394260a82513c2d9144f281c513ce551445289650d87488c33282430ccd430bb9005e362861880232b24008c46b00230d34008c011002f005c5744a2386fe288e7378a2387fe231e74588c6803b007456448c785760dd208fcc7b023f047c463c655118d0c16790830494372db43a54a198caa0a32509cad514271a3456f48ef8d1227f2260cad109830a54260cad309831664260c8ef09831304509c9a90975282e5698a0b9402282e0f78a0b81fe282e2f78a0b879a282e1588a0b843a167a0c8ca4f032126ce7b689b38c5626ce33489b385b226ce50389b39c9e26ce73489b39d0e26ce1aa89b386ea26ce1cc89b3939e26ce36089b3938e26ce20c89b39ec626ce7b089b39e4226ce23d89b38d1e26ce43389b39e3e26ce2f989b38d7e26ce1ac89b393fa26ce1b289b392e226ce1b88634922f245c2d849978cde265e4bd869e931b19bc4bdc2db13c9244656d89119cbe24462e7891092df27cc4b7cae512df133407f43a795b60e9e72f83a783960e9a4a0c1ef0bdd047e63e811f823e31ea488ce6d1319238e2138ad483af34b40ebcd2b03a7075c0e948c98bba2822443c66f110f19a4443c2db110f0b64443c9e5110d223e06282b28e4b1aac39242e99a5a0ba61748d2a8c23311c308c61118911b9e26685228c430b6450341d383a62ba22e4c7610b91086656f82198432188655d862195861886556862195ca188656a862195ce18863738621852a188614e862195a6188644786218bde18862a986218d6618860f78621935218862d48621915a18865008621900618860938621940218863cd86218dde188607f862195a218861e686218dba18862b786218c421f1a456c48b14f1223e569888f95be223e556888f95ce223e561888f95aa223e157888f95a2223e3b7888f911e22b630f85c6911f24dc5684887940e1baa255c75909570aa425548398caa31ea3a7c5f306b11b9e56f86e795861b9e00a8ad484330864373c39b0dcf2b7c373cfab0dcf1d3c373cad50dcf0a54373cb290dcf0a74373cad30dcf3644373c9bf0dcf1044373ca7b0dcf1e0c373c3090dcf2814373c5170dcf3e5c373cae70dcf16c4373c6ff0dcf) (q (ReplayFast.packedGroup 6 0x1434569435b86b62b72436c8f710d9236e5c088da89071bec241492392462b5226bc94115a91036157840c846f2ab426b421d846e08724adc99915c91b364d786cc8e67259457245558aaa2b9a173ca050e6502f605e82e685e3063c178492390020cda34acd9b0d2b346c4c146939ce21a4e4768e6086bf0d7c50443059d0a0c163498305939e0c1674483058d2a0c164e38305889e0c167b68304923f293c53d48b3941a22ca48ec695138d0b7e16f89d2918f39a4463491b86721baa328c67f15bd068656881a1834219464ad828e86ab0c2457342b586aa0ad64b882b48c233c1c308cf090c23248c308c91d15d5182600381a08b57311c2d5cc490b5718442d5c6090519077e48f81df9236077e57581df839e077a238cc7b08e3194450c446d859e17ca014c46d005300a423843d387a616ae2d58742926724cc4e9490b81ca242a493c3350ed9230e35987a88d2f23a446142bb8d2e0aee15d8927924e3a22201cadd08073a4c20149a191ae2686146861d988e187630e8c488f7f229c3df499382b61c424c1cd3511911a261bf868987fe1a2673786899d0e1a26740868986aa1a2634482b5939e0ad64fe82b48c3f350c30fc5db0c3d25ae569829a92cf1d244b3c7eb0f5524ee4f987a88ca7194c56d49338ce20b7a471ca4d14f5223e565888f810a223a422cad5108b1d8419b464f8e0a193e387864f849a25da2eec9890bbb23c4525447395be11ce1de8473877211ce42287c485b30acc16cc2d908e70bfc239ca0708e717cc239ce550c9d0bce73d82f285b700b416dc5e105b727ac16dc9c505b71c6c16dc47305b7013c16dcd0505b7348416dcd3905b7177c16dc9f505b7369416dcc6305b711b416dc2b305b70bfc16dcd1d05b734d416dc5dd05b7282416dcda105b7197c16dc67105b70b7c16dc9d305b72b2c16dc5f305b70d6416dcd9d05b7191c16dc66f05b70b6c471c9e511c71bac471ca0711c70b64471c66911c718ac471c5a311c724ac6d5417982f2238e0bf87c68d5716442bf44178d56105e3d784178a16105e0da841691b723ac46dca5914f90ab615688db82260e8a45cc05912d522de4c18ad0911f0ec40d8483194a22a0a3efcadd0fbf3a4c3efc9190dd51e764b687848d1711cc0274653915e194e3c2865384b211463ce845196c61e3a201c3350dd50c1622883059d020c1620183058d120c1637f830593fa0c163f683058b620c1622983059f5a0c1646083048b772b742ddc9bf0b75193e3458a228beb2b6c2facdd30beb27142facd1f0beb27ec2facad30beb1c8c2facd390beb0d8c2fac9eb0beb368c2fac65b0beb19c42fac2df0beb274c2fac5e50beb11cc2fac04f0beb34142facd1b0beb34d42fac3610beb27d42facd9f0beb18fc2fac66f0beb0b6c2fac9e50beb23b42fac0210beb198c2fac00b0beb397c2fac6cf0beb1b1c2fac2d90beb281c2face550beb288c2face6d0beb0dc42face8b0beb0d942fac2bb0beb0d642fac5f30beb0bfc2fac2b30beb03142facc7d0beb31ec2fac6530beb193c48840d195a6034657380d18bea0342182c6bf060b0c14350476b911e0bfa373c6690dcf346c373c62b0dcf34d4373c8c91b351a2e25983708b3b0cd44cb40e9988e03a662480e981d2167232aca0f0fa1143e2878ae48c63176c318c5dd0c632824318cd9b0c6318ac318c3890c6314f4318c2db132513ee0ea828e89a7134c27d462d8bda2b2230fc5dd0c3f282430fcd9b136513be4df84ee8ad31c9c695447f95ce11fe28a842c80a32b2c028c05108ff037c088447d8ad211f62de87ae810f11f4043c47f010d17ee1fa85fb895217ee0f589a0823b0ec408ec3b7023917d60bd89328bcf129c2f3c3fb0e01171e23c85c788ee021a2cecc470b3b31242cec8d70b3b03242e1457d8f1615f600188f280a7014c1454119822a0462260c7810afd10f621e837089670d641b2443d8e9e0d921eec04f07bb11cc1eec37b07bb325c1eec64b01890da634989ce863f10cc37342cf85660bfa10cc9750433188c38241b191b62b2a08fc1b1023f0da408fc11f04330864167c1b1059f2b94167c295059f0a74167cad3059f2b7c167c8f7059f2b94167c9f3059f208c167c4bf059f1e0c167c31f0789086608f821995ca086655d8ade836306c456a411f859e047e1ee811f823e086659e821995a608665738219854208665288219843210f6158843d8bf610f62f3843d861210f6468843d95be10f630f843d937610f63cd843d8b8e10f6077843d921a12ca167c3dd059f0a74167c11f059f0a84167c2a9059f2b4c167c2af059f2b44167c76f059f24dc167c61f0b8d086610c82cf957e2b7a10cc3dd04330da410cc3dd04330e6c10cc11f043317ec10cc5e704333eac10ccadf04333c6410cc8f304332aec10ccaad04333e5c10ccae7043316c410cc6ff04330aa410cc2af0433100c10ccad304332b4410cc76f043317c410cc219059f2b74167c5f5059f2b24167c11f059f0f74167c43d059f3834167cc97059f17ec167c2cf09830a74260c4c10afb16742bec9370afb31ec2bec6550afb15f42e344c187ba130614e84c195a6130656884c18ede130621984c1941624da21ecac315bd0f7656a83dd8d1a2b7a1d9c2f7087906c63468ade823f047c0d8c9f30363238c0d8c36903630a540d8c29d0363) (ReplayFast.packedGroup 6 0x103e010840f8cc6103e005840f8d9e103e15d840f92be103e488840f8ad234b21f9c62107e7341437343bd8eee24e21cec1650a150de6302869684b31e6412cc7b50e1909563e28255800603ba115c33704571eec3d8419b92162b42058c19b016326d4058c76901632b04058c0b104572b94115c9f304571acc115c11304572b4c115c42704571d24115c1530457047c115c72104570e745654113853629da058c6b30163044c058c22b0163066c058c45d01632b2c058c3b901632b6c058c9b5016302c412ac37904ab25e412ac79704ab20dc12acadd04ab126412acac904ab02e412ac76904ab26d412ac74104ab022c12acac104ab1a9412ac02f04ab088c12ac48b04ab1b2412ac44904ab0a8419b41139402044e35980b1845602c60cd80b188ba02c656580b1877a02c61dc80b195b602c642980b195be02c61db80b182ca02c64da80b18ed202c656080b18e8202c63a480b1900602c604580b192da02c632980b18f0a02c656480b188f602c64e580b184b202c639f80b184aa02c605c80b1877e02c602d80b1822202c61f980b1822602c63b680b1829602c6058840f816a15521f9c56515a108ae4da822b958208ae569822b853608ae53b822b833608ae22e822b959608ae1dc822b95b608ae56f822b936a08ae3b4822b958208ae500822b84560fce35983f3930e0fce47f83f38e920fce39f878484572b4c115c19b04571174115cacb04570ee4115cadb045710cc115c0ff04570f34115c29b04570a54115c2990457066c115cacb04570ef4115c76904572b04115c33704571acc115ca0304572804115cadf045722bc115c9b504571da4115cac104571d24115c40f04571ec4115ca7b04571f14115c285045708ac1f9ca8d07e70fcc262cae7098b25bc262c7c7098b0694262c73f098b1e74148440f9402103e56f840f936a103e3b4840f9582103e0dd840f881e131656884c592de131657384c589d213163c284c592da131614884c5949a29ea207c1bb081f0b14207ca03081f2804207c9b5081f1da4207cac1081f203c207c773081f29ec207cadf081f22bc207c517081f0a14207c7c5081f0a44207c40f098b25b4262c4c50a9d11763468ade884f1d24213c7a9084f1ecc213c29d084f1f8419b419b8336109e572842793e6109e0b284279582109e213845d9596117621c845d88ba137656584dd95ca137635984dd8b2a137602d850a88bb2b2c22ec43908bb142c22ec06508bb2b6c22ec50f15bd109e3468ade833711740cdcacb0337109c0cdc165033726d40cdc7690337066c26ec62f09bb016c26ec4dd0b9310e428544dd8d66137650084dd89ba172640185c984322b6a0cdc42703371da40cdc9b503372b040cdcad303370a540cdc29b033729dc0cdc6b3033726d40cdc749033721140cdc1cf03371d040cdc1750337066c2e4c1670b9328042e4c5c90d9b10d4366c5cb0d9b1c34366c1550d9b1cfc366caeb0d9b27b4366c8a915bd17264f985c9940a13da22ec42708bb210422ecadb08bb047c22ec6b308bb26d422ec76908bb2b0422ec74908bb11742e4cad30b9313742e4c7a90b931ecc2e4c29d0b931f8442244dd940a13764f984dd886213da22ec6b308bb047c22ec29908bb117426ec34309bb172427b442789ba109e56d84278876109e0b28427884e1b3656586cd91ce1b364cc843889bb1374366c68d15bd137626e8ade8c2f06ec3d544dd8ed213760b284dd9596137630b84dd9592137636184dd89ba1b3656e86cd936a1b36366871395821c4e389885d886621764cc885d88722176473885d821a217642e899f95a2267e491899f95a6267e14d8a7692471014491c29d124521763a0885d811621764aa885d81ca217606b885d91ca21761a3885d95a621760a9885d900621764b6885d8ca621764f6885d90ba267e274899e933328144ccc9f30fa911462288ada93073ebc3f649718b7a2b4a48dc2bd15cd245e43883e2873b0ef41ce44179596105e5728417882e245e1f189178c2a142a20bc417159522ee56588bb80ca142a224cac108911ab63278740873722ec1cd4305860a0e6a2d8c5b10735115e356839a888b115c22248bf879a22fe543816e86ff3a1c1bf477f9a72259227dcd05019910f61d888be8727296453c437f8e520e4a0eccd2d03b334ac0ecc1d909f502a656580a981522b92153c2a706ff10f41bf473995a21ce63bf82908d331a6456e43ff8d421a8a089c11102271ce4089c0470227044c2aa41dd86fe0ffa078c0f103b9158e2b189179096102a329cadb0ca725b432948bb922e2b9a262c4c50f09127624e84fe829b162c0a6c599029b2b240a6c14d15b50f9e1f388bb851e22ee48d86c0842f085c45dc4310fa921be3c28ada8a0b1414572439f873e0cda229c3e511750e4e1ca83938726114e790845388a60d8e477836390de0d8a3fbc3fb09851cae39587f691730a1453d469b85161a6e3c584028d3322e4564448989121c121c8ca05072310d41c8ca3709fd0e3e1c8838e8baf0e442eb43938d321a6a1b1c39313f900b6016836292cb27ec1b145df805a177a4a0c9fb0bbd03360668d208bc3271469042ff819a347a168c9c51a3d0ace15982d0854f0a9c17f43998732271a1cac395139d0d8e1b189ea8bbf17844f5436186c227d21bdc5df13e9013e1bd804e8a1b)))) (q (q (ReplayFast.packedGroup 6 0x75634881d58cf6075616981d59f2e075650081d59a8607561bd81d59b3e075631f81d5831202b605c80ad815a07564b581d5959207567d581d5879e07562dd81d587360756749859c8313350c0c4cf19031337540c4c76103132b0c0c4c347031314ac0c4cfab03130e6c0c4c1b90313145c0c4ca6903130a1c0c4c749031306240eac72703ab0a140eac97503ab13040eac58703ab2bac0eac8a703ab212c0eac3ab0f8906e601081b98cc606e600581b98d9e06e627781b994f606e656e81b99d2606e60a781b9932e06e619f8e788343048c0d0c6b303431ec40d0c0d1034315940d0c2d303431d840d0c9f3034328040d0ca0503432b440d0c21703432b6c0d0c1a1037310d40dcc433037310a40dcc8ff0373172c0dcc8cf0373188c0dcc4eb057d068650281a193e6068656881a1842e068656d81a18246068635981a18f62068650181a195be068656181a189ee068607f81a18e56068626681a195ce06860d081b9811606e62e281b987f606e64df81b989b606e656e81b98f8a06e604481b981de06e60cb841483432b7c0d0cac3034320a40d0cad1034315940d0c0ff034313340d0cae70343103c0d0c8c10343115c0d0c9f3034328140d0cf1903430f340d0c0d1034313dc0d0c6850343325c0d0c12903431c6c0d0c68b034316540d0cc63034324ac0d0c0c503430acc0d0c0cd034302c40d0c2170343397c0d0cadb0343382c0d0c123034336440d0c02103430cc40d0cdd5034336b40d0c6630343002c0d0c2c503431acc0d0c7b1034316f40d0c19b03431a440d0c67b03430b4c0d0c76103433e5c0d0ca0103433db40d0cd43034325040d0cda30343196c0d0c67103430b7c0d0c6cf03430f4c0d0c1a303430b3c0d0cd1d034334ec0d0c37b0343367c0d0c63f034319bc0d0c97b0343051c0d0c0b9034303d40d0c0ad034325ac0d0cac9034309940d0c26303433eac0d0c3cf034316ec0d0c59103431bfc0d0ce9303430cd40d0c69f03431b040d0cf630343252c0d0c83303430fdc0d0c1b90343071c40b414795a2051e07f8147899a051e573814793e6051e502814789ee051e08e814795be051e3958147858a051e0cd81479406051e56181478162051e1a381478a56051e12a81478a2e051e5348147951a051e14381478e92051e23981478f8a051e0a381a183aa068656e81a189b6068622c81a084ab2b7c12acac304ab13bc12aca7b04ab2b7412ac3fb04ab239412ac4db04a90f4e57383d391820f4e22b83d395b60f4e56883d392560f4e6d683d38b7a0f4e35983d394020f4e68983d391fe0f4e0da83d390660f4e1e583d381720f4e07a83d395920f4e13283d38dca0f4e18683d38dc60f4e45183d387a60f8652683e190ee2baa1e5cc97079727cc1e5cf97079728041e5c347079714ac1e5cfab07971bfc1e5c6c10797013c1e5c907079726ac47140d195be034634280d18ec203464f980d19402034650280d18aca034656980d18662034605f80d18f3603462bb80d1843a03460a880d195b603461f080d19292034621980d181fe034606883cb879a0f2a1f0ca0507c315941f0c9f307c32b7c1f0cac307c32b4c1f0c0bf07c315dc1f0c84507c305441f0cadb07c30b4c1f0c59507c302a41f0c79b07c308741f0c76107c31acc1f0ca0107c32b441f0c0d107c310d41f0c43307c3172c1f0c70d07c313c41f0c05b07c31dd41f0c3e10c4b1cac312c3b70c4b13ac312c1110c4b0a2c312c0e70c4b0014312c6250c5f004c317c9d1055918963cd8625843a1896569862594061896500862594a2189641286258256189647c862584f21896146862581de1e8a068c79b01a3280c068cac301a303fc068c6ef01a30f3406845778aca15de16985778ec215de35985778b2a15de16285778ad215de4e08577900215de40385778c5e15de21a8577886215de219857795a215de573857795b615de2e58577870615de2bb862580b618961db8625959218964be8625855a18960458625811218964ea87408663048c198cadf06631a14198cac306631d84198c6b30663280c198ca0106631ec4198c32b06631dec198cad1066318bc198c84506630ca4198c0ff06630e44198c433066310a4198c70d0663233c198c3310c4b240c312c9f70c4918be568862f8ec218be359862f940218be162862f8ad218be4e0862f864618be21a862f886618be214862f919e1c32302c95715d5172652b85c994b21e7a278c79b09e31e84278ca0109e313c42e4c7ef0e110ca61e683298ef20ca63b783298652284a2cac68d15bd15a64e080fe8acb2b7c2b2c68d159515563fb8adc8a9f27cc2a7cae50a9f10cc4b7450f891a143e15b83a889e32b4c278c38309e3166c278cae709e30f34278c21f09e31cfc278446d8c5611b62fb846d9b5a11b61ac846d8b1e11b226ece7b132d131616f84c59b3e13163678a3c88e31164404445d9d26265a224c71b08931794224c61d08e1109e7cb839a881f1d7c207c813066d013e6ea804f9a86013e569804f8252013e38d804f818a013e027840f85fe103e4a0840f9b46103e32d840f8ce2103e16f840f95b6103e159840f9a36103e69d840f86f6103e6cf840f8c7e103e337840f92f6103e476840f9cbe103e167840f8bb6103e464840f9b36103e315840f8cd2103e310840f9caa103e736840f9d16) (ReplayFast.packedGroup 6 0x25ec0a3ce59028f199c0a3c6b3028f2b740a3ce91028f26fc0a3c997028f051c0dcc2150373161c26041a18ad2068606881a193e6068650281a18b2a068663181a195a2068627b81a181fe06861e681a1899a068657381a1902a06862b281a18772068656d81a19e32068656f81a18e56068656981a18d66068656881a18aba06862a981a19586068634281a18d22068609181a1905206866c881a18f62068670581a1834206e604581b98baa06e63a581b9850206e64df81b9837606e656e81b992ae06e63c081b9811206e656481b9882a06e62c8899283432b9c0d0c813034320540d0cad3034315940d0c3b703430ee40d0cad103432b7c0d0cac303430adc0d0c1650343154c0d0c0b103433db40d0c3d3034306f40d0c265034303d40d0c76d034325ac0d0c34703430f5c08ecadd023b11cc08eca8d09dd033e50080cf9382033e40380cf8b36033e43480cf8752033e1db80cf8762033e067811d8eda0476145811d889a04763ba811d919e1c1a068cadf01a32b0c068c0d1023b04740d0c845052904760d0811d817e047656f811d8d0a0476068811d824604766c8811d8d22047633d811d8aca0476561811d85a604763b0811d8d660476500811d8b2a0476414811d8aee0476705811d823a06e621a81b9886206e621981b98b9606e638681b983c206e60c481b9815206e62da81b99356051e14d814791721d22054c05b015310c4054cadb015310a4054c2c5015327cc054ca0101532814054cad1015336b4054c7750153142c054c0a9028f04440a3c3b7028f13ac0a3c76d028f0ab40a3c94b028d062656d81898ec206262e581898b2206265648189811627820a3cadf028f23040a3c50b028f3c640a3c92b028f02c40a3c433028f344c0a3c431028f318c0a3cac3028f3db40a3c347028f23940a3c3cb028f2b740a3c457028f2a64239411d95be0476342811d8342047605f811d8aee04766ea811d90520476705811d81a20476091811d9b2204762b2811d8b2a0476631811d828e0476407811d823a06264cc8189811606265738189992e062609481898e36062634581898b1e062627d81899a0a0626010818993e606267cb818994060626500818995be06260588189877206261db81899e32062607f818995b6062672f818981d206262be8189899a062606281899b5606266a181898b8a062616781898cc606264a08189937e062653a8189829e062668e8189801606266d1818995ba062674981899f56062669d81898cb606261a08189873606261bd81898ce2062673c84c4823b266408ec0d1023b2b7c08ec685023b068408ec0bf023b159408ecac3023b0b4c08ec347023b051c08ec80f023b2b9c08ecc97023b04a408ec71b023b1a2c08ec58f023b13ec08ecd05023b202c08ec577023b375408ec829023b382c08ec2c5023b048c08ecd91023b008408ec691023b19ec08ec761023b1acc08ec9f3023b3e5c08eca03023b280408ec595023b318c08ec0b1023b1cac08ec3b9023b0edc08ec11d03133c640c4c0ff03132b6c0c4ce5f031303a40c4c57d0313350c0c4c3cd031313340c4c0c503130a6c0c4c941031336ac0c4c2cf03133eac0c4cda30313198c0c4cd1d03130e6c0c4c65b0313002c0c4cd3b031319c40c4c37b03130b7c0c4cd9f03131b3c0c4c63f031319bc0c4c1b9031325ec0c4ca69031323b40c4c749031317140c4c2bb03130a140c4c16703130f940c4c5cf0313394c0c4ce6d03133a2c0c4c911031318840c4c669031318ac0c4cd9b031323240c4cd35031334ac0c4c26903130e940c441479052051e705814795be051e34281478342051e05f81478aee051e06881478246051e6c881478d22051e33d81478aca051e561814785a6051e4f981479406051e50281478b2a051e631814795a2051e27b8147842e051e07f81478e56051e56d8147899a051e5738147881e051e0a381d5811607562e281d587f607564df81d589b6075656e81d58f8a075604481d58c5a03ba0a3cadf028f2b440a3c0ff028f13340a3cae7028f23040a3c457028f27cc0a3ca05028f3c640a3cadb028f13dc0a3c72b028f134c0a3c92b028f36b40a3c761028f1acc0a3ca03028f2b0c0a3c0b1028f3db40a3c347028f0a6c0a3c255028f2a340a3ca8b028f11cc0a3cf63028f2b740a3c3cb028f23940a3cd13028f08240a341a181a2068656f81a1958606860d081d5908a0a520d0c12303431acc0d0c7b103431d840d0c1a103ab0754131c43504c710cc12c41d593e6075650281d583aa098e10b8ada83ab048c0eac1a103ab0db40eac76103ab1acc0eaca0103ab0754131c08b04c71714131c28104c726fc131c4c104c72b74131c5911321075641481d59c16075619881d59baa075609181d58d6607563d881d5834207563dd81d59b5607566c881d595be075634281d5992e075606881d58252075638d81d58d1607562c781d589f6075668281d58b2a075663181d58f6e075662481d5818a075616781d59a3a075669d81d592ca07566d181d58cb6075633881d585be075601081d58cc6075600581d5940a075605881d593e607562b281d58f6a07563b081d5842e075672f81d58d9e07564cc81d5823a075639581d5812a075678c81d5940607563b981d591e607563dc81d586da075640581d5901e075616281d58b7a)) (q (ReplayFast.packedGroup 6 0x3461ec80d191ca1212067c347019f0edc067c3b1019f02e4067c29b019f0f5c24240bb8aca02ee56f80bb958602ee16980bb8ec202ee35980bb858a02ee02780bb80e602ee2ca80bb816202ee4e080bb900e02ee57380bb815a02ee56e80bb87ea02ee23380bb8176033e28180cf8a46033e34280cf8d66033e56880cf855a033e0d880cf8452033e25a80cf8e4a033e3d780cf8d92033e45180cf8ef6033e4b9853081771acc05dc3b701770ec405dc0b901771a1415640b995a202e63b680b9851602e629780b9916e1eba056c81b015b26fc1d740a9959202a62f680a98f6602a60cb857280e702fc039c0bb1105013e56f804f9586013e068804f809e01ce42282d6809f1acc027cadf009f2b0c027c0d1009f0594027c553009f2804027c04f00e710d4039c43100e710cc039c70500e72b6c039c07301532004054c80f01530964054c5b501532b4c054c9ab01530a64054c7b1015302a4056c50f015b13ac3f740a98a2e02a61a78a7a80e71594039c04f00e710c4039cadb00e70344039c55300e71acc039c43300e710d4039c70500e71644039cac900e702e4039c59700e7016c039c70d00e70784039ca0100e70624039c48d00e710a4039cadf00e72b0c039c2b700e70594039c59500e72b44039c0cf00e7233c039c50b00e70444039cad300e70edc039c4eb00e71db4039c32300e711fc039c1f700e72054039c07301533644054c0a9015b0b5c705404f823a013e407804f95ce013e056804f8f36013e05f804f8aca013e359804f81a2013e0b2804f8aa6013e2ca804f8162013e02780d5811603562ea80d5850203561fd80d5937e035656e80d58112035656480d5940203561f280d58aa6035607f80d58c2603561e680d5899a035649780d58f8e03560e680d58222035606e80d581c603562e385fa809f20a4027ce0b009f2b7c027c685009f1a44027c11d009f203c027c80b009f2034027c0ad009f1594027c569009f2b0c027c0d1009f0594027c595009f02c4027c999009f163c027cad3009f04a4027c71b009f325c027c68b009f3414027cae7009f1e9c027cd91009f1e6c027c0bf009f154c027c9f3009f3e5c027ca03009f2804027cc63009f0ee4027c3b7009f0ec4027cf19009f03fc027c0e9009f15f4027c29b009f0f34027c4cd009f0314027cfab009f36ac027c2cf009f0e6c027cd1d009f013c06acd1301ab071406ac1cd01ab07ac06ac1f101ab044406ac0d501b31b4406cc17901b31f1c06cc0d90b850476056811d8f4e04766c8811d817e04762b2811d8ad2047656f811d95860476068811d82ca04764f9811d940a04762ca811d95a2047627b811d89a6047607f811d8e5604761dc811d879a0476266811d9e32047656d811d95ce047622b811d80e6047608e814795ce051e05f81478d66051e2a981479406051e04581478baa051e4df814794d2051e56e81478112051e56481478bda051e2c8814781de051e32781478af6051e3e28147839a051e0288147884a051e088814781b6021a08ec829023b382c08ecadf023b1a4408ec813023b205408ec8c1023b159408ecad1023b2b4c08ecac3023b0adc08ec165023b154c08ecc63023b02c408ecf6d023b0d1c08ec29b023b051c08ec1cd023b044408ec0d7023b239408e414795a6051e1a381478772051e56d814795a2051e49581479b5a051e35981479402051e689814791fe051e1e581479ec6051e41981479526051e36a814788e6051e56e814791ca051e06b8a2a815b0684056c565015b1acc056cadf015b2b0c056c0d1015b154c056ca01015b2814056c123015b20a4056c7b1015b0db4056c22b015b36ac056c0ad028f022c0a3c5d5028f0a040a3c9bf028f228c0a3cadd028f02240a3cac9028f26640a3c3b9028f189c0a3c6ab15b502b641480ad9c1602b62b480ad824602b66c880ad8b1e02b656980ad825202b638d80ad95be02b634280ad992e02b634580ad9a0a02b62ca80ad98c602b63db80ad989202b606280ad859e02b668e80ad940602b63b980ad91e602b63da80ad8d2202b606880ad93e602b67cb80ad940202b64cc80ad9baa02b62c780ad95a602b609480ad8e3602b664b80ad8d1602b627d80ad9a7602b64b280ad9b4602b632d80ad8ce202b616f80ad804202b633180ad801602b66a180ad86f602b66cf80ad8c7e02b633780ad92f602b672c80ad8cce02b640580ad901e02b640680ad8d6602b656f80ad958602b60b280ad8aa602b62b280ad816202b61dc80ad876202b678c80ad95b602b672f80ad91fe02b60e280ad839a02b60f580ad83e202b605680d58772035672f80d595b6035678c80d5876203561db80d59baa03562c780d595a6035609480d58e36035664b80d58d16035627d80d59a7603564b280d59b46035632d80d58ce2035616f80d58042035633180d5801603566a180d586f603566cf80d58c7e035633780d592f6035672c80d58cce03561a380d58536035608880d59f5603561cd80d5828e035647280d58092035606980d58902035606a81b9879e11720a3c3b9028f397c0a3cadb028f3c640a3cdd5028f163c0a3cad3028f04a40a3c71b028f325c0a3c68b028f13ec0a3cd3b028f25940a3cda3028f196c0a3c671028f0b7c0a3c021028f198c0a3c00b028f0dec0a3cd9f028f18fc0a3c66f028f) (q (ReplayFast.packedGroup 6 0x106160804190e2010622180418302010625b8444801b0594006c001001b2004006cad3001b1594006c04f001b01cc006c595001b2b7c006c6b3001b1d84006c00d00830104021c50b0087016c021c1cd0087172c021c70f00870934021c6d10087228c021c701053501063b080418aca0106039804195be01065618041877201061d8804195b6010634280418d6601061a3804185360106208804194ee010625f80418532010656e804193760106438804191ca01064808041898201060e28041839a01063098041806e01060248110801b0034020c76100830004020c80100832b4c020c5650083013c020c07300831654020cadf00832b0c020c0b10083142c020c0410087016c021c34700871acc021cb2d00870a64021c1130087010c028c4bf00a321c4028c9bb00a3130456d4043965a010e089804388221552006c761001b1acc006c001001b2004006cad3001b013c006cadf001b2b0c006c041001b0a6c006c00d0087044c021c4bf008710d4021c433118901063428ade801b1594006c3b9001b2b6c006c001001b2004006cad3001b0ec4006c761001b1acc006c80f001b2b9c006c04f001b01cc006c595001b2b7c006cac3001b02c4006c347001b0a6c006c299001b044c006c411001b12fc006c5e7001b21c4006c9bb001b053c006cadd001b1304006c479001b2394006c05b001b184c006c00d0083034c08840018aca0006027800180e600062ca800195be000656880018d6600063b0800185a6000605280018116000602080018baa0006021800187f600064d58001937e00063a5800195ba00060e780019616000604180018112000656480018c2600063278001839a00060f5800191ce000602880018a16000608880018b9a000633d80018d22000656d8001876e000606d80018002021e177808786b6021e24c80878ae2021e0ad80878ab22722020c0a500831594020c2d300831d84020c04f008301cc020c595008302b4020cad3008302e4020c50b0083016c020c0bb00831594020cad100831654020cadf00832b0c020c2d30083013c020c07300830294020c0ad00832b4c020c0b900830434020c0df0083036c020c50b00830104043c05b010f022c043c761010f1acc043c2c5010f02c4043c5c5010f1d2c043c3fb010f26fc043c64f010f053c043c4a7010f2b74043c8bb010f0cf4043c36b010f021c054c5c70153020c054cadb01532b24054c0a9019f074c067cae7019f0de4067c47d019f03bc067c19d019f0704067c13d050d02e656f80b98ec202e62b280b985a602e634280b9811602e635980b9809e02e603980b98e5602e61dc80b995b602e62e280b98e9602e614080b987f602e64df80b995ba02e604480b988c602e656480b98f5e02e630980b9837602e632780b98f0202e645180b9886602e638880b989b602e613d8450815b0294056c565015b2b7c056cac3015b0b4c056c761015b1acc056cad1015b013c056c073015b1654056c0b1015b2704056c807015b2b9c056c0ad0173142c05cc10d0173016c05cc0db0173037c05cc0b9017710d405dc4330b9502e628180b9817202ee56e80bb882202ee40d80bb8fca216a05cc5c707e902b640280ad814a02b604580ad8aca02b656f80ad958602b616980ad8ec202b635980ad809e02b603980ad8e5602b61dc80ad95b602b605680b98e8202e63a580b995ba02e61fd80b9937602e620580b9811202e64ba80b9959202e634880b9831202e630980b98ac602e621980b989b61e3a052c0bb014b1594052cadf014b2b0c052c2d3014b1d84052c433014b10d4052c5cb014b10c4052cadb014b188c052c4eb014b1acc052c2c5014b013c052c073014b029405ccad301731a1406740a58aca029602780a5858a029635980a58176029656f80a585a602963b080a58866029621a80a58b96029621880a595b6029631180a589d602962ca80a580e6029602d80a5814a02e61db80b98172035640380d58d0a0ab205dc56501772b7c05dcac301770b4c05dcad101770b1405dc04f017701cc05dc595017702ec06ac0d501af2b4c06bc0d701b3133406ccae701b3036406ec10d01bb034406ec685068d036635980d988fa03662b280d995be036656180d985a603663b080d9858a03661dc80d995b6036634280d98d66036656880d980e603661a380d98536036606880d994ee036625f80d98532036608880d984ca03664dd80d98f5e03660e680d985da25a206bc56501af2b7c06bcac301af0b4c06bcad101af013c06bc07301af165406bc0d701b3043406cc0d101b31a141a340d78aca035e56f80d79586035e16980d78d66035e03980d78d0a033a06ac0bb01ab159406ac2d301ab1d8406ac6b301ab2b4406ac2c501ab013c06ac07301ab165406ac9c101ab035406bc88f01af02e406bc3b701af28fc06bc50b01af140c06bc05b01af073406bc4b501af12e406bc70f01af172c06bc7af01af25fc06bc8cf064d035640380d59382035616280d595be035634282ac8177159405dcadf01772b0c05dc2d301771acc05dcad101770b1405dc04f017701cc05dc595017702ec06acad301ab1a1406ac34701ab034406ac88101ab043406acadb01ab1cac06ac0cf01ab0a6c06ac4cd01ab29dc06aca7d01ab2b9c06ac3fb01ab2a3406ac4db0f89034607280d181ae) (ReplayFast.packedGroup 6 0x1a2c083c4fb020f1dfc083cda3020f34e4083cd05020f0314083c2cf020f3474083cd35020f0d84083cd9f020f197c083c671020f0b7c083c021020f0e34083c00b020f2324083cd9b020f191c083c66f020f25ec083ce59020f199c083c0d7020f156c083c359020f17dc083c669020f1884083ce55020f288c083c371020f0d94083c583020f36ac083c31f1a2503c64df80f18b7e1d12075cad301d70c1c075c28d01d729643eb40e381560a2a06ec98f0189036620180d98fbe0366075828a81af396434940d5934e2b42069c6bd0a65034656a8292819f2b2c067cae5019f10ec4c540c7936a21e205ec973017b292c05ec823017b283400940bb8ede02ee56880bb855e0cb205cc7e101731fac2c440b195ca02c61d887f8815b1de42f140a98dfe029e1828456814b2b9c052c39b014b15f451140a386ee028e45784a0811310cc2d74087835a150a041c05b010718e4285407795ce01de2c4807793b62162039c18703a1013e09187b280871dac2f9404183ba0dfa01dcd3500770b3c68e400f8bb2260a000c001001f2b94007c9f3001f003c01dcadf00772b0c01dc0430077154c01dc6b3007701cc01dcae5007727cc01dc0a7007724dc01dc87100772b4c01dc8a30225003e007803b854600ee000803b95ca00ee56f803b958600ee4f9803b882200ee01d804195b6010656e804186de0106000804195ca010656f8041958601062b28041808601062a9804193e601065688041887201060b28041809e01064b9804192fe010600780418d66010616b80418452010614c80418fc601062108041817a010656980419102010640180418146010606880418eda01061fd8041821e052a01dc00100772b9401dc9f300772b7c01dcac30a99003e000800f95ca003e4f9800f8d66003e3d4800f823e003e3d7800f8aca003e21c800f95be003e561800f8086003e15b800f82ca003e2a6800f95b6003e007803b837a00ee45d803b821200ee2118542801f0004007cae5001f2b7c007cac3001f1594007c043001f154c007c9f3001f10e4007c165001f1534007cadb001f013c007c973001f25fc007c6b3001f0adc007c0b1001f0b5c007c337001f003c01dc29b00772b4c01dc51f0d91003e2a9800f95ca003e210800f866e003e4f9800f8872003e568800f809e003e4bf800f92e6003e041800f95ba003e1b7800f886a003e3d4800f823e003e3d7800f8082003e569800f8226003e2de800f964a003e1fd800f9356003e451800f8952003e20b800f8582003e0dd800f836a003e03b800f8e56003e1d6800f8846003e3a5800f8826003e045800f868e003e53e800f81a2003e472800f8a2e003e1cf800f84b6003e055800f917e003e143800f8216003e007803b8076021e08a808783b6021e07881ae8107206c041c9bf01070c44041cad30225010e04180438002010e572804395be010e4f980438d66010e02180879586021e3b08073853201ca041c04301070004041cae5010727cc041c6b301071ebc041c77101071024041cad301072b7c041cac30107029c041c8a3022501ce4918ad280a3173c4d940438002010e572804393e6010e2b2804395be010e56180438162010e2a6804380e6010e56d80438ec2010e16980438086014656e805186de01460278051886a01463058051829e014622d8a76809f2b94027c9f3009f123c027c5050105010e021804f95be013e561804f8002013e572804f93e6013e4df811280872b44021cad300871594021c00100872b94021c9f3008710e4021cadf00872b0c021c54d00871d84021c2d300872b6c021c043009f2b74027c36f009f013c028c11f00a30144043c45b010f182c043c48f01071854041c72b0a150146058805180020146572805193e6014656f8051958601462a6805195b601462b280518ec20146021805195ba01461b780518d66014621c805180a2020e1fd8083886e020e30580838912123a028cadf00a32b0c028c00100a32b94028c9f314ed013e359804f95ca013e4f9804f8f66013e3d4804f8ef2013e3bb804f809e014646d8051818e21b2027c6b3009f2b94027c9f3009f208c027c84d009f228c40140438d66010e572804393e6010e40d8043937e010e208804389160a8a020c3c500830c44020c9ab14fd0006020800195be000656180018002010e02780438d66010e3b08043908a010e49189cc80832b7c020cac300830004020c84500830a54020cad300831d84020c6b30083013c020c2a100830a74020ca4500832344009400d8772041a000c16500030034000c08b00030004020c80100832b4c020c5650083013c020c07300831654020cadf00831acc020c76100830104021c5d5008726ac021c9bf008726ec021cadd00870224021cac90087184c021c64f0087239c021cadb00871304021c87100871a1426740418ec201063598041801a010604580418002010605880418b8a0106140804187f601064df80419376010656e804187ca0106261804195b6010647f80418866010635980418ec2010600680418116010602780418aca010603980418002010614080418b8a01064dd804187ca01061fd8041816201064df804195ba0106261804195b6010647f8041811201065648041901e01065738041829e0106253804188ce01062378041868a010630980418982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11021e5cd1d0797163c16743af8a5e1eb21d6c7790f590eae3a083ab848a10ba1d0c55307431d8416e439f91aa2b421c3c6a902a5052e2ef814b8e36052e345814b818a052e159814b819a052e69c814b86f6052e6d2814b81e6052e68e814b9a6a052e464814b9b42052e32f814b8ce2052e16f814b88ea052e339814b8016052e2f9814b86b2052e6ce814b8c8e052e337814b92f6052e72c814b8cce052e06b814b842e052e0a5838781e60e1e2f9838786b20e1e1b283878b060e1e2c78dac83ab1974469413b8276075616781d58be607561ac81d586ca0752037c25d00df01bc130437f94ee0a821bcc1ef086d0db62cc85ca86b71fbc3d8434f8ef625c21a4c74b06930a04300411d8e0a047608e870e868f016c1a3c6e9068f22d43564087810e2b4213bc70504ef1c3c13bc24d04ed0c6608f87a8862f0ee418c41e783ce0c5a19fc1590515096e157825b855205da10ec365043b0dc40ee404f809e1ec20bbc16502ef1acc0bbcad102ef2b4c0bbc76f02ef08740bbc7af02ed0876000821d95aa0a720bbc34902ef2b2c0bbc25b02ef00040bbcad502ef0cfc0bbcae502ef1acc0bbcad102ef28140bbca0102ef08740bbc2b102ef0b740bbc55302ef26d40bbc34702ef07bc0bb421d94060876500821d84b6087656f821d957e0876000821d95aa0876359821d95a20876569821d8ede0876150821d853a08763d8821d936a087610e834f86060d3e1f283f086931acc1a4cad106932b4c1a4c76f06930d041a4c12306890d1e56983478476200a1a2c11f0f650d0608f832a84b72b4412dc33f04b7000412dcad504b7383412dc6b304b72b4c12dc76f04b72ca412dc2a104b70a7412dcd4304b73eac12dcd9104b7096c1a0c40506831ec41a0cacb0683318c1a0ca05068328041a0ca03068305441a0c44906832b6c1a0c341068b0b741a2c553068b07bc1a2c8ff068b24041a2c6dd068b26ac401434195ca0d06502834182a20d06501834194020d0656983418e460d0656883419f2e0d063b783419ba60d066d5834185620d0610e8341863e0d061f2834187420d063e7834188820d064b183418a1a0d061f88341879a0d0650f83418e320d061168341992e0d0627f834195ce0d062d883419e120d06345834188660d0637f83419a260d0678c81d2867f000419fcad5067f1acc19fcad1067f2b4c19fc76f067f27cc19fc7af0539069e67d81a7834e33f211cc239067f08fc483433d846a0cf611d8906832739540c9433795a60cde40c821e86330c6456d40ad8bd602b2131c1ff04c50cc628b8a7c865b18cc196cacb065b0904196c0bf0d010c9e528832788b60c9e1fd8a7a84172b44105cad30417082c1a4431f8b922b420efc1df15cd096e08f825a838b0fd40e240ad840202b2188c4f915c90b864598ae481070594041408f811e223a16cc24108450b4e00a8902858b17941ee42638406098a15fcae5057f0ee430742b78b1e13ea151c6af0547185c3a5429b83960a6e42b88988533179414cc68b0533341414ccd1b053334d414cc5db053334ac14cc2cf053309bc14ccc7b018909a60b28269848209a631d850a84c720e4131c1a91599096e14a825b95a6096e359832a823f17c408fc11f15990956743839884831cac56f422b8d8208ae37f822b8fda08ae49a85b0807718fc01dc647007736b401dcd9b0077163c01dc03b119100360068aca842f0acc10bc69508d908562db82158d621d0a0fcc5f1077907de343844083e32b440f8cdad03e324ac0f8c36503e303cc3a741eb9376237a0f0c8a303c3238c14841db8a362b720eac37103ab0b2c0eac64b1ba9074e72f81d38042074e33181d38016074e17f81d38efe074e6d181d38cb6074e33881d385be074e36781d39a72074e1bd81d39b3e074e31f81d38cde074e4bd81d381ae074e15d81d38522074e48381d387e606020e6c457039b187c37f41b1940a06c652581b1880e06c650781b1942206c627981b1895e06c614681b195a206c600281b0825304a463e41c58946071625381c586ee07161fd81f8837b004c53b41b9959606e663181b992560e020d7c7790f6106a663e81a990fa31ea0d0c82d0cad067672b819d9c9e067673888c6832b0bdc0cac0c3072d064e73781939cda064e17e8e4e8317297c220418995ca06261d88730815b2b4c056c193015b062c056c3070159061e3ba828a82ff2b4c0bfc64b02ff1c8c0bf418195b6060672f818190ae15d2021c71b00871a2c021c2ff008734e4021c37b00873414021cd1b008734d4021c8c900873684021c63f0087191c021cdab00873674021c359008724ac021417f9ba605fe38d817f8d1605fe17f817f8efe05fe69c817f86f605fe6d2817f9a0a05fe68d817f9a6a05fe464817f9b4205fe32f817f8ce205fe16f817f88ea05fe339817f801605fe6cd817f8c8e05fe337817f92f605fe72c817f8cce05fe06b817f95a205fe6d6817f925605fe363817f818a0b620bcc84902f30f040bcc82b02f308e420f414f82fe053e0ca866c82970dc40a5c387144d051e78f81478d1e051e17081479eda051e408815c827b166443d41298c8a31ea08ec24d023b1d0408ec74b023b0a0408ec2410c01045623281158b0e1002089ce5f1cd1043e568810f8eb20352084c5ff0d2d03c607881098352137a083c71b020f) (ReplayFast.packedGroup 6 0x2e608f80b9917a02e605c87b0824f0004093ce0d024f2b54093c295024f374c093c29d024f3644093cd43024f2b4c093c723024f177c093cda3024f2804093c9f3024f2b94093cb29024f0e84093c5ef024f1acc093c4d7024f02f4093c9a9024f16a4093c5b5024f36b4093c65b024f19c4093c2df024f0084093c673024f002c093c803024f0cf4093cd13024f0b44093cd39024f0dec093cd9f024f18fc093c66f024f25ec093ce59024f199c093c0d7024f0aec093c715024f1484093c167024f054c093cf19024f2b7c093c12b024f0a84093cfab024f049c0a6cf97029b2b6c0a6ce5f029b0f240a6c857029b2b2c0a6cc63029b394c0a6c92b029b0b140a6ce6d029b34140a6ce8b029b346c0a6c6c7029b18840a6ce4f029b39a40a6c14d02c3161c0b0c59702c318440b0c37502c3055c0b0c4cd02c32b9c0b0c45702c329440b0c83302c31bfc0b0c1df02c31b040b0c57b02c3272c7b641578002055e56a8157852a055e56981578542055e7d5815793e6055e7cb8157940a055e05e8157893a055e1cd815794a20c020a6c3b7029b3c640a6cadf029b3eac0a6c70b029b0c340a6c27b029b0fbc0a6c3bf029b2b740a6ce93029b0d540a6c4cd029b0c140a6c335073d04ae4f9812b940a04ae3a3812b95be04ae05e812b800204ae56a812b854204ae573812b852a04ae569812b955a0c22093c9f3024f2814093c241024f1d1c093cae7024f049c095caad15bd049e000812795aa049e4f981278482049e50281278e8e049e5738127817a049e1508127852a049e1848ad281ab2b5406ac25b0bdd02f600080bd95aa02f61f980bd82c202f605e80d5937603564d580d58d66035600a80d58256035614e80d58f5203561a180d58f62035650180d594ea035653480d5869e035609380d595be03560a880d595b603560a680d58aa603560f780d59292035647f80d58026035630680d5861a03560da80d581aa055e2a1815783c2055e14a8157879a055e13a815795a6055e2bd81578ef203ba0a6cad5029b0a540a6c5ef029b2b4c0a6c2b1029b096c0a6c779029b20940a6c89d15cd049e000812795aa049e3598127817a049e0b08127802a049e14e81278f52049e5348127937e049e56e8127936a049e4d581279376049e1fd81279596049e093814d852a05362f7814d89860536569814d8562053612d814d95b605361de814d904a05360cf814d934a05362cc814d8f0205360ab878e824f2b2c093c001024f2b54093c6b3024f02f4093c3f3024f0584093c015024f0a74093c7a9024f29a4093ca03024f1ec4093c343024f04ac093c9bf024f2b74093c9b5024f26ac093c9bb024f0fec093c553024f07bc093c127029b09dc0a6c6ef029b03fc0a6c095029b16640a6c14d02eb2b7c0bacae702eb0f340bacadb02eb23940bac46902eb000c0bac0ef02eb15ec0bac4e702eb0a540bac3bd15a50586572812b93e604ae05e812b800204ae56a812b853a230a05ec3f3017b000405ecad5017b047c05ecacb017b058c05ec3f7017b26ec05ec9ab017b1acc05ec015017b0c6c05ec553017b07bc05ec161017b2b4c05ec12b017b2b9405ec9f3017b24dc05ec7af017b0f1405ec0bd02eb0cb413b412b800204ae1f9812b82c204ae56a812b937604ae4d5812b802a04ae4df812b95ba04ae18d812b83e604ae0f6812b83de04ae2a9812b8d6604ae08f812b959604ae0b1812b817e04ae1fd812b87e204ae0958175899a05d61f081758dde05d61c18175872205d624d8175876e05d6382817592d205d646e81758c2605d6225817587ae05d6564817585de15b20b0cad5052904ae22b812b800204ae706812b87ee04ae6c8812b95aa04ae08f812b959604ae0b1812b87e604ae4da812b9a8604ae4dd812b935604ae483812b802a04ae4df812b95ba04ae18d812b83de04ae689812b85a204ae4a0812b9b4604ae010812b8aa604ae359812b817e04ae1f8812b9b5a04ae32d812b871a04ae005812b95be04ae009812b918204ae7b6812b925604ae631812b95a604ae6e9812b8e4604ae528812b858a04ae338812b9a7204ae682812b85be04ae1bd812b9a3604ae6cf812b8d8e04ae31f812b8c4204ae337812b92f604ae72c812b8cce04ae0958161903e058640e8161854205861f081619f560586502816193e6058650181618f3605860a881619f2e058656d81618dfe058647f8161843205864bb81618522058620581618da605863ec816182f605860b0817581de05d6203817593ce05d63d281758c5205d62bd81758f8a05d60ba81e6880f0cb4203c5970c0908665658219847a086631382198432101e4198407876e101e360840791ba101e78c840282572b4c095ca51025704ac203c825080f2434203c0ef080f280c1f0431b80020c6e56a831b8bde0c6e158831b84b60c6e152831b8eb20c6e573831b904a0c6e095831b921a0c6e18d840795be101e1f08407940603ba18dc23d06372b9418dc3e306350fde00083f795aa0a721f9c00107e72b541f9c17705290fc62b783f192920fc6309882e87c300041f0cad507c30a541f0cad307c30a841f0c29d07c31acc1f0c3e107e310241f8c8d100250f8600083e195aa0f861508a7687bb0f341eec4cd0fa10f661b083d98e4634d21e9c0a307a72ab419343cf95a60f3e3b783cf9032)) (q (ReplayFast.packedGroup 6 0xb2e0ba82ca86bb05d41ae43af8e6e059a1c1c33302cd0dfe24f8166826b04d40b34307860e059a1bac54b02cd04c6098816686bf0f1c0b3435589c6059a1a1c4df02cd0cb623081668637111c0b343198842059a18bc43f02cd0c562d98166862716b40b3430f8c82059a185c31302cd0b16000866c855b1a0c0b342a18b7e059a14ec5b902cd0a562db816684bb180c0b3420f8cee059a0dec67f02cd067e342816682bf19940b3415796de059a09cc5eb02cd04962ff8166824317f40b341038cba059a080c66102cd03e6324816681eb190c0b340b18b422252029c16700a705944a7403382ce00ce569803395ce00ce509803394a2067a012c167004b1334012c2af004b10a4012caad004b2b0c012cabf004b2aec012c525004b02c4012c4ff004b28fc012ca05004b12b4012c139004b0484012c125004b03d4012c033004b129c012c2dd004b11dc012c479004b05ac012c15f004b03e4012c103004b0974012c02502ad00ce0b3803381ea00ce2668033855e00ce2a980338d6600ce26f8033802600ce53c8033866600ce2ea80338a2e00ce5648033806200ce28c8033875200ce01980538922014e13080538eae014a07ac4cd01eb10a407ac0bf01eb03d4080cabb020313fc080c67d02032814080c6b30f5103d605f80f5899a03d615780f5885203d600380f581ea04060de81018202083e1dc820f95b6083e107829589fe0a563778295817e0a5625f8295852a0a76060829d95920a761d0829d8b220a7635a829d931215fa14ac7ad052b1f0c2ee420f940a083e25b8320837b13340dec429037b140c0deca05037b12dc0dec6b30f5103d605f80f5899a03d615780f5885203d60de80f581ea083e281820f940a083e25b88c2837b09840dec0bf037b10a40dec157037b083c0dec4ff037b27cc0dec52f0f59055e5028157896e0eba019c42900672b44019c15700672b9c019c4cd006700cc0dec0f5037b0c440dec503037b2aec0deca050379055e57381578852055e5688157899a055e07e81578622055e28181579576055e50281bc80672b9c019c42900672b44019c6ef00672b44019cae700671334019c2af0067004c019c42900670594019cadf0067059c019ca7700671c04019cabb00670b74019c4ff0067154c019c33300671acc019c9e302ad00962fe802582ae0096012803284b70a7c12dc2370379091e0b382478116091e2df869880e707bc039421991e62b7a0efc35f03bf1c8c2f9419f840a02b20bdc30b15b5038e29b80e282ef059c0bbc20502ef08342304175800232520b3c0011599058e33481638be6058e315816386b236720b0c24102c323dc2854157827228ba0a9c2470ac503563578152817b02fc05ec11f021902e62a980b98d6602e60f788fe80df0004037cacd00df1acc26f400195be0006000806f95aa01be0b0806f959601be0b1806f817201be05e806f82ae01be572806f82ce01be556806f95ce01be12d806f81aa01be150806f862a01be1d0806f8d6601be0f7806f8a4201be53c806f852a01be4d4806f8baa01be28b806f95a601be0bb806f8b5201be1c3806f8eaa01be4b3806f881201be266806f817e01be335806f875201be0b4806f92a201be156806f811e01be233806f95b601be04b806f8eda01be1cf806f851601be3c0806f80de05d63ba8175800e0c3a0b3c15702cf2b940b3c0b907c1058605c81618d660586000816195aa058618c829c82af02e40abc0bd02af00040abcad502af2aec1bf414d95ce053655688a48173000405ccad5017302e40a6c177052904ae6a1837a824f0c5c56540b9800202e656a80b9852a02e656980b9854202e64f980b995ca02e605e80b98172049e21a81278dde049e573812794a2049e56f8127955a29ea05cc00101732b5405cc0bd01732b7c05cc0b9024f1d64093c25b024f0a84093c30115cd02e678c80b995be02e609580b9800202e656a80b9852a02e656980b98e4602e66e980b99a8602e615080b99f5602e614e80b99b2202e659480b993e602e657280b99f2e02e650080b9940602e650280b9817a02e670680b98bde02e61d080b989ae02e635980b9935202e60a980b99a2602e62d480b98b6a02e66d680b98172049e5568127957e049e57381278b62049e26681278dfe049e399812795b6049e1e481279596049e63181279256049e1db8127858a049e2be81d28173000405cce0d01732b5405cc2950173374c05cc29d0173364405ccd4301732b4c05cc7230173177c05ccda30173280405ccb2901730e8405cc5ef01731acc05cc4d7017302f405cc9a9017316a405cc5b5017336b405cc65b017319c405cc2df0173008405cc6730173002c05cc80301730cf405ccd1301730b4405ccd3901730dec05ccd9f017318fc05cc66f017325ec05cce590173199c05cc7150173148405cc16701733c6405ccadf017302e4093cadb024f397c093c127029b0f240a6c857029b0f340a6c7cb029b2b2c0a6cc63029b394c0a6c587029b165c0a6c92b029b0b140a6ce6d029b18440a6cd05029b346c0a6c6c7029b18840a6c19d02ad02e600080b989ae02e656a80b993e602e657280b98bde02e635980b9817a02e64d480b9965202e61d080b9825602e614a80b995a602e614e80b9940202e650280b9877202e621880b98e6602e656580b98dde) (q (ReplayFast.packedGroup 6 0xbce53c8122812b047404ac6f9012b1bc404ac0fb012b2b9404ac1b7012b2b2c04ac24d012b1b4404ac8a3012b1bb404ac6f5012b0b9c04aca79012b0d0c04acadd012b0ccc04ac07d105d01a656f8069836e01a6565806981f601a637c80699a2601a62c7806980d2025622c80959a0a025668d809598c6025608e8095849a025637880958dda025637a8095886a025618c809585e6025678c809485e706dc179cacb05e703ec179cae505e71bc4179c6ed05e72604179c53305e70484179cac905e71d6c179c34315b902563688095914602562c7809587ca025604a82f3940a0bce53c82f3850a1d2204acf97012b2ab404acfab012b2afc04ac39b012b2b9c04acae5012b344c04ac2bf012b1f5404ac09505e713fc179cadb05e7397c179c3b705e71334179c40705e736ac179c2f3069301f453c42f395860bce70682f385a20bce69d82f392ca0bce6c882f39b460bce23a82f390ce0bce69a82f386c20bce6cf82f38cbe0bce1c682f380160bce31f82f387160bce16f82f38d9e0bce55682f395ce0bce50182f381d20bce2be82f3818a0bce16782f386860bce3a482f390060bce74982f385120bce6ea82f28633047418cc1b706332b2c18cc0fb0633093418cc6d10633228c18cc6f106331bb418cc6f506331be418cc435063329dc18cca7b0633281418cc2bf063301f456d427f955a07820dbc1bd15bd047607d811d8de20476376811d8dea047637c811d836e04764c0811d8486047608e827f837a2b7a08ecacb023b2b9408ecadb023b054408ec4b1023b0c8408ec121023b2b2408ec75b023b2b7408ec2a1023906de07d81b795ca06de0db827f849a09fe37c827f8de209fe376827f8dea09fe21a827f84fe0c6627f8319899a0c6656883198da20c661f2831991460b6623f82d995aa0b663a485a684ff11fc13fcad504ff12b413fc85b04ff09dc13fc00904ff09fc16ccad105b30abc16cc4cd010d09fe23f827f95aa09fe4e1827f95a60a5a0dbc1b704ff11fc13fcad504ff093413fcae704ff1be413fc6f104ff1bb413fc6f504ff0a7c13fc29704ff2b4c13fc40b04ff200c13fc27f05b326ac16c427f95a609fe13f831996f60c66148831984ee0c661de831982021f6a16ccad305b30a4416cc27705b30ef416cc1010fb106de37881b78dda06de37a81b78df2047207dc6f101f72b7c07dc97f01f71bb407dc6f501f71be407dcabb01f706dc07dc0fb05b327cc16cc7af05b32a0c16cc27705b30a143a440fb95be03ee18c80fb81f60a7a0dbcadf036f1bc40dbc319036f03ec0dbc6ed036f25fc0dbc6f5036f1be40dbc9ab036f29d40dbc277036f1ebc14f40fb95be03ee55d80fb894603ee07d81b794fa27ca07dc6f101f70c6407dc6f501f71be407dc4a701f70d4407dc98901f72b6c07dc9bf01f72b7407dc36f01f7093407dc8a301f706dc07dc6ed01f725fc07dc9ab01f709dc07dc30d01f70fec07dcabb01f710d407dca6901f71ebc07dc34901f70d1c07dc08b01f703ec16cc23705b30d5c16cc54105b3219416ccae705b302cc16cc3b505b30b641cf44a79576129e37884a78dda129e53d84a7834a129e1f184a7850a1d22251cadf094706f4565413d811604f6150813d827a2b72250c58b09430a5435643458ede0d160918344893f29e424fcb8714f512461498ad4891f0d543a6448995921226061848985ee00d21f5cf0907d73c1c1f5c3eb09132b7c244c8c115cd12166d684858f8236aa0efc5db03bd00a61b28029805212120d5cdd30357350c0d5c90703572b4c0d5c3e1035703140d5c2cf03571c8c0d5c5f303570d640d5c36503570dc40d5c137035718d40d5c46b0357215c0d5c291035706ac21743818d860e0609087a881e703cc1c0cd430703176c1c0c8c90703366c1c0c62b070319a41c0c621070339541c0ca2307030dc41c0c36507030d641c0c5f307030e04244c33d10cd1216167874e88ff067c56f417b886a05ea0e7c7e7039f073c39743b395ba0ece15083b3937e1e22072c0e507671db41d9c53707670edc1d9c3db076511f6359834288df067c56f446d8dba11b6372846d95a211b62c9844a88d326d41c144659596119629b8465809a142a231ca0d08c7283c212418b860e1ffa0bacad302eb03e40c541678b0e0d5209dc175027704ec0b341d583aa059a0a5c17502950f2e0ba83ca868f0d1c0b3421782ea085a14dc29b02cd04a6094816683f307e40b34215842a059a0f5c1eb02cd00ee0ba803a853305d414c41c5838a059a0f8c17503e106e60ba81b8829f21f40b340018002053a230c4c702cd0426084816681e303c40b3410782ea041a056c0ad02cd010e0ba804281d703ac0b3417f82ea05fe0bf8166835306a40b3445d82ea11b2167c175059d0ace0ba82b288b305d434544518ca2059a16dc17505b511360ba85f4889305d451a444793de059a222c8fb02cd10fe000889a88771fd40b34439897a059a21bc64d02cd050e0ba8142839300040e444259132059a211c50902cd10864f78166883f24a40b3441780021bda07dc0fb02cd103e49f8166880f1ae40b343f7800217a21f9c50d02cd0eee1dd816687df254c0b3406980d2059a1f0c64b02cd0f5e4aa816686670ccc0b3413782ea04da1c0c175070103ce0ba80f2870b05d41c243c782ea168a1dfc1750ab5) (ReplayFast.packedGroup 6 0x1acc08bc0bf022f2b2408bc6e9022f1ebc08bc161022f09dc08bc52d022f057c24140f7882203de56e80f7802603de12d80f7849203de46180f7886e03de18b80f7959203de50780f78bba1d6a05bc1ef012902861508178812b11fc56a4087931205ea030c66f00c30e24030cdd500c318ac030c1df1b350176631814a80972b6c025c78d0097054c3c74035852600d65698035853e00d601a804b80ba012e2a9804b96ea012e3b2804b95be012e21a804b94ee012e53d804b8486012e52b804b94a2012e573804b8096018631381348097102c025c2910097225c025c21500970b04025c2a100972b24025cadd00970fd4025c92500970dcc025c487132900d621a803587f600d64df8035936a00d656e8035809600d61b7803583ea00d60308034809710d4025cadb00972624025cae500971f54025c24100971e94025c4ff00970a7c025c9ab009725d4025c3c1009726ec025c29300972b4c025c40b00971e04025c9b5009726fc025cadd00970fec025c16500972b7c025c069009700d4025c55300971cf4025c3a100970fd4025c0a300970ac4025c53f00971f14025c73900972b9c025c915009702c4025c5010097087c025c8510097071c025c04b010f243c043c17d08290176149805d95a6017614f805d870e017602e808795b6021e47e878080bb0a4c02ecad300bb0e1c02ec29f00bb021c02ec05d012b2b9404ac8fd07c5021e1218a7680c31ad4030cac900c326fc030c54700c32b74030c97300c325d4030cae500c31d6c030cacb00c306f456f405d85260176569805d853e017602e806192e6018651b8061929a29fa02ecadf00bb054409a4035852600d65698035853e00d601a805d80c20176564805d80ba021e53b80878526021e5698087806a021e017808780c2021e564808780ba021e21a80878686021e56e8087932a021e03480879356021e4da8087810e025656d809591fe02563c0809583de0256160809586e6025656f8095846e2b9a043cae5010f1f54043c293010f2b4c043c3b9010f2b2c043cadf010f096c1a240618686018656e8061852a01861c1806188d201864b0806192ea0186313806195b60186565806186f2128202ec24300bb0a7c02ec34300bb2b7402ec02f00bb2b9402ec03500bb01a402ec29300bb2b4c02ec43500bb265402ec05d00c326ac030c9b500c329a4030c7a500c30184043cadb010f23fc043c781010f07bc043c9b7010f0b04043c373010f2b7c043c2fb010f014c043c2b10b01018621a8061805e018657280618faa01861dc8061959601860de8ade80bb0d0c02ecadd00bb2b9402ec08700bb1d2402ec38700bb200c02ec72100bb242402ec78100bb092c02ecadb00bb130c02eca7b00bb0b3402ec51700bb1fac02eca5100bb1f9c02ec75501ed00d60438035805e00d6572803587f600d614f8035852600d63a4803595a600d6390803594ee00d653d8035940a00d61218035872200d63f5803594a200d63f380358f4a00d65738035899a03da017c087005f25fc017c973005f00bc01a404985620126155843a806b0a4c423402f930a00be4c4802f95b600be043802f80d200be21a802f811600be14a802f854200be564802f95ba00be1b7802f85d600be01a802f959600be024802f864a00be050802f805e0176178805d86be017602e806183b601861bc8061830a01861ea80618e1e018605b813c805f022c017c989005f2b6c017cac9005f2b74017c2eb005f0dbc017c435005f0124017c0a1005f00bc030c0b700c3018404ac11703b501861fd806194ee27ca017c989005f2b6c017cac9005f2b74017c2eb005f2614017c36f005f10d4017c049005f0c94017c02f00c30614030c18f00c30174030c3fb00c329dc4f9405d86ae017609f84a880930184024c05d0e1d00d64c4803595b600d614a8035959200d6150803595ba00d64b9803592fe00d604380358dd200d60bd8035854200d656e803586de00d614a8035959200d61758035811600d656f8035818200d601a8049852601265698049900601261fd804983b601261ab80498166012620e804980920c6a043c47f15a901a60348087823a021e07d808795ca021e3768087886a021e56f8087812a021e0da80878daa021e0d9808789fe021e1c88087810e06de3d781b788de06de56a81b785a606de1918210836702540d9c1b5036706cc0dbc6f1036f03ec0dbcae5036f01a40dbcad1036f2b7c0dbc6ed036f1bd40dbc6f9036f13340dbcae7036f2ab40dbc1ad036f06dc126c6ad049b057c126c103049b1ec4126c25b049b0a4c126ca690fb106de37881b7834a02520d6c19f15a9025607d809595ca025608e809580d20256568809595be025612680958dda025621a8095914602560438095848602561c88095899a025613f8ae6810f2b44043cae5010f29dc043ca79010f1c04043caad010f145c043cad5010f2b9c043c0b1010f1334043c4ff010f0ea4043c467010f021c04ac211012b19f404ac1ad021d021e5688087955a021e5738087899a021e3d780878842021e012808680fb350c03ec34300fb1d2403ec80300fb3a4c03ec28900fb375426e406981f601a6572806980d201f60db807d959601f637c807d849a01f608e807d8da201f6451807d8de201f6376807d8dea01f604a807d877201f656d807d80fa)))) (q (q (ReplayFast.packedGroup 6 0x29f4053c013014f2944053cdd5014f19c4053c2df014f318c053cad1014f24ac053c5e5014f1164053cd05014f346c053cd3b014f0dec053cd9f014f18fc053c66f014f25ec053c0d7014f0084053c38d014f002c053ce59014f199c053c2bb014f2b4c053c299014f2324053cd9b014f18ac053c669014f1884053c193014f3a2c053c249014f3c64053c8c1014f0b54053c6b3014f3e5c053ce93014f3eac053c129014f0314053c2cf014f029c054c3f901530824054c0bf01530c5c054c00d0153023c054c1cb0153397c054c28b0153393c054c61f015339a4054c3350151029e56f80a7897e029e53b80a79376029e48380a781a2029e1d780a798c6029e56580a78822029e56e80a78aa6029e01780a795ca029e4da80a783de029e09880a795a2029e49580a794fa029e00980a794a2029e56980a78252029e06280a7859e029e3ad80a785ae029e70680a79b22029e6a180a79a26029e16880a79282029e6d180a79b5a029e32d80a79baa029e33880a785be029e2f280a788b2029e68280a79a36029e69d80a786f6029e6cf80a78c7e029e33780a792f6029e06b80a78042029e1c680a78016029e72c80a78cce029e15d80a78532029e46480a79b36029e31580a78cd2029e31080a78326029e74580a78492029e78c80a79182029e16680a785aa029e35980a79f2e029e74980a79f56029e05380d98f56036605f80d9862e036600680d98396036672f80d99c9e036630f80d99cd2036637f80d988ae036626680d9860a03664938260814f2b7c053c2d7014f0344053c3af014f0b34053c02f014f2b94053c411014f2b74053c553014f12fc053ca77014f26ec053c1ef014f2b2c053c131014f066c053ca7d014f004c053ca51014f2b4c053c129014f1d6c053c249014f1acc053ce0d014f3754053cdad014f3644053cd43014f2b44053c92b014f241c053cd13014f318c053c299014f2324053cd9b014f18ac053c669014f1884053cf19014f3e5c053c0a701b30a3406cc51101b303bc06cc0d9026f057c09bc0b9026f0bb409bc969026f25dc09bc265026f039c09a40a785a2029e4a080a79b46029e32d80a78ce2029e16f80a78042029e1c680a78016029e2f280a788b2029e68280a79a36029e69d80a786f6029e6cf80a78c7e029e33780a792f6029e72c80a78cce029e0c980a781ae029e46080a7936a029e7b680a79376029e74980a795ba029e7d580a78006029e00080a78efa029e0cb80a78516029e39d80a79066029e23580a7866a029e20180a79a5a029e36080a7826e029e15380a78dfe029e73580a681b32b7c06cc4bf01b329dc06cc9bb01b3241c06cc0d101b30ebc06ccc6301b32b2c06cc41101b32b7406cc55301b300bc06ccae501b326d406cc1ef01b304c406ccad101b324ac06cca7d01b3004c06cca5101b32b4c06cc12901b3031406cc2cf01b31d6c06cc2d701b3383406ccd9101b3350c06ccd1301b30b4406cc94101b3368c06ccdad01b3196c06ccdd501b319c406cc2df01b3179406cc45901b3341406ccd1b01b334ec06cc37b01b3367c06cc63f01b319bc06cc97b01b3035c06cc02101b30e3406cc00b01b3396406cc66701b30aec06cc29901b3232406ccd9b01b318ac06cc66901b3188406cc19301b33a2c06cc24901b33c6406cc8c101b30b3406cc2d501b307b406cc1f301b33e5c06ccfab01b30a3406cc92101b3144406cc0ef01b3072c06cc37701b3036409ec529027b14bc09ec3b9027b133409ece5f039903660e580d99c9e036674980d99b2203666a180d985a203664a080d99b46036632d80d98ce2036616f80d9925603662f280d988b2036668280d99a36036669d80d986f603666cf80d98c7e036633780d992f6036606b80d98326036674580d9923a036601080d9871a036600580d99cb2036633380d9918203664da80d99eda03664dd80d987f6036656e80d99f56036606f80d98eda036617780d981ce036606c813d866a04f6742813d86d204f620c813d9e4204f609a813d914604f6433813d854604f60e3813d811604f6235813d86ae04f609b813d85f204f6735813d929604f6740813d91de08aa09aca1d13e104c62078131929220ba08ecad3023b0a5408ec2a3023b1d2c08ec2c5023b083c08ec20b023b05c408ec1310341010602180418cde01064bd8041832601061f580418f16010617a804182b201061658041826e0102068c0d1023b2b2c08ec1bd15bd045e56a829281a300bc068cae501a311bc068cad501a307bc068c4bf01a329dc068ca7d01a3154c068c41101a32b74068cadf01a3034408bc25b022f2b4c08bc6b3022f045c08ecac9023b0a5408ec74b023b1fc408ec2c50241045e4dd811787ca045e47f875a81ef268407bc5ab01ef266c56840b789320f7a017cadf005f06f4017ca77005f26ac017c9bb005f0254017c0b7005f154c017c2d5005f03dc017c351005f00bc08bc917022f1acc2da402f87ca00be017811788a6045e1e18117942e045e1208a4a805f1bec01740f7812a03de56f80f794ee03de56580f781ee045e08b811d812a047656f811d85aa0476565811d816e04762a9811d8d660476113811d805e04761a3811d82c214b208bc095022f2b7c08bc2d5022f2b2c08bca77022f26ac08bc9bb022f02dc08bc553022f230c08bc437022f) (ReplayFast.packedGroup 6 0x6340c7c0cd031f25040c7cda3031f38340c7cad5031f00840c7c20d031f07fc0c7c219031f0a5c0c7cad3031f374c0c7c723031f19cc0c7cd39031f002c0c7c37b031f367c0c7c65f031f19c40c7c2df031f01ac0c7cd35031f23240c7cd9b031f191c0c7c66f031f25ec0c7c6eb031f18840c7c669031f1b1c0c7cdad031f063c0cbcd13042d063e56a818f817e063e21c818f83de063e088818f84a60b720c6cd1b031b34740c6cd13031b068c1674185830a063623f818d95aa0a7a0c2cadf030b067c0c2cad5030b06140c6cad3052506164df81858726048a0bdc2a102f505f6046806e826f1acc09bc761026d05ee0ab82c482f312c4572417383be2332054c76f015302a4195417195b605c622d895c82c3048c6c840858d6602163828085886602160f7808582ca021623f808585ba0216158808587a202165698085860e0216220808582c20216091808482c305940b0c47f02c30f440b0cad302c30b740b0c2b102c305840b8c02f02e30054456416181fe05861948ade810b02140a9c01514f104fe569813f8e4204fe52b89a2827b2ab453d41378e1e04de03485ca826301a4387411d9a720dea089c3750fb503ce50780f38c6e118a06cc55301b307bc45040d195a203463b780d183ee167a054c1230f65029e05f80a7823e142a046c553011b1d841e8406b8cce01ae367806b85fa395a017c06b005f0234017cad1005f2b7c017c0b1005f00bc029408d95be0236042808d8d660236035808d805e0236204808d95a602360b2808d833e0f42042ca77010b2b7c042c06b010b0214046cae7046d021623f808589220216569808582ca021603580858d66021653e80859376021623f8085805e021616e80858ba202161588085895602163d9808584ba0c7a035c47f15a900be56f802f835a00be56f802f897e00be53b802f937600be483802f936a00be53e802f81a200be6c8802f804200be017806b9f2e01ae572806b8aa601ae208806b9d2601ae56e806b9f5601ae16b806b83de01ae359806b9c1a01ae6a1806b9a2601ae1d7806b85a201ae565806b98c601ae4a0806b859a01ae6d1806b826201ae568806b9b5a01ae009806b925601ae32d806b849201ae528806b8bca01ae1c6806b95a601ae6ea806b88b201ae005806b9e3201ae14c806b8ce201ae682806b919201ae16f806b9a3601ae6cd806b9a7601ae315806b86f601ae334806b9b3e01ae310806b8c7e01ae337806b92f601ae06b806b9cb201ae0c9806b8cce01ae03580859592021614a8085883e021609080858e9602161628085800202161a78085841e0216151808582e202160cd8085914602161058085823a02163c980858f2a0216161808589c2021638e80858cb20216146808581de021632b8085943a02160c6808584de021672780858e5e02160e7808582e602164ef8085869602163e980859cf602162668085860a02160b4811280d70b5c035ce0d00d70344035cd9100d72b7c035ca7700d726d4035cd4300d712fc035c9bb00d7241c035c1ef00d7344c035c2d100d72504035cda300d71044035cadd00d7154c035c02f00d72b94035c3af00d72b2c035c13100d736b4035c65b00d729f4035c01300d72944035cdd500d719c4035c2df00d70084035c38d00d7002c035cc6300d72b44035c92b00d71794035c45900d73414035cd1b00d734ec035c37b00d7367c035c63f00d719bc035c97b00d73964035c66700d70cc4035cad300d70a64035c8c900d7366c035c62b00d719a4035c62100d70924035cf1900d72304035c2cd00d70b54035c3fb00d71acc035cf6d00d73eac035c02b00d7029c035c29500d7107c035c12100d70004035c34f00d7066c08e402b959600ae0f6802b83e600ae7cb802b95ca00ae042802b811a00ae1db802b8a5200ae232802b81b600ae3ef802b805601ae22b806b8dfe01ae360806b9ec201ae4a5806b891a01ae25a860e80572b74015c2f700572b94015c3b7005707b4015c1f300571334015c74700570c44015c0990057126c015c48d005715b4015c02b00d701ac2ab40a781a2029e56f80a7875e029e56580a78822029e56e80a794ee029e4da80a7805e029e57280a78eb6029e16b80a79c1a029e6c880a79a86029e25f80a79376029e48380a783de029e68980a785a2029e4a080a79b46029e2a980a78262029e6d680a78cb6029e53e80a78026029e52880a79baa029e33880a785be029e01080a7871a029e00580a798c6029e56880a79256029e2f280a788b2029e68280a79a36029e69d80a786f6029e6cf80a78c7e029e33780a792f6029e72c80a78cce029e56980a78532029e46480a79b36029e31580a78cd2029e31080a79e32029e46080a7859a029e35980a79eda029e7cb80a79f56029e05380a984ba02a647480a98f5a02a61fc80a98ece02a60cd80a98152036606c80f38d8203ce37f80f388ae03ce54780f3899a03ce3e280f3863a218206cc40701b3035c06cc40301b30cfc07940a99ec602a641980a9951202a60da80a990c21f12053c0d1014f2b7c053c3af014f2b2c053c411014f2b74053ca77014f26d4053c02f014f2b94053c75b014f0b5c053ce0d014f3644053cd43014f12fc053c9bb014f241c053c1ef014f344c053c2d1014f2504053cda3014f154c053c131014f36b4053c65b014f)) (q (ReplayFast.packedGroup 6 0x2814006c02f001b01fc006c2bd001b1334006c22f001b39ec006cdd5001b005c006ce93001b098c006c71b001b1164006c20d001b07fc006c219001b350c006c47f001b3834006c479001b003400fc267003f098400fc10b003f01b400fc2b7003f103c00fc1d9003f0a1c00fc941003f34e400fcac9003f017c00fcda3003f0dec00fc673003f367c00fc00b003f197c00fc671003f0b7c00fc06b003f0c8400fc11f003f2b2c00fc01f007305ac01cc01100732b7c01ccf19007301bc01cc4430073069c01cc1990073344c16d401f823e007e565801f817e007e002801f817a007e047801f8222007e1db801f80aa007e026812e801b2b4c006ca4f001b2b9c006c517001b10b4006c2bd001b1464006c07f001b11e4006c229001b018c006c00d003f043c00fc9b1003f01b400fc287003f011c00fc099003f025c00fc09b003f027400fc01f00732814461401f803e00e600b803995ba00e60028039823e00e60908039959600e6564803982ca00e6053803980aa00e65748039810200e601c803f807e019e0188067828a019a006cad3001b293c006cae7001b145c006c42d001b0af4006c479001b095c006ccfb001b01e4006c287001b145c006ca4f001b1464006c047001b0274006c097001b2814006cae7001b2b4c006c42d001b08a4006c40f001b2b24006c063001b263c006cd91001b01fc006ca55001b0c84006c11f001b2b2c006cc63001b037c006c107001b0234006c0a7001b00340c7cadb031f1acc0c7c871031f1e0435240798a2e01e652780798a3201e6502807995ce01e65698079885a01e61148079881e01e66c8807980fe01e652a807980f2063e190818f9592063e031818f931e063e502818f805e063e00a818f95a6063e002818f817e063e08f818f9596063e631818f8eda063e1db818f81be063e083818f811a063e29a818f814e063e006818f874a063e02d818f95b6063e3c0818f8d661c12083c47f020f3834083cd43020f2814083c02f020f0054083cdd5020f2b4c083c20d020f07fc083c219020f098c083c16b020f2b7c083cf19020f0044083c1d7020f1cb4083c10700dd061623f818593522b520bec1bd15bd05ee14a815680df3eac037401795be005e00b817b833e2b52037cabf00df2aec037caad084d005e35980178542005e56f8017800a005e23f801782fa005e57280178322005e4df801780de005e569801782f6005e0ab8017831e005e565801782ca005e564801785ba005e0c280178562005e5738017892e005e3a1801782ea005e55980178e32005e3cd801680df01bc14b41918d6606461508191937e06462a9874082fb1acc0bec2a102fb06840bec55302fb1d040bec1a102fb154c0becadf02fb06f40becacb02fb05940bec19102fb1acc0bec2a102fb00140bec9bd02fb26b40bec1ef02fb286c0bec17d0347181c0d1cad30347016c0d1c1570347102c0d1c0a7034702fc0d1c97303470edc46e41a18322068603781a18d66068656f81a18406068610681a183fe06860c281a1852e068602981a195ce068656981a18562068607781a19566068607c81a194be068643181a1887606863de81a19462068651981a1937a068644881a1910a1f120c8c06f03230a840c8cadf032308340c8c005032307fc0c8c191034306840d1c18503470a5c0d1cae703472b4c0d1c0ef034705ec0d1c15703472b2c0d1c1650347014c0d1c4730345068615081a1937e14820c8c2a103232b7c0c8c9bf03232ab40c8c52103232b9c0c2cadf030b0abc029406f95be01be03781859f5606164df81858f0606167cb8185830a06465568191957e0e6a0c2cadf030b26fc0c2c783030b3e5c0c2cae5030b3eac0c2c06f030b06440c2c02f030b06d40c2cae7030b0e6c0c2ca05030b13340c2c49d00a5055e07c82c480df2b7c037c20d00df01bc0abc1cd02af0a940abcad302af03e40abc2af02af2b9c0abca5f02af07fc0abc0ef02af1ef40abc87502af06140abc88b02af22240abc88d02af071c0abcab302af0ac40abc1b702af00140abc17502af1f5c0abc2c502af06ec0abc16502af055c0d0c931034302fc0d0cacb034306840e7c881039f04440e7cadb039f016c0e7c7810f19073623f8ad4838f01bc0e3c1c7039b0a940e6c47f15a9071e0e381cd88fe2b5200bc017039b2b6c070c05901c31b843fd401795ca005e0708017802e15420e3cad3038f01bc0e3c2af038f2b9c0e3ca5f038f0ac40e3c9bf038f2a0c0e3c423038f2b4c0e3c0f9038f1e6c21f41b7937e06de03781b788fe06de56a81b7855e06de3ac81b795ce06de1808ade836b0c0c0dac91f036b246c56941b393e600ba037cadf00df014c037c55300dd05ee07c817a834702f40d0c2510a71063e07c818f853a063e09082c4830b06140c7c47f15a906160c2818f8462063e119818f8542063e0c781a1937e06862c681a194f2068624f81a195b6068650281a195ca068621881a189fe068626681a195ce06861808ade831f06140c7c0f9031f2b4c14b4185854206166a181859d2206163fe818595be061678c8185830a063e6c8818f858a063e0b2818f82ae063e0cf818f831e066e56a819b8542066e4df819b8a42066e16e819b855e066e2bc8752831f2b2c0c7c92b031f098c0c7cc63031f03140c7c71b031f11640c7c2b3031f) (q (ReplayFast.packedGroup 6 0x254015c2d700573834015c55300573754015c01700570834015c1ff00570864015c26300570014015cadf00573c64015c297005707b4015c6b3005707cc015c1ef0057344c015cd43005700ac01cc01500732ab401cc06f0073175401cc3d700732b9c01ccac90073133401cc6ef0073144c01cc74700731ccc01cc391007310a401cc49b0073125401cc83b00732b6c01cc2e90073147401cc01d00730f2401cc0ed00b900ae569802b852e00ae500802b800e00ae53d802b935600ae015803995ce00e60098039899a00e61c885b480573754015c16100570084015c26300571c6c015c4590057344c015c2ff00572504015cda3005719cc015c00b00572b4c015ca0100570a5c015c007005729ec015c9ab0057241c015cd050057346c015cd3b005704ac015cd9f0057197c015c67100570b7c015c06b00572b7c015c85500573eac015cf19005727cc015cf9700572814015c2a50057005c015ce9300572b74015c20d005707fc015c219005703bc015c20f00570ab4015c1bd005709c4015c26b00572b2c015cc63005734ac015c92b00570544015c04300570a64015c0c500572b6c015ce5f005719bc015c8c900570b3c015c1970057250c015c97b0057366c015c5f3005719a4015cdad0057035c015c35900571884015c2bb00570d94015c19300573954015c37100573a2c015c1dd0057288c015c01f005739ec015ce79005721fc015c32f00570cec015c5cd00570984015c3cd00571334015c1c100570534015c4570057078c015c0510dfd009e04a8027807e0a5a012c9b5004b2aac5414023812a008e5698023800e008e011802593e6009601f829680472b7c011c09500470b5c011ce0d00473754011c26300471c6c011c459004707bc011cd1300470bfc011cd4300472504011c47500472b4c011c023004b045c012cd91004b368c012c673004b002c012c553004b07ac012c3d7004b26ac012c907004b3414012cd1b004b34ec012c12b004b367c012c65f004b19c4012c2df004b01ac012c007004b0484012c295004b0a5c012c03f004b3eac012c015004b2364012c2c5004b08c4012c22d004b0c3c012c1ff004b080c012c14f004b1acc012c74b004b0fec012c025004f3db4013c417004f0ab4013cacb004f318c013c92b004f0544013c299004f2b6c013c8c9004f250c013c591004f366c013cdad004f191c013c62b004f19bc013c669004f25ec013c621004f009c015c4150057070c015c29100571e04015c70b00571cfc015c15b005709ec3df4027812a009e56580278312009e15280278eaa009e0b28027802e009e106802783fe009e10c8027800a009e29b80279e32009e01580278eda009e14580278222009e1048027804e02aa011cad30047001c011c02500470254011c1ef00471acc011c2a50047154c011c01700472b74011c1ff00470834011cac900472b7c011c039004700fc011ca0500472804011c75500472ab4011c13d004703bc011c3fb004726ac011c165004706f4011cacb00471d6c011c1890047250c011c023008f3c640234023800a008e56580238a6e008e00b802395ba008e06d80238a52008e08880238482008e1db80238f8a008e145802386ee008e1048023825a008e13080238156008e1e68023899a008e2758023804601362bd804d895201362388850808f2b24023cad3008f001c023c025008f3db4023cf97008f098c023c71b008f1164023c095008f07bc023cd13008f0bfc023cd43008f2504023c475008f07cc023c6b3008f07b4023c2d7008f3834023c2a5008f154c023cdd5008f005c023ce93008f2b74023c20d008f07fc023c219008f0014023c039008f3eac023c03f008f2814023c161008f2804023c755008f368c023c13d008f19cc023c3fb008f26ac023c00b008f241c023cd05008f346c023cd3b008f04ac023cd9f008f197c023c165008f06f4023c671008f2b2c023cc63008f0b7c023c92b008f1d6c023c189008f0a64023c06b008f250c023c537008f2324023cdad008f366c023c63f008f18ac023c66f008f19a4023c97b008f1884023c0d7008f064c023c449008f00ac023c76d008f0a2c023c111008f0564023c04d008f06e4023c919008f0d64023c21d003d00fe0a9802e8073025401ccad3052d009604a8025936a00962498025885a0096555802594f60a5a00fce8b003f247400fce87003f0da400fc419003f3c8400fce81003f0c1400fc8ef003f115c00fc6bf003f051c37f400795a6001e003801f852e007e23f8ad4800f001c00fc1ad15bd001e5698007949e001e57380078a2e001e003801f885a007e15e801f899a007e56f801f801a007e56f801f891a014a006c0ff001b13fc006cabb005d001e56980078452001e006800795be001e00280078a2e001e527800795ce001e2668007857a001e5028007805e001e00a8007896a001e08d8007803e001e048800794aa001e0b280079586001e0038025802a009600b802595ba0096002802587a2009604680258d6600960f7802587ae00965648025875e009656580258a6e00961f88024803f0a2c00fc41b003f2b7c00fc72d0a45003628b800d949e0036573800d95a6003615e800d899a0036006801f840e05ba006c517001b293c006cae7001b1464006cad3001b10b4006c229001b3644006c021001b) (ReplayFast.packedGroup 6 0xae266802b8a9e00ae1db802b874200ae4a1802b8e1600ae186839e804f2964013c03f004f27cc013cae5004f07fc013c203004f1cd4042401b833e2b52009c1ff0027080c009c20d0027009c009c01300370a9400dc2b101d5004e01380138026006e0f7805280271acc009c017002700ac009c00700272964009c02f002727cc009cae50027009c009c3a100270014009c0f9002706f4009c03d00272b24009cacb00272814009c18900270114009c3030027244c009c013003714dc00dc039003718a400dc2e700371e0400dc74b0037255c00dc3b700371ddc00dc20f00370fbc00dc76d00370a2c00dc7d900371a9c00dc209003709cc00dc01b01550116565804580b601163ba80458a76159a01cc3a100731acc382401393e6004e57280139376004e5738013802600e615780398a9e00e61d0890080572b0c015caad00572b54015cae700570054015c2af0057061416e40178d66005e0038017807a005e564801781f2005e0de80179596005e00b802b95ba00ae002802b805600e6572803981ca00e62948039876200e61db80398a6e00e61458039822200e63ba803980ae00e609b803995aa00e6022803980720126024804d94b201363eb804d8976013600a8184809300e4024c02b00932b94024c007009306f4024cacb009300f4024cac900930014024c01700932b74024c0e5009314a4024c3b100930edc024c28b00931dd4024c71900931c84024c78100932ab4024c007009300f4024cac9009306f4024cacb00930014024c01700932b74024c0e5009314a4024c3b1009314dc024c1110093015c024c13700932b54024c6b300932b9c024c2af00930e843824039800e00e607c8039837a00e65658039805600e65728039807a00e65648039800a00e600b803995ba00e607280398a5200e61d88039876e00e614580398eea00e629b8039822200e602b8039826e00e656a8039808a00e6120803983fe00e61018039841a00e601c80498ec601261d08049855e0126158804995ce01260ba804990c6012652f804992ae01261e780498eee01261a78049879a01263eb8049841e012612f80498e42012620080498f020126371893c8073001c01cc0f9007306f401ccacb007300ac01ccae5007300f401ccac90073001401cc01700732b7401cc0e5007314a401cc3b100730edc01cc28b00731dd401cc5370073044401cc057007304dc01cc04500731acc01cc03900932604024c9750093200c024ca5900932604024c9750093102c024c7d900931ddc451404595aa0a5a01cc007007306f401ccacb007300ac01ccae5007300f401ccac90073001401cc01700732b7401cc0e5007314a401cc3b1007314dc01cc11100731acc352402b837a00ae565802b805600e601c829e807b04840bd403982ca00e60ff8039841a00e601e803995ce00e656f803981de00e6003803994be00e607c80398f7a00e60be80398d6600e601580398072011623f8045800a01160228049848201263e28049841e01260f2804980a201264a2804982ae0126024804d852a013616e804d87420136564804d8b0a013614b804d809a015605780558876015620e8055903a015656d805586aa01564c4805591fe01560aa89e680a307fc028c20d00a32b9c028cadf00a303bc028c03900a30904028c7c500a305f4028c00700a3297c028c02b00a3005c028cadd00a30014028c20300a302fc028c12100a32b24028c29700a3014402ac0af00ab0c6c02ac41d00ab039402acadb00ab213402ac2e100ab262402ac42500ab1e6c29640518482014602c80518b0a014656d80518aa601461d080518b82014605180518092014627a884c808b00f4022cae7008b05f4022cadf008b00e4022c017008b2b74022c005008b07fc022c20d008b0114028c0bf00a30484028c0a700a302f4028cac900a30164028c76d00a3021c028cadb00a30f6c028c2f700a323c4028c1b1072d01160ff8045841a0116573804581de0116003804594be01160158045800a01164a2804582ae01160248045852a01161d08045959201162c28566807b00f4022404d83de0b72022c02b008b0abc022c6b3008b00e4022c007008b005c022cadd008b0014022cadf008b06f4022c157008b05b4022c053008b02fc022c121008b0e84022cac9008b0a04022c74b008b1614022c719008b029c022c0af008b09a4022c31b008b0f8c022c41d008b0394022cadb008b1f44022c86b008b09e405c403d852a00f6564803d80a200f62c2803d95be00f60de803d811600f6026803d805600f6157803d8d6600f601c803d802e00f656e803d800a00f60af803d809e00f60b2803d80a600f61a7803d815e00f62b3803d883a00f626c803d848200f656d803d87b600f6061803d85ee00f6244803d931200f618d803d88b600f61ee803d8a3a00f61a9803d8a8600f6022803d80f600f601e805580ea1732028cadf00a300ac028c2af00a3154c029404d800e01364f98936808f0f6c0ca403995762b7a015c47f15a9001e003802b88fe2b52003cad3000f0a5c003c00700572b94015c9f3005700bc015cabb15bd001e5698007800e00ae015803988fe00e60b283d080472aac011402b88fe2b52013c1ad15bd008e4da8a7a800f2b4c003c0070047008c013c02700572804015c9f300570584015ca050057))))) (q (q (q (ReplayFast.packedGroup 6 0x314000c2b300030334000c12300031acc000c08100032b44000c07b000334ec000c9650003368c000c021000336b4000c65b00030e34000c00b000327cc000cacb00032814000c18900030544000ce5f00032b6c000c8c100033c64000c0a300030594000c003000320cc000cae500032ab4000c00100a30a54028c2a100a3040c028cac900a32b74028ce9300a30184028cad300a3374c028c72300a31de4028c3d900a32944028c67100a31094028c29b00a31f64028cd9f00a30144053c2df014f0cf4053c6cb014f1cec053c63f014f2084053ce57014f0b3c053c309014f350c053c66f014f07bc053ce71014f14ac053c6c7014f25ec053cd13014f0aec053c143014f1884053c5f3014f064c053ce4f014f0d64053ce8b014f39a4053c365014f2474053ce87014f0dc4053c369014f18d4053c729014f0ad4053c8ef014f1bf4053c6bf014f3c7c053c0a701570a2c055c335015719d4055c5d701573c74055c45501570b94055c6a101571a8c055c00f0157115c055c2e301571334055c49d1ed9029e1db819480c301b4030c47f00c3019c030c16100c334ec030c96500c3368c030c02100c336b4030c65b00c30e34030c00b00c32b44030cadf00c306f4030cacb00c30594030c3d100c307cc030c1ed00c307bc030cd4300c3344c030c061014f39ec053ce79014f0cd4053c32f014f0cec053c28b014f14dc053c5cd014f0edc0864081840205da030c06700c301b4030c08900c30584030cd3b00c30dec030cd9f00c32b7c030caad00c306f4030cc6300c32b2c030c8c100c33c64030ca0500c336b4030c29700c30204030c63f00c33eac030c1e100c30b7c030c33d00c3189c030c85700c301ac030c2cf00c30a64030ce5700c31b64030c61900c30184053ce71014f18c4053cd9b014f25ec053c62b014f394c053c53d014f39b4053c621014f393c053ce69014f007c053c4e9014f26d43c240018d66000609c80018002013a051c06701470594051c08d01470e84051cad301470ac4051ca5100a1027635987b0813726240b8409980da221a04bc139035d0256470809591d6025618b81ae8123013c048c15f0e81004e5598013801a004e00988c280d3019c034c0690171023e21e8ae480f3054403c40899f2a02260068f96810f0fac201408582ca02160af808587421d02040c9410103368c040c65b010319c4040c38b01033754040c63f01031c8c040c11d1b3d00a603680298bbe00a66d180298cb600a6338802985be00a616880299a7200a61bd80299b3e00a631f80298cde00a64bd802981ae00a601080298cc600a6005802980d600a61b3802988b200a668280299a3600a669a8029919200a66cd80298c5600a633480298c4200a60c980299caa00a60ce8029944600a60e5802986e200a60d4802880ff2b4c03fc819088901ee159818c80f306f45654075957606ca036c47f1c19019e23f8ad480c70974031c1390431017e05b82b880bb2b4c02eca1100bb283c02ecad100bb001402ec0f300bb0a3402ec31700bb1b1426a405b955206ca02cc0bf00b3047c088405595a601565738055942601565288050804f00340134051840a02b2026c38b05bd01261ad8704801b059400640458aa601160f78045937601164d585b480331c3400cc6dd10050036006801988de006656a8019803201160d9829e80332aec56f400d95be003655d800d801a00665698019836600aa006c049001b11fc006cad5001b0114006c00d00332b7c00cc11f003304e400cc25d0033048400cc0a7003302f400ccacb00332b2400cc5850033016400cc08d00331d7400cc76300330e8400ccadb0033013400cc01900a324dc028c5dd00a32b9c028cad100a3283c028c0050519013656f804d91e20136158804d84ba0136516804d93f201363cd804d809a01464588051860e0342026c2b1009b047c026cacb009b0974026c139009b0014026c0e7009b0abc026c317009b2b9c026c0ef009b04d4026c7a3009b102c089404993e60c82022cabb15bd00661c080199592006608f8019814e006656580198b0a006649b8019920a0e82006cadf001b2aec006c049001b0904006c4ed001b13cc006c4f5001b047c006cacb001b0edc006c3b9001b2b6c006c00d00332b4400cc6b3003327cc202400d88fe003656a800d823e0036565800d8d660036090800d9592003612e800d8272003605f800d95be00360068019800a00660228019862e00662a98019817200661af80198dd2006607d80198222006622f801981ce00663b68019809a006657380198196006600c8051855e0146283805186861c0a026cadf009b2484026c0ef009b283c026c85f0f450126359893a808b0014022cad5008b2b7c022c2dd008b1694022c2af008b2484573403d93d222f201cc9ff007320f43b3402b852e00ae23f8ad4804f0224572401b9256006e0748ad0802704e4009c317002723ac32a400582ca0012003ca59007d001656f8005800e00160028013837a004e01e80139592004e00b801380262b6a00bc0e11595004e3598013800e004e0de80139596004e01e80139592004e0028013802e004e52c80138026006e38c801b8e42006e3c0801b8036009e01f8027940a009e4f980279402009e57280278312009e0228027804e00ae09e802b95ce00ae3a3802b855e) (ReplayFast.packedGroup 6 0x2c014c67100530b7c014c06b005310d4014c0270053280c014c12300531acc014c08100530864014c9490053174c014c36d005323fc014c34300532284014c009005326ac014ce93005320ec014c74900530074014c28900530a14014ce7b005329ec014c06f005300a4028c2db00a31214028cc7d00a304043d8404f823e0272013c02b004f2b4c013c47f004f019c013c165004f0144013cadb004f1acc013c123004f013c013c23d004f25d4013c049004f2b9c013c061004f009c02fcad100bf017c03dc6dd00f71ec403dc2dd00f7097403dca6b07e5009e23f802780ce009e573802780a2009e56d802792ea009e11d8027847a009e4f9802795ca009e3598027940a009e013807b855e01ee3a3807b85ba01ee1d0807b8ad601ee413807b8a0e01ee565807b88da01ee0c4807b876e01ee0c3870a80c3019c030c47f00c327cc030cae500c31dbc030c0bb00c32b44030c6e500c30abc030c0b905b9013e033804f82ca013e4f9804f95ca013e359804f940a013e0278061869e01863bb80618ede0186024806185220186568806195ce01860048061855e018626680618742018627f8061872201862148530809f013c030ca6b12c5013e033804f82ca013e359804f8562013e1d0804f885e013e0af804e80bf019c02fc0d900bf057c054405193e60146502805180f22b7a024cadf00030124000c00100a327cc028ca0300a3014402fc05f00c32814030c1bf00c31acc030cae500c3083c030c1bd00c32b2c030c15100c313f4030c2e700c32b6c030c3cd00c3018403dcad100f716d403dc70500f7276403dc27d00f70a0c03dc9d700f7161c247406180ce01860de8061959601861078061855a01860b280618d6601860778061955a01860028061881a018614680618a220186029806188fa018656e806180c201ee451807b84ea01ee09a807b8e1601ee073809e80c3019c030c6b300c301fc030c08500c31484030c3d700c309d4030c9df00c32774030c31300c32b24030c1c90e150126000804993e60126501804980a2012602f8049940a01260df80498d6601260778049955a0126572804982ca01260de8049959601260a8804989fa0126173804995b601261e6804980c2012614680498a220126024807b95a201ee3a3807b8af601ee534807b94d601ee1eb807b83c201ee564807b826a01ee07385288093048c024c5b50093012403dca4d00f709645534061824601860028061949e01865688061954e018612c804880bf019c02fc55300bf280c02fc9f300bf281402fc16500bf13f402fc05300bf023402fc3cd00bf151402fc2b100a90146033805180a2017e4f9805f8002017e501805f81de017e556805f95ca017e120805f8f8a017e0b2805f837a017e1bb805f9596017e239805f95ba017e02f80618aa601860468061874201864ce806195a60186158806194a201861938061894a0186428854880bf27cc02fc00100bf280c02fc24100bf2ab402fca0500bf06f402fcacb00bf054402fcadb00bf255c02fcae500bf03bc02fc47300bf2b7402fc7c500bf083c02fc2ad00bf014402fc6b300bf017c030c4e700c3018403dc07f00f725d403d407f852201fe141874880f711fc03dc06700f7059403dc6b300f709d403dc9df00f701ec03fc32700ff0f5c03fc74100ff2b4c03fcac900ff0c4c03fc15f00ff0f4403fc1c900ff07bc385407b80ce01ee1bb807b8d6601ee1be807b894a01ee385807b82ce1482030c06700c30ddc030c3fb00c326ac030c8a300c31294030c78100c309d41f6405f80ce017e4f9805f8002017e501805f940a017e120805f955a017e0de805f9596017e0a8805f95b6017e077805f8f8a017e028805f8d66017e572805f80be01861fd8061935601865348061914601861be80618f0201864a1806195a201860028061851a018650e8061826a018642780618af60186073806185920186186844a80bf27cc02fcaad00bf06f402fcacb00bf281402fc15100bf2b6c02fc6b300bf017c030c97500c31e04030c1e105b1017e23f805f80ce017e4f9805f95ca017e120805f8002017e556805f9406017e0de805f9596017e1d8805f876e017e203805f8e36017e22c805f98c6017e00d805f818a017e159805f819a017e502805f82a2017e56d805f92ae017e077805f88e6017e749805f95ba017e72f805f8f8a017e1bb805f841e017e156805f82ca017e359805f80be01861e8806187ae0186564806180f601860f7806183c2018610d80619a26018611d8061851a018668d80619286018650e8061826a0186427806195a20186030807f967a01fe073807f859201fe10485f880f7019c14b405f80ce017e56e805f95b6017e0b2805f8d66017e569805f8612017e193805f80f6017e410805f903a017e295805f8a42017e2ea805f830a017e1aa805f8a82017e2b1805f8b0e017a03dcad300f7294403dcaa700f701ec03fcad100ff001403fc28d00ff2874401407b944201fa028c9f300a30004028ca0300a32ab4028cae500a313a4028c9b500a31d94028c05100f72b9403dca0500f71f5403dc2e700f710c443740518482014607780518f8a01460de81268003019c000c06d00030224000c16100030804000c205000306a4000c71b00031164000c20d000303dc000cadf000306f4000cc630003)) (q (ReplayFast.packedGroup 6 0x24540c8c83f07ed044e0aa8113825e044e1e6811395a6044e02b811380e6044e127811395a2044e3b781138dbe1f22088c07902232b7c088c0cf02232b6c088c0bf022313fc088c3cd022307ec088c0ff02232b4c088cabf02231d94088c9b502232154088c06702231144088c8af02231e14088c7c502230594088c20f02230ab4088c1d50223014c088c3830223044c088c1e9022304bc088cac902232b44088c0c10223015c088c07302231dbc088c11103231b7c0c8c7db03231f340c8c61b0801063e235818f8ac20d320c3c29507ed033e0be80ce810f01fc043c53d010f0514043418589ca0b120bfc2a102ff139421f417d837a2b7a0bdc2ff02f721cc2f04177837a2b7a076c55301db16640764175819605d607c826082e7374c08b4171852a05c6361874a82db23d456e4067886a019e4c38067857e2b6a01fc03f00cd022623f819a80db019c036c47f07a1001e0038066808301b4020401f8112007a0b5c03f00cd0236046806682cf019c14b4035806a019a0adc47f0921055e03681aa82ab11fc16e407380e6019a058c0b100cd04ee036813a829701b40a5415380da074a0a7c06d02fd051e044839a828b01b4310414380da187a09fc06d089904f625d8066826f1c5c0334015802a019a098c16d00cd04be1588066825b07bc033412b9126019a093c75900cd047604486fe823701b4165411780da0dc2089c75300cd043e2d38066821b1484033410b88fe1f72083c2a900cd040e0f98066820307b403340ff8526019a07dcb3d00cd03e6157806681ef11fc16e40f383de019a076c1310e0903a650a80e081cb019c14b400d801a14b2070c00d0f21037e006841281b712dc57240d989922b92068c4cb15c903361d88ae48197133457240bf88662b9205ec4af15c902ee1db8ae481730ee457240b588522b92057c4d115c902b614a8246815708040bb40a58c7a0292007c089001f1a8400740a781120ffa052c0891085002e036800b871a002a051c06d014719cc005400f8112003e171800e813f179422c409d8e361162026c06d00990206036893280ff01b451d407d80da263203dcabf005d01e614f806680d31d5c034c56d00d302d42ab406188fe0186036806180c6018672f806195b601862c7806185a2018669d806192ca01866a1806186f601866d2806188ea018632d8061871a018600580618d66018656f80619e32018611d806190ce018669a8061919201866d080618c7e01861c5806185be01860358061892201866c8806180a2018603680619356018611d80618e92018603e8061850a01860378a7a808b11fc022c067008b01b4022c6b3008b02a4022cad3008b0aa4022c165008b0ab4022c053008b19e4022c7dd008b0234022c0b9008b01a4022c04500c33644030c0d300c32284030c94900c31d24030c6dd00c31b5c030c6db00c3367c030c31300c30a14030c61100c318fc030ca7b00c301f4037404f8d66013e0af80c680531acc202401b8112006e23f801b80ce006e569801b95a2006e3b7801b95ce006e4f9801b95ca006e091801b8b62006e502801b804e006e027801b9f56006e565801b8dfe006e014801b83de006e0df801b8866006e00d806189fe01864898061879a01861f280618e2e01860b682dc805301b4014c9f300532814014c12300532b4c014cad100531dbc014c04f00532b2c014c1510053397c014cadb00531acc014c08100530864014cc6300530f84014c71b00531164014c58f00533414014cdd300530584014c021005336ac014c6630053002c014c2b700531c8c014c77f0053368c014c65b005319c4014c2df005301ac014cd390053344c014cd1b00530f64014cd9f005318fc014c66f005325ec014c0d700530aec014c02900c303e4030c30b00c304fc030c71900c3350c0e9402980da00a6569802987c200a638d802988b200a656880298b1e00a668280299a3600a66d580299ba600a607b8029865a00a60628029839600a6167802982e615d200dc089003701b400dcdd30037058400dc021003736ac00dc6630037002c00dcad300370f8400dc71b0037116400dcabf0037163c00dcd050037048c00dc3bb00370adc00dcf1900372b9c00dca0300372e1c00dcae50037111c00dc3b7003715f400dc01b00532814014c1510053023c014ca71005301bc014ca0100533eac014c5b100531bfc014ca6f00531c8c014c6b300530d04014c77f005334e4014cc630053368c014c0c50053196c014c3cb005319c4014c3d900530b7c014cd9f005301ac014c63f005319bc014c97b0053035c014c2bb0053350c014c02900c31b1c030c15900c31884030c69b00c3060402fc2a1112d0146033805182ca0232014c089005301b4014c2bb005316c4014c6ff00530e14014c8c90053366c014c62b005319a4014c62100533954014c18100530294014c86700530dc4014c3bf096500664f9801995ca00663598019886a00662198019805200666ea801980a200664a4801993560062028cadf00a3154c029402993e600a65728029885200a61748029940a00a656f802980f200a672f80299e3200a601480518aa6014a014c06d00530584014cd430053177c014cda300530084014c58f005327cc014cae5005310cc014cd1300530b44014cd3900530dec014cd9f0053197c014c38d0053) (q (ReplayFast.packedGroup 6 0xc6148803186ba00c66ce8031878e00c63348031828a00c60c08031925a3c22003c065000f2b2c003c123000f01e4003c037000f0114003cadb000f2b7c003c109000f2b24003c0c1000f03fc003cdd3000f350c003cad3000f1c8c003c5df000f11d4003c035000f344c003c3e1000f0274003c2ff000f34e4003c37b000f3694003c0a3000f05ac003ca57000f0244003c0ad000f241c003cd05000f346c003cd35000f2324003cda1000f197c003c081000f01ac003c8e9000f3c64003c517000f01cc003cae7000f0104003c0070063088c018c21300630974018cad1006320d4018c76700630614018c0cb006303e4018cadd006302dc018c08b006319f4018c323006305bc018c0710061010603c804182460106017804195be01060378041806e0106022804195b60106084804180f6010607f80419ba6010656980418e4601066a18041806a0106689804180ca01066318041959601061f0804182d6010652b8041812201060568041920e0106021804180fa010604e80419a0a010668d80419e32010672f8041858601060ff80419f56010603980418b62010608e804195ce01063638041828a0106020805f80be02c606680b08083010c020c07d0083177c020c09d00830bfc020cd3900830dec020cda500833414020cd1b008334d4020c8c900833684020c65f00830204020c0d70083064c020ce8b008311d4020c0a3008301ac020c2bb00830324020c1590083052c020c13b00830104068c1dd04a902c603c80b1824602c601780b195be02c603780b180f602c607f80b19ba602c656980b18e4602c66a180b1806a02c668980b180ca02c663180b1959602c61f080b182d602c652b80b1806e02c602280b195b602c604880b1815a02c648380b1808602c603e80b19e3202c616180b19f5602c603980b18b6202c608e80b195ce02c605880d181a2017a003c1fd000d017e3c5805f9ba6017e6a1805f95a6017e391805f8bbe017e23a805f87c2017e04e805f85fe017e69c805f86f6017e6d2805f8146017e483805f9a0a017e68d805f9a6a017e464805f9b42017e32f805f8102017e035805f8d8e017e0a9805f828a017e11e805f8d52017e02f869a816313f411440ad930202b635b842a812301e4048c015012300bc091404580f201160328045959601160228091802a02460178091940a0542022c037008b03fc022cad3008b01e4022c065008b2b2c022c04501232814048c22501230884048c16b012302b4048c185012302c4048c12515910116032804582a22b2a01bc079006f00dc022c02f024500de00a8037808a00de04880378d6600de039803795ce00de568803781f200de0328037959600de0658037866600de3a08037811600de1098037845200de01b80dd84c2037607e8746806f01cc01bcae7006f2b4401bc0f9006f019401bcacb006f032c01bc8b7006f19f401bc95b006f2b2401bc0c1006f088c01bc213006f00dc06ec4d901bb0c8c06ec0710291024600a8091808a024607f809195a6024635980918ede024206dc09d01b7163c06dcd0501b7346c06dcd3501b7232406dcd9b01b718ac06dc45d01b703746d540b180ca02c656580b1817202c60b28786808b0194022cacb008b0114058c1510451011678c804580f2011656f80459f56011603980458b62011608e804595ce011607f8045806a0116032804598c60116565804582ca011672f804595b601163ae80458ec601162a98045957e011603780459ba601166a1804595a6011639180458bbe011623a80459a2601161f08045813a011617f80459a7201161bd80459b4a011605180458742011609e804581f2011656880459b5601162c780458cb6011602180459a0a0116040804580fa011668d804580d6011606b8045857601161078045925a01167848045816201160038045827e0116363804591ae01160a2804581d601162ba80458e3e173a003ce5f000f2b6c003cd43000f1c8c003cd13000f0f84003c09d000f0bfc003cd39000f0dec003c161000f0114003c007062d02c604e80b19a0a02c668d80b19a6a02c646480b18bbe02c623a80b185fe02c669c80b186f602c66d280b1814602c632d80b1810202c603580b181ae02c615d80b19cbe02c656d80b1839602c630e80b18aea02c606280b1828a02c6167816280e701e4039c12300e700bc039cb8b02d501960de8ade806b00d4032cacb00cb06f456f403595be00d601a806582f201965028065817e019606d8065844a0196110806580e6019656d806582fa019603280b181720e72039c02f00e70054039c16b00e701ec039c0f300e72ab4039cae700e7056c039cad300e70444039cac900e7015c039c0730163044c058cadd01630a84058c17f01632564058c7eb016322ac058c16d01631f9c058c3b30163014c058c837016302c418f41138902044e03883728223001c088c02f02230054088c16b022303cc088c6b502230a54088c10902230e0c088c3f702231d0c088c6f302231f9c088c7eb0223014c088c0b1028100d60798035819e00d605f803583f600d627f8035822200d60b2803581fe00d60aa8035806a044e0898ac8806b2b6c01acadf006b03fc01acad3006b071401ac295006b164401ac5bb006b14fc01acae7006b2ab401ac3d3006b1f1401ac03503231e340c8c90f0323) (ReplayFast.packedGroup 6 0x314007c2b3001f05ec007c045001f34ec007c3d9001f016c007c63f001f0134007cd35001f2324007c065001f18ac007c07f001f035c007ce8b001f3a1c007c399001f0164007cd13001f2b7c007c0cb001f03e4007cf19001f0a2c007c335001f3a04007c395001f1064007cf21001f003c008c63500230344008c47d002102a608780a9846a03aa008c50700232b24008c0a90023004407fc3e901ff2ab41d140d18e4603466a180d187c2034606880ff822e03fe6e9802a801f0d8c007c675001f003c07ec47d1d2501be037802e81b70a2c06dc03701b7056406dc20901b703440b940a988ee02a656e80a9808e02a61b580a9803a0a2a03bc0f900ef014c56f405f81f2017e56f805f8aa6014a025c6b301f900d60be8aca80272b7c009c013006b02a401acad1006b03e401ac03500970594025c295009703dc025c553009705c4025c3d70097032c025c6bb00970484025c1bd0097083c025c2ad00972b2c025c2c500971fa4025c0dd00972814025c24500970eac025c73300971d1c025c62700972b6c025c24100971644025c1150097229c025403593e601da009c03500272b44009c0f900270594009402d80be00b204bc05f01b5021e02f8086800f001c04b4095800e025207ec0070f51017600388c28043001c02e400b8042002a051c021014503ee02f819681d7017c0ab40ab800e02aa06ec0070f590366003840881a7001c0fc403b80be00ea068c05f03e1033e00380d2819b017c0a740c9800e230a060c05f028502fe003848a817b001c39240b980be1b1a05bc007065502c602f853c815b001c1e240a9800e0eea048c05f06c901ee02f811a80f3001c1d74077800e0dfa039c0070f6101c6003832080cb017c6cd405b80be367a02bc05f1b45004e09680f68013016c004c01300132b24004c0570011004e009806580e20196502806595be019605f806580660196032807395b601ce27f807381e601ce0e280738a7e014a004c013001301c4004ca0500132b7c004c0bf001300cc004c96f00132b44004c4ff00130364004c3cd00132804004c0f300132b24004c07300130744004c1830013002403bc3e500ef04dc0294073802601ce0388073940a01ce56f8073817e01ce019807392de01ce568807389fe01ce1e6807381e601ce36f8073826e014a038c03300e303cc038c07100e7059407b4071820e01c607c807180e22b4a02dc44715bd004e009805b80ea2b7a02ccadf00b3004c02cc05900b7215402dc01300b7016402dc07b00b701cc02dca0500b701d402dc4ff00b700cc02dc96f00b7280402dc0f300b501ce009807380ea02fa02dc16500b70f3402dc05300b701b402dc12f00b704ac02dc59f15a501660198059802601667d58059828e0166079805980b2016e2a2805b82ca03da019c03300b703ec02dcadf00b704b4029403380b600ce56f803395ce00ce0098033955a00ce019802e80b72b9c02dc3cd00b3004c02cc05b00b302fc02cc4ff00b3281402ccadf00ab2ab4017403381e600ce501803395be00ce0198055825e014a009c01300ab280401340398d8a00e635780488027004c01cc0bf007300e402ac52709fd00e6003803981e600e60bb8039959600e6009803980e600e605c803995b600e6015803995a600e6014803995a200e60b2803981ee00e612880398072015656e805588c2015602c8320807303cc01cc17700732b2c01cc165007303dc01cc02b00732b4c01cc013007300a401ccad10073032c01ccae70073208401cc3cd007302fc01cc073007302e401ccadb0073090401ccadf0073049c01cc05500732ab401cc0250073097401cc03900ef01dc1fa4073802601ce29381be8027001c009c9f300270c84009c25d002700ac009cad3002701a4009c02900272b44009c00500270a34009c6b300271ebc009c34f00271c94009cadf002723ac009c07300272b74009c2a10027125c009c3e30027004c03cc0e100f32b9c03cc3cd00f3285403cc0f900f3046403cc32300f318241484073805601ce569807395be01ce079807393e601ce014807395a201ce002807380d201ce4758073813601ce55d800c80e300a45684069800e01a609c83ac808f05dc023cacb008f02f4023c0bb008d00a6003802880cb2814032c9f3019d0086010805f9b22001e0038078808b0f2c022c18d15a1001e003804580ea2b7a020c295008325841c1403795a200de3b68174806b1aec01ac1210151003e78c800f95be003e1c7800f9e3e003e0ae800f8d3a003e053800f801e00d62d8803588aa00d646080358bae3c72016c65f005b368c016c723005900c6526803193562a0a00ec069003b1d5c00ec1050aad001e032800798c6001e5658007806a001e689800780f2001e07f80079f56001e6a1800795a6001e6e9800787c2001e3918007813a001e2ef800785fe001e23a80079a72001e1bd80079b4a001e051800780e6001e57380078b62001e08e8007806e001e022800795b6001e04880078246001e017800782d6001e28b800794ae001e78c8007815a001e48380078086001e68280079a36001e69a80079192001e03e80079b42001e56f80078cbe001e03d80078212001e040800780d6001e06b80078576001e003801d9b5a00766d5801d931e0076065801d81f2007633e801d82de0076160801d803a)))) (q (q (ReplayFast.packedGroup 6 0x2b9c01ac23f006b297401ac049006b059c0b54013801a004e019801395ce004e01480139292004e11f804880230034008cae700232b44008c76f00232064008c6b3002300a4008c0b700230974008ca5100232804008c04900231b44008c719002305040c5400f95be003e161800f801e00460088013801a004e35980138036004e06c801395a2004e0028013851a004e288801395ce004e556801394a2004e40d801395ba004e41880139376004e0188013888e004e2938013815a004e01f80138c4e004e50e8013808e004e0098ac8803b2434412401b9402009a008c06900232804013400f801a003e573800f955a003e223800f8586003e03a800f805e003e05d800f940a003e27e800f928e003e1e6800f801e00465688011800a0046008801b9592006e009801b840a061a009c00d002700cc009c59100271aec009cae700272944009caad00270534009c0ef002704bc009c57b0027014c009c55300271c2c009c275008100461618011801a00465738011955a00460178011940a004603a80118066004622380118176004627e8011801e00465688011800a00461e68011928e0046500801194a2004606180118022004e0a6801381de004e2888013851a004e0978013903e004e40e801380a6004e0b28013837a004e04180138aa6004e294801381ce004e35980138092004e09a8013885e004e38580138da6004e4ab835480230034008c03300232b9c008c13900231de4008c0f5002306f4008c1650023020c008c5290023039c008c2510023178c008c0530023154c008c6b30023227c024400f879a003e006800f95ce003e556800f8266003e077800f8d6602aa006cadf001b0034007c9f3001f00d4007c00f00230044009c6b300272814009c0cb002713fc009c43500271d1c009c0bb002703e4009c15100272b6c009c0090027023c009c01300372b2400dca010037009c00dc16500370e8400dc0f70037022400dc4950037126c00dc48d0037007400dc28b00371dd438240119b560046007801180120046689801187c2004604e801195a200462c780119a0a004668d8011801a0046502801193e6004601a801182a2004656d80118d66004605b80118022006e500801b8036012e030804b80a2250a00dc00d0037280400dcad100371acc00dc0b70037097400dc76f0037003c00dcf1900372b7c00dc01b00970cdc025c7190091004600680119402009a007c00d001f003c008c02700232804006400f95be003e027800f8d66003e3b2800f90aa003e4da800f8e92003e3f58072801b00d4006c00d001f00a4568400d81f20036002800d80d2003656f800d801e0036064800d91d6003618b800d807e003600680118142004609883a0801b2b7c006c00f001b01d4006c005001b01a4006c8eb001b2b74006c011001b154c006c09b001b2aec0064011801e004656f8011800a0046034801191d600460648011862e0046008803f92e603a2008c00f00232b7c008c6b30023004401fc0bf007f2aec5414011817a228a007c079001f00a4007cdad001f350c007c3e1001f0274007c92b001f318c007c0c5001f0acc007c045001f1acc007c05f001f003c008c145002302e4008c10b002300bc008c03f00230054008c7f30e91003e065800f82d2003e025800f801e0046359801182be031a007cadf001f01e4007c029001f36b4007cd43001f1c8c007c5df001f015c007c65b001f0f84007c09d001f24ac007cc63001f0314007c2b3001f05ec007c045001f34ec007c3d9001f016c007c63f001f0134007cf19001f002c007c06b001f34d4007c8c9001f0194007c62b001f01fc007c193001f012c007c063001f0014007c317001f2b6c007c1cb001f397c007c19d001f01bc007ce4f001f39a4007c069001f3954007c05f001f035c007c3a7001f01dc007c00f002311f456e400f889e003e7b6800f9b5a003e6a1800f8e46003e2ef800f80ae003e32d800f87c2003e04e800f9256003e062800f8566003e0bd800f808a003e69d800f87b2003e02d800f8c7e003e026800f9a6a003e464800f80ca003e315800f80fe003e06b800f9d16003e743800f8732003e02c800f9a26003e002800f862e003e0e5800f95be003e288800f858e003e031800f8196003e359800f81f2003e78c800f8026003e564800f808e003e00780118022021634e8085856a021631a808581b6021619a80859d0202161ca808588320216790808582ba021678f80858d7e021647780859d2602160728085944a02160508085854202a2008cadf0023029c008c5b10023083c008c2ad0023057c008c0850023255c008c52700231d2c008c9bb002326e408a400f8026003e564800f808e003e227800f9eda003e6d6800f9a86003e391800f8bbe003e02b800f8cb6003e1f0800f813a003e495800f818a003e159800f82f6003e022800f9a76003e1ec800f80b6003e31f800f809a003e69a800f9192003e032800f8c56003e03f800f81ae003e745800f9d0e003e1cc800f80b2003e689800f9e32003e56f800f801e0046049801181b6004631a8011856a004634e8011814e004655685b0801f004c007cac9001f011c007c6b3001f0d7c007c103001f0404007c44f001f3db4007cdad001f350c007c723001f177c007c057001f196c007c3e1001f0274007c92b001f) (ReplayFast.packedGroup 6 0xab4008c1bd00232b2c008c165002301b4008c08d002300e4008caad002326d4008ca0100230004008c1a50023232c008c313002327cc008ca050023003c008c0f30023019c008cadb00231c2c008c58700231d443c2400d801600364f9800d940a0036500800d804e00367d5800d811e0036083800d801200360a3800d801a004656880118e8e00463aa80118176004628a8011945200da006c00b001b001c006c553001b2804006c9f3001b1acc006cd43001b003c006cadb001b344c006c58f001b02ac006c0ed001b2404006c2d1001b0864006cc63001b08ec006c9ab001b2504006c867001b1d24006cf19001b015c006cd39001b0a24006c0a3001b0dec006ce7b001b016c006c65f001b0204006c06b001b0034008c999002302ec008c1290023025c008c04301310036005800d801e003600c8ada800f001c6ea400b95a6001e0058007800e003656d800d801a00465738011801e0046034801195be00463598011805200465688011800a004614680118022004e5598013812a004e50780de80230034008cae70023001c008cadb0023003c008c055002305f4008cacb00230544293400f82fa003e565800f940a003e4f981508017280c005c25d00e1001e003800b888e2b7a003c165000f0034003c0070017034c005c11f0017033c005cae70017012403c4007801a001e57380078022001e0028007801e001e35980078016001e4f980079312001e003801380ba004e1fe801384ba004e01080e080170034005cae700172944005c0330017004c005c01b00170094005cf6d001700a4005cdad0017344c005c3e100170274005c2ff0017318c005c011001724ac005c0c500170acc005c045001734ec005c3d90017016c005c02d0017003c005cdd300170204005c7230017350c005c03b001703ec005c07f0017035c005c66900170514005c19300173a2c005ce550017115c005cadf00173c64005c8c100172ab4005c81b00172a0c005c03100172b74005ce93001726ec005c90700172474005c2cf00170334005c5f300170d64005c0910017045c005c1dd00173a1c005c00b002f097400bc109002f037400bcac9002f1ddc00bc8a3002f20cc00bc857002f1b0400bc635002f029c00bc69d002f0ad400bc689002f397c00bc335002d002e1f0800b98c6002e008800b9256002e062800b813a002e006800b8066002e689800b85fe002e159800b808a002e69d800b87b2002e02d800b8e46002e6a1800b8076002e07d800b80fe002e007800b9ba6002e334800b828a002e0c9800b8026002e00d800b8052002e6d6800b95ce002e528800b95be002e556800b9506002e4dd800b8062002e483800b859e002e2f9800b86b2002e048800b822e002e0ee800b9d0e002e016800b8102002e06b800b9d16002e40d800b9d26002e48e800b800a002e034800b9182002e78c800b804a002e7b6800b9282002e02b800b80160076035801d85760076359801d88ae0076146801d81de00760e5801d803a008e31a8023825e008e1d080238a4e008e0a880239cbe008e0608023814e008e34e8023856a008e7b180239ec2008e419802388f6008e3bb8023885e008e0af80dc80270034009c0330027344c009c3e100270274009c2ff0027318c009c011002724ac009c0c500270acc009c045002734ec009c3d90027016c009c02d0027003c009cdd300270204009c7230027350c009c03b002703ec009c07f0027035c009c66900270514009c19300273a2c009c9410027015c009c00b002701ac009c2bb0027115c009cae700273eac009c03f00272944009ca0300272804009c04900270474009ca050027008c009c23900271ddc009c71900270544009cadf00273c64009c2cf00270a6c009c3370027397c009c8c1002736b4060400f808e003e500800f8022003e023800f940a003e4f9800f9406003e006800f8066003e573800f94a2003e046800f9a26003e1f0800f813a003e17f800f98c6003e495800f818a003e159800f808a003e69d800f87b2003e02d800f805a003e6a1800f9282003e02b800f8016003e391800f8076003e026800f80d6003e07d800f80fe003e359800f800a003e007801388ae004e00980359b5a00d601a8041920e01061678041816201060a280418092010611e8041858201063bb80418e320106078804181aa0106020804b802a012e1d5804b95ba012e749804b87f6012e4da804b94ea012e564804b8116012e18a804b8626012e7b6804b9f56012e08e804b80da012e057804b8312012e56f804b9e32012e139804b84da012e080804b8206012e460804b87ce012e05a804b85f2012e3ea804b89fe012e120804b879a012e4ab804b8096013e490804f81de013e509804f841e013e1bb804f8af6013e1f7804f8a82013e1ab804f83ce013e353804f8166013e177804f8abe038a025c00d00972b9c025c8c100973a4c025cadd00970f84025c0c500970274025c0330097344c025c2ff00970acc025c045009734ec025c3d90097016c025cd4300971c8c025c03b009703ec025c07f00970b3c025c0b100970514025c193009700b4025c9410097015c025c00b00970134025c06b0097035c025c0030097063c025c28b009701ec025c08700970cd4025c1dd003d011e0b3803f801a00fe573803f94a205aa01ac00d006b)) (q (ReplayFast.packedGroup 4 0x34e4001cad1000736b4001c37b000724ac001c0af0007196c001c05b00070a64001c081000718fc001c8c9000701f4001c0650007035c001c62b000719a4001c14500073954001c19300073a2c001c91d0007000c002c11d000b0294002c457000b1a74002c44f000b032c002c747000b13fc002c0bb000b02d4002c129000b0a3c002c0c5000b0ce4002c2cf000b1a24002c5f3000b045c002c3590121000e0058003800e000e6a180039402000e0008003847a000e43380038bbe000e02b8003847e000e00880038012000e0b2800393e6000e0de80039596000e0468003801e000e56d80039292000e6d680038cb6000e04080038472000e689800385a2000e69c800386f6000e02d80038c7e000e03e800381ae000e56880039256000e63180038532000e464800380ca000e31580038cd2000e0a280038326000e74580039caa000e051800380d6000e15d8003813e000e68280039a36000e5028003815e000e0c48003800a000e78c8003804e000e7d580039cbe000e7b6800381e2000e749800395ba000e16080039182000e1f38003816a000e4cc80038176000e0948003818a000e16780038be6000e060800386b2000e0e580038122000e1468003822e000e001801383ba004e51180138516004e19a801e8023002c008c20f0023) (q (ReplayFast.packedGroup 3 0xbc002c015000b01b4002c15f0219000e005802a8003280c000cadf0003002c000c165000306f4000cacb00030234000c06d00032804000c0010007000c002c9b5000b2afc002c9f3000b2814002c00f000b03cc002c6b3000b019c002cadb000b00f43c2400395ce000e07e800c8003002c000c00700032804000cd4300030594000c9f3000306f4000cacb00030234000cc6300032814000c8c100030004001c23d000708fc001c2c1000708e4001c0f10007219c001cadd00073a4c001c5df0007015c001c01100073db4001c0090007003c001c0270007344c001cadb00073eac001cf1900070b44001c9490007) (ReplayFast.packedGroup 0 0x16500030004001c00b000701c4001c003000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000112022020000000100020001000000002100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000112022020000000100020001000000002100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000112022020000000100020001000000002100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 61, 96, 113, 128, 161, 169, 173, 181, 184, 188, 220, 253] 0x2000000010000000112022020000000100020001000000002100100000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x111197) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c6284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c145) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x10d18f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122894)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1181df)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1101a1) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x123896)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x10a163) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466891)) (.fork (leaf 0xf61bc3584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10f1d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x72064)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbf57723a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb6565234)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1b23542c855)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1c61cc35863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5d03a)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11d80a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea394718c5)) (.fork (leaf 0x19623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb5563234)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e821) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1141df)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe618c29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x107169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11b806)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1161ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc71873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de39c718a7)) (.fork (leaf 0x10f18d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10c17b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21a433829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434831) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11718f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd259d338)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x104169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xced96242)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7e881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334628c3)) (.fork (leaf 0x10aa13) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb9d6c236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239464869)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3184b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d88a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb5d64234)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x116a2b)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15229c52889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc70881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x10d197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124818)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da0ecc1d915210b064e78a98857f0454095814e857b192c5948648823b04740a542bb95161f4c15b423b84762a52149c293152d08de11b8a948573135c54e42b7951624bc315864a85670b541678148854f02342f18a96854b2a440c3849303310a3616d828c8547061c21d423f847e2ba411d42a1872a0e440a6429f83a62a4214ec1330296258c54c42998c9e2a2a14bc41509ee134a148c8dd05210a4e09c88b1052323840a7428f8ca62a2a146c2d70291022604487588517105454d84251532289c143428989f6134a143c80f136625f2142c87510f2052a141c4d305030d2c1a4814882732a5c4568139116109fe272875884fb0cfc19e814884f73c9c79b41a5834a361a13cc1a51b0909de0d28d8284e706946c04271834a35fa0b8c171193909b60b88c9a84d305c464c426582e2325a130c171192905de0bb8c8e84b705dc646425982ee322a12bc177191109560bb8c86831306246384249831231ba119c18918d908be0c48c6a84530624634422580163182111c19d181108860ce8c06841f0674602420d833a300a0fdc18f17cd06560ca8bd683f306545ea4197832e2f220d0c197178d062e5dc81a103162eaa0fbc1a1174d07d654285e483e72a242cf41db951216720e7ca890b35073654285908397124415a830e83931a5434b8aa8836b2a6440689b312fd06c640689b3106106b60ae85d710fe173a0d4cd99056e366a0d2cd7b000235f20cfc78b0f1a1e3c3c8814f10d221b4554419983a22a420c9c087010106465ef8be1031b1784549418998ca057c6334177990632140baca9103121b7454d417398e62b7463a41719922058c64940b998a2313c6118ad91849002e0058c4b1871002e0d280b9033a302c0cd8bfd03322fb40ca8bdd02ea05cc0bb818d032205c40058f351e662db2005c00b16f505c60b88b88832306445c9418d831a2e820bbc177176105ce0b98bc082eb064c5e740b9833a066c0c78195032e307c6108c0f18122fe45fd8bf117d22f5c5e4819f031605d45d48bab174a2e6405c8b96833f2ee45da819e834b06740cd818f186a30dc6118c250346306c6048bfb17ce2f7c5638be0834730946118c0d15a6303a0d0c1a1172a05545cb41a182ea2e620cfc663151906765ff81611801066e0c7819917d5063e0cd819d031e062c0ba8bbb177a2ed45d48bab174a2e6405b8b96833b065c5e5419b832a2f620ccc199032e064c5e64199832a2f6a0cbcbc300062f120cacbd102ba2f4a0c9c173031e2efa0b9c17702e62eba0bbc18d02ee2e7a0c6c191031a2e420c8c19103263ccc7988b6a8327002c5bc419182e22e1a0c7c17303162eb20b9c17702e62e720bbc18d02ee2e3a0c6c18d031e3cc47978b68831f002c5bb418d82e22e120c5c17302ea2e6a0b9c17702e62e320bbc17703163cbc7968b668317002c5ba417782e22e0a0bac173171605d40bb8f2b1e522d8a0bbc00b16e105d60b88b7e82e705cc0ba8f2d1e562d920bac00b16e505ce5c08171950e2df2005ca8316dd00260048b15001505be0048b13001505b60048b110015059e0048b0f001505960048b070015001e0048aed001500160028ab9000d058e0028ab7000d05860028ab5000d000e0028ab3000d00060008ab10005057e0008aaf000505760008aad000505560008aab0005053e5448a85154905365438a831545052e5428a89154105265418a87153d051e4f2800a828b2784005414393ba002a0a0c957001504fe4178006827b20b4003413b9056001a09cc829000d04de4138006826b208400341338ff6000a098c6f1000d04be3768006825b1bac003412b8dd2001a094c6e3000d049e3708006824b1b7c00341238d7a000a090c6bb0005047e35c8002823b1adc001411b8d66000a08cc615000d045e3098006822b184400341118c1e001a084c60d000d040e305800681ff181c00340fd8c0a001a07dc603000d03e62e5800281ef171c00140f58b86000a079c5bf000d03c62de800681d716ec00340e98b72001a072c5b7000d038e2da800681c316cc00340d58b62001a069c5af000d03462d68006819f15e400140cd8aee000a065c575000502f62b98002817715b400140b98ad6000a05bc569000502d60038567000902c60038565000902be0038563000902b60038561000902ae003855f000902a6003855d0009029e001855b0001029600185570001028e00185550001027e00185530001027600185510001026629c8008812f142400440938a0e0022048c4ab0011023e252800880ff0b2c002407d8592001203dc2c7000901e6162800480ef0b040024075857a0012039c2bb000901c615c800480df0a4c000406d84fe0022035c1a3000901a60cf800480cf0674002406583360012031c197000901860ca800480bf0584000405d82be000202cc0b100090156055800480a702a4002404f80fe0002026c07d0001011e03d8000808b01e4000404380ee0002020c069000900ee0338004806f0194002402f80c60012016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7de64f8ca4834306841328257045e31e20d0cc9f1945064610683c5032207e40d081f707d513b63698a928837106c54d89651531126e76a849b1dad0a0e54e84f5050505a654e84fb0505057e0af818102d1100654d84f508010f0600083c08657057c195435982ba02840404357935e26c41ac835689cb057404383370101137e0af818302d10b660ae82d8869b2a741a68288836300140d84297852e2a720d6c38715ea0e2202cc63f0e5e06b2029c05300b20e1226ec915165a247226dca930ec22c843af44d7953a137457484d68167058405944d989b62a72269c4d31539135626e8a9c887710ec54d44d18eba2a4a267c75b1525001e00387f686d70dac54b44cd80021ff20b3c16713cd132e4be8a988993269c54d416d82da2942263c005106113164d58a9a82df05bc2a1410f821e2a2a261c64b151513063248a8a897b193454544bb8f7e2a5225cc1610c2d12d64578a96852b000414a44b3800617020b2c16512b912c60af816886d30da454b436d86da2a5a1b7c36f152d0dce1b98a9688270594209437186e22a5a257c1630de512b60ae80808227044c545410b82162a2a086c10d151500c60aa803083ab075454842cd800a0b32222c445153507160e28a8e837f06fc54741c183822a3a0e1c1c3151d12ae0af86c0895325fc54c44a793022a62252c70d151d128e3838a8e892f1c3c547448f8e122a3a246c9831531121e0b78a6a8013002453c44858f822a5223cc759152511de4bc8a9888d7135454e423d847a2a5211fc23f152911a633e8a8c88c705742e744618d022a3222fc6771519116e33f8a8c88a719e4546444d8f862a52224c67b1519110e3de8a9488831ee454a443f80121512119c449089e2a9a107ca99139e0e6c1ae403f807e163c54741978466083c62c8c5b01722a3461c8c3f1852065c21ecc0d0c7a303a107c20f187106f60de8a8e88730b7c172814883472a6c2808a9b030e068a21aca8b0f9a177c14c42ed9516162c176443192262d3c48c442d801214742a2442b91d223bc55443eb87d62eda107c20f18850f4e1e98efa88530f4c77c419183222f8a1e2c3c517e5109e54985dd084b2a4c3c7875c864737ac1918dec8823348c3c98d24881f2a4c3c686cb0ec1103671d88e31c79102e4a18a8c88130b9c1708914880f35841d88d5e880b34c46918aeb1a490cce00083330781100e31c87b888030ad422243fd89260fd20ebc1d715210fe63f28a8c87eb11d457c846c87e3126423c43ef8b06215a1d8c7ef15190e8e54a8247067908e654a824704720cbe1048207029108962fc86768443038c078885483f70ec44718a96834712741d1419d82aa15ea0cdca930ec22cd43ae418f8d921d620c4c6d90f1a1e020bbc87f10f6052a0b9c393071e2a9a0b8cdeb065e37b206fc91716a6244a005c17307de05c40bb81951902062411081fb0016063c0cd819d18c2318c0d18225181e30346288c4f17be2f8406f8645151508965f38bfb044a303c6288bf10cae2a32112cc0917ee301c60e8c311872311a0fdc1fb182e089405c8c2c8443089405c8221186231240058c6287df327c6544173997a32ec1f78cab02e632b21f7c19518fa096c1368249993e329a0cac24907de083c6248195044230ca1f7cc5f041e310c61c420f832a30bc61681a3032f062c6094195831607ec60c418b841e0fbc1f88195032e0fac0c543f183222f921f7c3c517e90fae5488bb500b62eca1f3cd6d000e35ba1f2cda7000a36a21eecdb505ce36da1ecce6907fe39aa1ebca991d9a274476543d395323bdc1cd8ef487973c5c0b78f1884473c7c0048f20844307ec60e8223078a066c5fc41fb84420f2c0c881fa87970f145fb419197be2a4c5f08191054e2a2a1e3c6d10eb10f165f7831117e10f0e6278c510d521a8c0a741d3906a24bc2c0885683a32a440e8806303a50f0615782df05290efe2ec8762877b1d7c54943bb8da21d7a1dcca8d071a186430d814a876f2a644bf8b4b13010ed64558a96875f1d5c54943ad813605321d5c39b15310ea626c8a9c80eb0e0403a838687470ad421d439b94522a4a1c6ca8d0cf60d841bfc687029d0df63288a8a86f702fc061814886f3108c210814886eb11f42408aa686cf0ffc18c436390ce21c40a74361951a19ec07e867686bf22b454b435d92f62a621acc6a50d4e2aa21abc9b5136226bc4d9814f0d3e1a8455443559d5e26dc758435391da23cc0a7435192362cbc48e434f85ce11ca17bc47515f611ba16bc71d0e322aa2020c833029500a656f81d4804b2a44014802505ae010417b434799b233ba16bc0290082009416b4345882a12442364341916a2a5a19fc415092611b216bca9115e20b5a19ec23915290cae36386c0864f3b7c0b38ee085872a5413382c2863f38ec1cb8e3c8637053c40588b4862f0cd426c43118bf62a32184ce0f1c490c1e73a81651ced0bce78082f28603105426942fb9602136a17bc49906250b2e1658f0a85e70b2c78442f1936226bc55442ef8c3e1932099c9a915350476099811c85db2a2c3e9861d0c990b763c6878685b7205454c4125824a2a3a16cc6190b9d0b5e24c8314859f2a4424c829e85973c140b68f0685930b245464125824a049c38342c98cee2ca433c42bd857a2a2a163ca8b0fa6187432542c58c4a192a161ca950402)) (q (ReplayFast.packedGroup 6 0x17322f4c5e910bd183e2fc87888c1b0c940a6460b952a099c11b4609900213320f8ccd303e23352303c1750f09181666081f88c0738740d0ce2f1c81062e2f9877c8173062c05c81a082af091c0ab8a92821f09ec01f819080a7334c38b8cd4806f043c0858053006e0532300ceaf13923ac22ffccd303ca33522fece3b074e38f21afccfb1a050d4e71d83531c7904a63c181290ef904461a0811106bd17ee6c482db1b150bae72e82eb1cbd173629d854b0a7a395429f82730b9917be18883808bcb1e2c2f245e9963621722f3c6cf136a11da2cbc78d0b2d055e3688a8e82a33144627815102ae0532096c12d077917963c88aa88bc738cc7224083810612b22f0c2e10b55173e02b805e892f038c068845281cb123c07284968b9b150c74485c70b973a542e4cea71d6d07ee0fd814c8b8f0f6413c82cb08520924179826c8b8b1e3c0a745c3892611b22e0c5dd116d16fe545858710b2169c0788b1d06f916f62e984628b770d74096848c8afb15f40ce45b990220c6e42b80e910bd0a4e54b82930522177418d45b78b0e1a1c1be45b5951a1a142f784688b672a5c4088a2706bd16c62c589cf10ad16be2fa84628b5b2a2c49a858b1516177c3eb84c2848b2a54122825f047d16ae24c846c8b532a5c2ee81128b4f03c407484bc821311e408483bc8b472a2c34285d90531167e54c85650add167654c8483151e1b444e984a6842708441098198818b030406281488b372a64253856501c603ac251455f8abe075a2ccc6cf139211da2cbc6d90f09056e188845e82b3056c0ac8aa68b23110459c84ba8b1f16040ce41198dee1bd40a54007822e0464003457b8b0606722bcc163054115de54b85d7144e044a2bac63915161f3434285d9125e0a622b9ca99144e2044265432b8dea0caa089ca971022044a2b8ca8b0bb61a1414c42dd8db20b722b7ca99091a129c406856d8d9e053a09dc4a702760d72267c923125a0bc20fac6cf099d023654b808d03e915ae4b08963029515a640384cc8acf17b43c781ed8f0e2cdc3c141e783ce07b415041fd83fa057a2b2c9b3136a053a046c08d0ac7063454545618762099c25d4029952200a414f455f84c609d4553405f80660314018405d80be0174269455d953a13ec269855b840a080c0a4455983ba07841504557848e094c25d4555830212c22a9c41f083a05222a8c1dd03c205322a7c267048e09022a6c39b15310f8e318846285d70f8c49b8a9685d30ba417581488a973914723831f1c5e384c70e4113952e249c1af410d9516044c562810c8a93386471845059c3238aa27fcdf11c0d13f66e38dda87cf371c6f043dd87ce0f7227ccd291a7d13be6948d44880f098468943eb99fe344a1f2ccff1a31095612a8cee83ff07fc66542719962332a12bc1ff198907e66588cc4835306a42038df2835306a41f28ddc835306a40fc825704e236420d4c1a91b9107e61f581f90a0a355a1f5c3eb09fe35021f5c3d709fa34aa1ebc26109f23452130c26109de3402130c25507d633c212ac22907ae336a114c1ff04c2331a0c9c15d002609f40c941ff84aa08a4659408182ba02fc04381ff010114264a785a88943292444d445d94ce1ac21e9ca670b450f2e53285e6878b128422e418b831614220d0c18b187e06841e58c5684ab062c12a83c518810c9e19383d287b30f641e945479d5a3af22a2cead1d75150e7558eba8a833a2c74d453f9d163a6229ece5904ed14ee71c8e4a8a7338dc72545379c72392229ace371c9114ce7078e268a633844712452f9bce37f2296cde91bf914a66f48dfe8a3b09a46e941a59a96069228dcd4d034914666908d348a2b347c69a45139a4234da286ccf71a15002e0058ce68a17002c6724509987e09520c5c50903163052284cc111855088e787822284db3c34111425b9e1e3c4a124cf0d1e2506560ca8cce83ef0654666400b832a002c668419783ee32d20cac509049209b412d8197032a31fa284c1f71971141e0fb8cb684473c4411142cb9e060b2a1e9cef107a510a67768428864f3b2419343d99d8e0c9a13ccec304f109de733827684e7399413943079cc60c1c1ec8e6e860f0c1c73d44079bb20f960d48dc484d3365c13442659b2a099212ccd9304b10f766c78256835309c41ee83e51b1a06a46ce43e587ca36aa1eec3dd1b7106966ae81a4845f356c117420d9ab208321f3cd5503f109c6282827107ce354c2038d6287cf0f9c6b845059a7a13fe69384fd9a2213e667e84ef99da0fae66b83d7998609861148cae84ab31540d0422987960f5c130825518ee314c11443d7993e32821e5cc3d078b30446134191974a064213dcba30321088e13d822307963c72111c2231e4909ee13d83c507963c6a1e2c2231e450c9e1938edd07ae3b4a193c3271dcd09e613c8edb07ae3b4213cc3271dc909de13b83d91ce509de1838e7e84e709cc1ec8e7084e70c1c73e426984d209cc0d48da484e70f946d9426987ba3702132c26504d206a46d1426987ca36c2132c3dd1b7d096612c826503523682132c3e51b5d09661ee8dbc84af095c12c81a91b3d09661f28dac84af0f746dd41a5834a095c2038d6a84af0f9c6bc422f84f208bc2038d68845f0f9c6bb420d84ee08342038d66841b0f9c6ba41f984e607e42038d6483f30f9c6b941f783ee09a40cb8c7b04b1) (q (ReplayFast.packedGroup 6 0x349468d8aeb1a1d17ee290837909a515e625e81030985157e2218525153915066f5886f1bd90e6e2cf8a990aca0e6c59a8a27095206d440a814f0af20dca29fca9107260e3c2ac855e84ef09dc2a0425984ee14fa106c20d04b107de0fb8ce0832b065467145418d561502134c6ab1d2d099613285fb04d237523a6c2651ba11cf61328dce84e7395c139473b81ae1cf2310c621151918f631e8a8c84a71cec54987dd04a62a2a39dca8f0fb62a4a31dc63b15191c16055873a8c470fcc1ff8757151917ae49a874c849b120c3114157848e09340ab848e83eb07d454943e38e5e175c1f14287850e2a620c9c00d03250a5616f82948b5f222c2d745d18e0a2a52231c7270ba217ac23145918b222a521d5c52507560ea2138c50704e108fe1d887e5047d1d5e495861f12311cc639387308eab105c20c81488e9f090c1ba474d8bbe18ba3a1c58710b918be4088a27116d08ee20a8a9a8193246c1a8823b0c5e03245454295882e0a523a0ce5504e51cee39d8a988e7f015c018473d81b2052239dc5650d9e132a39cc6c909551cd654d89b3103213221d7ca93075e11e2399ca930fb61b441d786628e63175c2fb453d8a7a14fa395c329065a2a9a394c22904aa0d1c2ff8cbe80b7016c54846ad9c820c1e3568e51060d102649384088d1b1a3454647218e721cdc0a5401f8042007c0a88a8b0d362a32348c2db0951151e54c8e8d1d223aa42a383d9059619b417984290d2209e2386c70f122a24ac386471d8fca2a32196cdeb065a37b2194cded065237aa387c8810e1d1c6e06f870f866a2a5a386c335152d010641a80408e172a742358b0309b11c263758a908a4b14945318a9486370c6c60785c68c4b18942e987270bed0ebe59d83ae80f701ec0a6468f9a1e104468b8d2c8b972a3c2c5868e860b09e40d6c6ab0b9502566f58ded02e20c14192814d054202540d6440f95261f5c2074707910e222c0a545f7911617dc23144059a6610146878d168e0b08f456882368e070c5457883128dff2a2c3eb86f2833b15fc0ce46f3951624bc2c584bc8de324ac48a46a59a461a9469246ef9c8a3adc72a8ea704e61bb63558e948dd712640cc46e98f9e273424346e786221b72372caef06dd1b8e54d84930875115622a89b715351b86320863f02951ade01c86b68dbf1f2c23c44ed953213b423b46dd870e2bc41c246d5952e0dcc562836c8da71f943be46cb8d962a622b1c7cd0bbe130a153c2a70ac51b2e2658b3309191b1600183a102991b060c1843a8d7f206c2664569906615a235ec931124e0daa35dc63915190aee545858b05751ae631981c08d6f1f2c3e881be8c6713b454c431b8c7a2a3209ec85f063604f40a745af8c6616ba35aca9d04020a22327c331018e0fcc327437f8d0a0dfa22dca8d08922c8c22d46b380fe0532311ca8f15321b444e9848e8b9b028427245c7817230e2107ca99100e083a1b4ca9706d22bfc1b544b5952205fc0ee81d48937058c0a742eb952e188c25a427b9532126c75485470d22171a0cbc49b05d609ec6fd8e0d1bea17320c8c19119822a445478cad0bfe065c6648cdc8d63126c2e3453d85d614f2183c2eb060d141e0c8850687bb17ec1ee42598bf60962132c5fb04c914762fd851c83ef06440fb41ff8322065a087c10f032207fa0cac1910329101e0c8810f080d0f5e0c8810f07ad06a608781910bf606a47034257821e064412b42558322043c12a42298322043c11440b98322043c05c42618322043c1308d188a1b002c28643d989360f62193c49b064d09e624d82788a8309ec2a0453f84f614fa139c2eb04e509de1758e5b04ed1ab613d8e868d5709ec74446a9830a12c201dc1bd0076070a353ccf91a051a963cc8797029d1a8e1ff8943056a0e02350ca930e461e3c0cd469f8926060c0cc469d893211b2153c2a715251a6e628868d189d180e54b8e15063e180a34bca950d2b099c11e46919d6e3ae41aa8e9f1d451a3e3eb848e8d133abc3308eb08d07043c0c88cc104a91a0624184728cff061c0eb467d9bae37e46fd867b8646377c33ccdc31b9519de6fa8df70646370c27e4675859610a4179866c8ce71dfc59d877c83171f9439c818a8ce31cac549466b936e115c54d450b8f962a4a005c1910a1619c465f866f0cd6002a338c1f7001519be2ff8caa84f73a0420d8e82832331cc54c84ed18e9043e0c8810f1516163413d42eb9cbe3974175893b151519b678a82228cd7065c0ca46678c6617cc231466595360ad4248843a8cc709340ab847880972a5c2ee88f3076900960258025006119864e489c7029d03ee549878f084a03ec3c143db87b60f84553465d951a18cc2f984608caf0c442fc83848ca70ffc4a1838a8b33166454c46519532203442f813f08ed193e1ea83cc8c9b0ad41f9838a8c6f18cc31b814a88a7035407584528c9711a4069845e8c932a640a7856f101a04fc42f418d831a177c1b845b795161a1c2c385b70c8b2c7425e46438d121a2c55445b78b6e2a2a316ca8d0d0a17b42304623963e0d020fac619163a07d2024c025009200c230dc85d10be163430b81bc85b317cc16c41f595261e340fa461995261e3436783bc8c2f274454c461590b204dc42b412b88f204ac268429585620a52309ca8d0bf20b22041c09501051846348868f155117367058e231c66) (ReplayFast.packedGroup 6 0x1c8c3e684ba8cd709a42a3460199ba1fe222bce8d1c5238cc29d853d153238742a58e2f0e823a3433586ed1d5e3ac4300854708ae175435647bd86961ef218ec5d7063921c66fa87fc90db058c09041c983921592333c1f9068d00f601f803d10ad0c763938666859b0c7416648698db226d4367878d095d219e27781ac90a714f4428c7411059213e1a38d04909b2a3461c869b04c1212e1a383ea90930a841d645419bd637b42a0886b1551126e71d8e3d0bfa126a423c533032d126e479849a908b37d43fe8e1c864b37ac1928dec8cef19dc3fe420d9c52346c1af8d470f5e1cf468b8d2d0a5a378c6a18df9041a1fdc6e585331bbe065a420c005078520be3768eeb105d0eb61c5838705520eb241fcd4304191ace1c580550d6520f615783809063308c5458a8d18721a6c203482f9d4e3adc13c8674905b150c37685c98b921ac2282c58710b1115675784551d6110a670f8e2f0a0a10a4720482b8db61ce2414c3d30b250f061e08148904f02dc0a543e38bea0f8a412c3231b8513fe27e84fe90471c94393814a902f203c4c243c79526289c1e34609902e1822144c34305110ed640883b490430ec42e8481f9526289c40ec6d1075d205630f8a8c9027038c14c418f8bbe289c0c7480b865e134a404c92b098516ce2ef85b2874338ec1d08e3c8cef375c6e68ddf0ced1b160b085508bab38ec71e85fd0d8a0d4a16cc5d505b1201654c880f07b9200659284608fff05840a7476f8ede2a523f5c6290b02130a3b7c24304be08f2214c31f1c250f0614083c085e710a41794757925621cc394c61f1286246a202c87312861d5a0d6c76f080a06b2335c4050cd510f63f5843d0e5106963b784050349151e202854684f7101413d41978ede10140cb46838fd610f434146b1880a1ac227fc76f09fd14ce3b7853286131dbc184410f887a043a203c43d0fd6101a1ebc43d0fd60f5a12bc43d04ad095621e87eb04a908a621e8228817310f405c43478fd60d1a130c7eb087a0982286c7eb0a19002e3f5800b19ee3432165c40505950bce20282f28ffb1dbc70547fb8fd633d23fcc7eb19e51fde3b78e0c8fe724d42c684c28b6724d42d947f1953a1354573846a857f18741bf8654827304e415f45c58f1a17120d4c7eb0ede10f46eb81a88ceb1014193867488ab11540b086608bf71fc454c80c3017e08c411a87f3153a0a0c385861709ea15342fd84d3152e1e7c493881102260d043fb818315211fde33284b10c661e5a2cac7eb087a095c1a3866f04a915f62ca857c8feb0fac277c4ef04191fce23a8493152117ee54e84f5066a17ea21fc3fb087d1fc620c841706f505ee0bd816b09611fbe27a8a9c880b101454d8efd148e3bfa202cefd0a063bfa147cd1d080907a615f813083cf079c0f4817282630a6458c828e825b04c409642bf88f20afc26847eb99d219c467547e79bd6219c6f644f98dda3a9a1eeca991366123219bc4f907b90206050833701011f86314892f106a245a3eeca9913661b2a1c4c389159a0e2a3edc9431196117a3ecc2e70b1d1f4630b8470899b052c38384cc8f930b9c2d547c5887a2a3461c869b0451171e2e3843d887a2a3218bc4fb062d1f0e493817709b91f0639e8de28f7f2a5c49a85df07691ef605083808f771cb4397814a8f73160441a892f10b90cc639d83f306611ede24184708f67056422446c19536154c15a86c089bf154c26f44c5907a20fc261413382662d34262449b874223b424d47958c52163a3b9c20d1a5a350a3afc795095d0e0e1c08aff07051d6e3018306884b18cc0de422f884a1d6a106c773041906963b985131a3a0694698851d1a8e14bc11783090e7a14d46f1853d1bf2150c706875f0d610f763b983dc8f5f1dcc117451b8ee6146a3d6c773034906a63b981a88f53187c497891e8937126c0a6406380c601840e147a389c2138c0f1406595360ad42008065087505be271816e8f332a542908798821b2a2c01c810c8f3f0ce44408a9680f70ffc329805500f5086e20a8472842f086c10b81988a63061c22343d1808a013c1c04055871601541c0433187a20cc41e641ad9b96379433685291c1a14c471085351c6614f472285430e8206b4358466d9bca19f2335ce1d1c6a14ec29e854307b20b2c33682f3085209e475b8ea70dda1d04206ce450a961034714435f9a621014208835e88ab1154335814c8f332a5434b8ad10c151e5e3cc8b5d0f2d1e6e669871f19a91e6645388a508ed1e5e45388a506b918364a1879282e337ac6f681710c191e4e31b814b106a246a3c5c06508891dee248844685d72a5c46e82ea8dc72a6c0c386e28eeb37ac1b18dec85472a6c24e82a28e67091c5478a270e651dce6a882531a9d06560ca8cc119911dbe7018e010672220454b476d8c4e163a3b4ca990da21a66408869388ee2d741ae41218d261a640a740f981f204840a547678bf2192a3b2c07f00f20dc2151ca9b09ee0a8a3b0c8350af918d654c84cb1692129a318c6310c6a052a0f1c1e303be2a9a3afce211d6e38cc7538e450e821bb23aeccad04e22a3c66e8cdf0bfe32fc0fc46f182ee1bc2004ca4100111d6e095814e8eb30cd40b983888a0b3904721840d1c521412175c80f05d507be40385b083d307a40f782a08d571f9422045e18a4e178228cca2102d9144e28c85131a46)))) (q (q (ReplayFast.packedGroup 6 0x226c54949799d6e0c9e13c832692ef162c4e787108bb724d42ed497388fa11c2245c48b08e1227e173885c8e6302b42c382be89df0f5c2774675913e2a3a193c3270cea0bcc53182488aef2a5c43f857683e3334c66a8a9103e21cc2437c2a10da921ae0f0805100511c863908a988ed31794432819e89b72a4c3b482d3124e0b9c3e58a990da2289c4e785b90ca2136a3d4c4f70571130654589350b16130238fcc3904ad13ce02087a889671c7c259442d90d621ba1fbc92700821372189c3f709e610b2039c31300e60c3a4aec3b112b925a61958a9a8ed32a345498a99144e2a744b484150ed22a6a4b4ca9312d22a7431c87e50e46164429085aa901f2a6440787dc92e3056c272496f861214d24a4c423129125b60be814c92d721cc4b24969953a25a420a8a9b15262a6451387688d9b014c3cd814e85eb0bd438143b795321b344da83b692d32a4c3e58a6315321b44513896b05ce0b4c49389cf0b7225a24b5c49908d925364398943129925a632884da92cf0b9c49383508e43289c3b444298e421b4a1e3c5df078d01b60c1842900da07523b4ca99139e1da2298c52708e1140628082b50a611cc60f5814c8c7f18fc3984965928618e4218495f9516177c15d495d82ea0662273c60508a319bc3004065953613d4032417f89ce05fc228844692b73afc13c486f90de2aa24acc1b5029d23be3bf8b410f011906320863f11dd255e54c86cd136a12a218ac0410b6101de2a6835c80e301c403b831492ab015c0cc43ef939e0fba463c4f1154d03e670f8e8d01f238bc1838e470e8209644634953953613d433243ef96a621fc0bb804107dd01ee1ff8499153601ec0e541c9935e26c40e4495189e210fa4a7c05b08bd146e51388e486cf13dc298407b9536015c02884f5056a146c0328367050201ea4a6c9270082246a1f8c48307e1181613886050a0508963f2822492972a6c27a851a92931264236432180a20c84381494787e60f3246dccf91a06236c54949419a5a1eba49ec7951849230652288c0927702ac36784aa8c4f2a2c2c386870979158e54586270ac521f63d7887c923b2a2c49a891c92732d443df49379bf214ca418c83112670cdc2088a9292532a4c2038411066d24962908a9c9243185c241891f9022215a486c253048e24343f541f58a9a07d248ec7eb02ed19b66f18ddf0cd9211e0b881610ee919b633688469227340c347425b8bda1e1a111c25b0445244668b86011a0524362ef8a8a920703ac0b3412b82562a4a480c5db0ac923fe2f9845e89df104427748fd8f5e0992088c111027a0d0247dce4104e50b0e54a873b058523d64e589af0919238607c827291231d346f1425191221dd2095c5df0f9a04aa0b7c25102dd0f061bc83c08b8323842e041238d92048c1ae41418282117a004ca5d128a0022479cb270f0d23be2b585690295235e12c88d6916f185c24181d28bb7176c47088b691d31f6c45748e78d9218d2472c14b0ad61b241ae48e38a9a1c2a46fc32f048e090226dc7230b8a136a46dc3e511351d8e10182968d87081414b44ab8e4617143b1426d8d8612aa124c24904d9235e13988aa8f7b13ec3de48d58d1e20fa090cc510242313a2b1ca8b126a16042b148d3961611aa0c7ca930e5a1f340c748d1817207e2467cdf90fb5232e1a188ca8d2b1a5454a48cd98a2056462748cb89ea134a44ec62f06220e5c36e48139b861fda3fdce351c891fde1f387fd1bae13f2360c37b151a1014545451b8026003c36044df840e004c26f42658a3609923d6c7ad04c9147628d851c85971eb428e425b8596096a124c2cb049114ce3fb85328ff31fdc71147db8fee38820fbc1f70ff506560ca87fa8f5f35243d7450399be1fe2198c503148e2a6a0f4c1e915150b46168833080f7250c03d46ab8d562a523ecc7db151918a631487d88d5b1ab454a440388062a523f5c7eb15151fce3f98a8a862f0c5c54e47978f2e2a62382c0af0e091e5644e8a94863b21fc18e473792c6204a2d9c5b3152d04c60988a8a8d3f20d43ca413382662a6a214c69f15210cae39b89630db60caa0edc05b03b5073e02d81ce81f310a430140cd819a03e2463c6ed0a8d230e43288630bc9230636d86d2911f3144627888f02a1219e39e83eb10cd1b4e2fc86d28c1f291436d860e917f2a2c1ab85650bb604c245ecd39107d22ee69684ee91470a442b288a3029d158e2b18a8a916b1b6c392878091673bac45548b18ce6117c36d8801817a052a1c6ca8d06fe20041c648af8a6a38cc29e8e45115b1d04455ce9d15362a647468355105917262a185c8914f0a442f548a5868e0f92451c819101e131a0d0c1a104e522864ce89990ce5227e0e18abb038106460c887f88ebb1d743fc47fd9bee1ff244ec61d0fca1ab244dc4111a5906a65488cc10bfe06a244ac5b3160a17aa436cc51189e21b40a846ab8e4618c435548938ace165c0a748478fee211a448c16302e1223e0028120911b0714319835c887b308c5458cad151e2a3461c869b087915b62b683b688071f94201488984d23a9a0f9c05b03e5090e12182409057080418b48138e4a20aa261c813098522165488cc10bfe0f5a333ccad151e2a4466085ff0ccd0e8e54a837b0745220e6ef887090fb1cf40d643a58f5a1474106439d9c7638f41ce83a5154d21de6a387ae8d5b) (q (ReplayFast.packedGroup 6 0x8d40278a9d0462110c27d82fa88872a645498a97144e16cc40889388853079438b8a8e8827052c02089d08593016c0ba870884c320340a7424d8f6204a20d8ca450851013e0278a92828b123459a84a88267245c5ab8914809f013c54e872f0e5a1ec431d842308421cec1bd8a8d1516250c497896c809f013c54580c3017e0de454e404f883608d4118863b009e06c454e84150846108454d837b151a250c44681330f4e1ed42da86c1152e05144438a91093211c4497898313b6050c460854d062d05163da8965151904ce54e842308422a34446837b082a06c4027841b153208d431d82610e720b242098a8d12861eac2da8a5d14ae2a6c3e68a9911f21c1c483813309322a42099c471049a185c2df85810aca050c25e8859026628840a2864288272a3454d8a99082624bc30644138296206c2b442c995321ce4446894309e61f84383424d88e21edc126857f151d098631d8a8d128605d4130805b0449098611687088363036406b83791539050e30b859e826b17d42de404f809e105454e404f88ce00b420d8231045a18ec1138413153a0de40ae80bf009e2a344a18a9b153a0b9c3e68a99125e15d44c18729122e159444387b50f56295c52e88670362016c4c98707088616043f58a91053e05d425e81e502660b4c09a83ab166a0cc43a88735095e0dfa09ac59f0c6a050c5a486330d9e190c130814f146204d20d8ca8d12862a6434f844905921c1c45c88c50e721b2436b8635071a28840d888650c85264e4c98738882700b406b837915390c0e1818412858f162c163406f80de00b40a4487d93a621f2098c5d9026127962ec814e90cf2a3c08c8841939e1b442e541f1924e21cc0644067953a08d4118863b0bf613d4545870d09a501863d7886680a7007c029884103e100ee033806103b1009e01d81bd0542009c0a4804f008a1b72446c5d30b5d123e2c5848e8d8b33045488a8b18461a6c2ca46078b0e16340a786c5111907f61de863303fa181c25840f181e2053a4f1c6d10fa9278667c83e512f3171c33345459d4e15144bc49df9672128a4eec5210a4a2a5431c859093b718dc4b6c041122d100654d8491082a1002180c4f5060103fe3c280ff0ef91e1e3c3896d0efd130654585ad0fae177c59484c0892b0274020857a862709ac24a831290431da44108672938310e42d544b98bba12e2489c43908d900d606180350e7d076654881d715860762475ca8d0bf2250c3f2863908d11ffe02987ff03e10e461008385952633e4489416d944e1e4447589c102d90ab6156839107092766246861708e1275e30b82f693ab0cc417d49d3952633e43fa49d18e0e259a4e4c5c515251fd668784110fe9271e14288a6938b00142a849c38c722a324dfcb4910b91a8654985d90d4126f62a6863493773afc4d488aa923f249c48f49b985c20d124c3c4db07c22a3a358ce1d1c6a14ec29e8543130e1ac24d6c1750e1126ae18f8e408af71bdc2bd48d3953a234c1d4468d82ea061c3be40b38d1a02ca3eaca8f0232123a34ec2e50d39121e49a8a23139a1f5424349a98926105423a49a78f6e136c5474139952e2a2c315892b0f9a177c09c84348cff2a44249867e8edb1db442f48c789d2231a1d6c4fb0759239610182050871225e2c587d30ca9186e12987cd067907de0fb8cd3032a07fc6568cab15c6335219cca970672225a06dca8b0c42036a0e6ca8b007e0732277c4ef152517a64728a9884c317a430d425584aa0982398c0ab0e6101b60368a90921b249c486493b816a24ea4b3c9610d7d140624e850087e30b844b34225844a2a321f0c2d307e105be1f0816e80131fa400446c38d862a7247ac8f51531179e2f38a988ec71d8c54e48cb91962a72360c73b0d81269620f82030d510bee54e82fb09a511062208a9491e70d2c10480bf0105173e479878485c70b8c2e743e390f20f8a26fc00f09bd07ee0fd8e3a8d77007400c81f082cb248c0b245618d761582017c319005e0c3a4d1ce330a6a235a09cc4c30271235e74688d688f32a4c3dd87f108f1268654587d3098525b6338833109a5255e325814e91af38a42a5860311ad200654c8a8b139e06d4379895706fd17f6173849908d90d1e08f880083f738f42fe81fa83d730945458c39151a0d1c3418cd319aa014c0f5888e8edb2c6442d44438eda016c384405195221264133802903ae01444b6444188862cf422042998f9a12f414c8587132f17642b2499382ea06624c7c42307e9262e2f2872303d9262671a853b0a7a150c1ec822305e609e44c3ceb71d4e1bb43a08985863e39123f8c54d0fe11e2e21c834488771e2c21d4969882a25a454c460d8146027404f860c8d7f201c35f4983951624bc2db489b91362a4a130c261107d142e153850b08f126061c882a90ca51a0624c82d30d0114fe54884990dca2a4429f82a092ff16e40a748c38c661b440e1453f82fa14fa435c61708e51f7e54a87c70fbe12ea3d4c1d502ea00a43b4c7e50ce51b96548849910d504b6084812d029d13463d48a9c82b32a7429287f0827f056422d4135826a04fc264419f8ed2218c0cf422f95261344461822e85670524159873e86db2a5c372836c89cf141c5488cc11992139a4becd031a3a0d7a40eca930fae20724bdca8b0bbe24ac14c41eb83d62a42130c5c70a0e33243008d0504c2) (ReplayFast.packedGroup 6 0x18ec1908a9d019213d454b84d30e1e0932294c5291bae378a360ccf912f91a9e49f898a89df064427786670b8d190e321869d0d1e00542ca46a5866a1c3c2d9469f82920a0441e4693901a054a347c499122507e62e381f88907120c4d446558f9a177c513893a8ca319c42928ae90975190e00780170b2918c635381a487370e6c54b45f591821c1a2deca9702ee16ca1abca99101a26cc0a2429986ae0a621c8ca951a760e4441f4595865e22f42ad83848aff33243004555951a18c447f814a8a5b21dc3d783911a7105160a28a9889df2a4c67c88db107e1fd41008d3889bb2a5c0b986d48513147c14444c9810e12b20f8c8810686137200ec023003a07c225ec2010d29121e4048a8a85df2a2c1bf82ee84bb09741358aa6849f106c35a41538d262a62086c1730542093c0a9810c88872a7428f855b051110de54b88730681109654d849d1295106668d8d3087372a7427a833509ad0e3e2e38507153633240878cbf02a2127421d4389953a0804224432180c6013c54d87ef07fe2a6c15a83d1064100ae015830e864310643aa84390056072a180ca990aee17a210fc3ed071e0e220fac3790b5507ae3cd87fe83030de42f0406183ee002c68485131a1e346c1af851d187230942e38a8b1dd62a7454b8e15063e13845498181082211f40308a8f195606d60fc81ea8127074c2b5406f8bbe1952034c1f50e462a4a031c1b51536024c20a8a9c808b295c24340279dd62a642b284151d3a10842118ebf06aa106c7148e8d0c762a4c46d82eb0f5e2a5c70a873d063e0cd40d683a913a6153431a81430c6611c4013806f00d2018c022821e836b024c54e842308421cec1bd82270c7608c411a804f1c5239340da410395161f3454c86d10576273c40085d3100e040c0a542ed8662224a0daca8d153a2a4475f841b09320bb454b8335036a0b4c19084710c2e0e6c54941b5987202e4283819509ce342454686c51a0a0a3c5458a9d082a3a74005851315320d5420d8e8d1b8624bc28e83010fa61bcc4e786270d0a2a4c54b831f1c2a3bac54c83551d1a1b442cf81b50a9a1a9418b8d0f00c10e6e17e89830aea0e6a180cc390172141c0ca84e71a122a343628d05051e002c289851d152e0c7c70a8a8b0d36308c7758cc115222a3c65685ff109a226c3d7873d035a33e427742ed95222a3426d8a9305d72a2c4958a990f9a15d42ef85b7144e15943f986350286109216cce3311ad0b361bf813082072a2c4978a99057604643e982ed0d8e040c136862712b10b2624c82d30f6d0a6e16987b683fb106c0ba8437099107c6150829b059904e61808a9c8127024c54840fb953a0c04440857e80c333e446d806081ef0bec54b40e3846208d44718a930bf613d409c879f09a5032654e84f505f5024e11a87c9046208d43858eeb153a17840718a97124e08b431d822701be03243d8879f069a134c26d8093151d038e2f0831b0a0e06540058a99046a08c40718a8f1956181468485131d7e16ac26d82d31c2a370c5498cf90f961b444be8d030a3a2a74775870b05f6075c34787af0e7a1c8c02784f50a9a0c7c7268e291d1a2a6411a81090c321dd429683090a6a14f445587411c8a38cc3ed8df91bae378a071c235046207c454e8eeb0e160bec549872301272a4c27a8a9b09e20cc4049854d0bc22a6411a822d0c76089c75f82f70b561f2434089d708fa0b7c6e182c90f561e8452b8a5d0b2e03ec071892f019203dc5498a9904620dec54681fd033e1db442c880d0b0e224a07bc5bf0b3e053c406865103a61db408e80f7045d038e6e18a99046a275c5498a9b0a9a178418d8e4d009e38a474682310c762a2c612837b151a30e40fe819f09ce038c54d83551d3a249c660818081c7217c42c880d11260344071845a85932a6402784f515360d5474e84f101260c6c7268e291d1a08d431d80df122e24bc5458c251872139c660818083e308d411881d7953a1ad458182fa83170cc40ba821d0315070e0be81dd03b106062e38507032a002c68485131a1e346c1af851d152e385418f84e3152633e44668d030b2a1a3c43e4169830205a20d3c87f05b106060c08555034e075a035c56b0e6901a6034806b038504c63e68130809f12f454b8873059207c4116863b151a1f942fc8943044a192c02d8291009e291446c8819088626b43c4404f846208d454c804f03e212f41758a8b0bf62a6a2bfc3f106890bae54b88730afe238c175448f891e2a3a25ec4bd046208d402789d5059208b431d8a8d0fca17e436989ad1286253a221ca8d0bf21f94221457f951a0dfc47544f385c20d1225ec231046a013c54e84fb05f512be3e686a0891b053c2e285f10f11110e4758943022a255a164c72315250936204834482531f942fc812883eb07d423541f1951a07c42fc8443046208d402781f105922a2c31d824c88872a6c52286d90ed22a4a126c5f90fca124423682e705c21d5c54b892f13aa093409942c98c7608b411a804f03e2031c05f8a8d1286089402d85f90fca02d405582c9002e270454842c986f62a4422185ab05922a6c1738a45153a04a43d8871b13921e1a221ca91030612740cc41f1809e08d4118822d044e110c54580c7091a11b45468a9d12860b9c0f88a9709f60bea246c4991521119e547858b0945112654e84f705f509b636b826c8887))) (q (ReplayFast.packedGroup 6 0x177c513881c8c8326d4389875e8c77162c4978858836b345c4a041039522040c53182c9195606d461c80b98172140c66088d0836b040c53182c9195607fc0da8d3909ce33e40bc40c181820de2303ca971022289c49c85b282f314340bc46058c0e2a3a048c091152117ee4b18992821b0434545410f8a4e043a2eecdfb0fb5172e6fd87f88a6737ec29945c79bf21fe2294c74d0a5115263a68de48a0f1cf429444fd8e7a37920fbc1f71a0d002e0fb800a832b065468344e7832a342225ec19500150f9634183e487d71a0c1f544a58d063412138c5c704e112562e38506817302e4138437d86fa18d21e3c3c715250ed61da8a9686370b8418d436b8dd62a42144c28915390c6625e8a94826304c454542ff944a1ba216ac343153900d616a8034813f027c24a4067953a13ec102834b00cd0ace1d8831108c10aa618c8a8a84db019c54e401d85520072107c96304d906d61078cab187202e4302810303fe065454787a10f6a2a6436889cf091e0acc66081b48567129427e88db11f9083e54880611539040e548810300c22a72081c1030b8e32ac6608507032a18142528a8f036a13f446d88fc82072a74273854900222a441698a8f0a42136c24c8a9707be11b420d842108462a64368810308e20be417f873f05660a040ae80870232083c1b54549953a018454845459066221c4b344e79a72139c3ca8c3b0172141c0ca84a51a121eb443b8cf912f9139e3ca8c3b0172139a24eca8f0f96278a1afcd39198207dc687849d0b8e1eb4273835e836b171c0da452b998207dc0c884a51a721eb443b897909f905e628981790f590d7e1af88768a4f02e428344fd9a12341414744c79a1e104420c44a580163424289435f9a12346c1af449d9a1e002c28a8513082233ec68343bb87762a3a1ebc3d712651246497862b02651226370881b0c81121642d885905b61af21daca2707690d464a1835088b32a5c19a886e889338a43014235846a2a72223c485165e1132221c80b153910f670a8a970a9226aa219c41b07e910be54985dd103d107e545858b0af1107639187e50acd105e3878a9c85630ac454a4013802e003c0098a9d06f2110a1e2c7fd1bae13f2158c4db15210a8e54d82b105450eee4ef84a4870b203426388ed072e2a5a1beca990d8e1b2c199c807029509ee7468e910a8e298c13d43219516176415d423b8476254a18dc5270c9d0c66322837c861f2a64364857285d72a3c051809d139e160c3ea42b9849214ac11142af95261f5c1dd427f85a60d1211ac415089108c66eb85290a5e209439e422d95323a341aa82278dda15120ecc48912e5070e0d78470837b0dec0d6c149087200cc39f4183855e0b7c187417992fa21da081ca8f0582172a04bc51f0a4a2462034c1090ac9019e1d48b0d057101861648b0d0d0100460088a92804f1d044594011846a009c548849907ea004454d802700c208d454c89d715221f2404b823100fa24bc3e6822d0c76040c16d880d06662a7438586a100ce0cd42718069029e000c2df80e701de0dec1b882a103ce05e40ec41698a9a1c2a081c0111536009c0308a91046a1f2404b823100fa24bc6e18cc103ee002c18d84e71a12144c54c85b10cce3414147851d004e00440278e29046208d477581d711b6274c3d78ebf0bc2038e726802c812f08d4118892f0f9a2a64471881103a6054c2f386c902ee17ac350813c80fb2a6454b85b311c6204443d81d306010186013801115362a640278e290462089c11682351516031c0618e4d151a375c775870b0a9a01845478097152e2a4424c85fd13ae20444938153007a18cc0de81690fca2a4c2f387230ace01f206ec811124e036e2f38110812f01841188235009e009c7758a8b018e2a346eb8e4d00222a6c71482fb03ae0cc454987230fca159c2cb807d8b8e141c0ca800b0eba34242898cf912fa0e143d78265151e2a6454d83551d3a3a34548866707c2274c6e1874d1b961dd42948ebf0cd901861188235009e009c385854d153a2a2c0638e4d0b8e02fc0618a9900222a6c1aa8e9d1d1a38a475f82f70c2e01f417d81d709e22a4c39187cb0da209fc0a982db11520f045488cc109ce12644c78dc300c101f654b801115361c84549402d9c2a375c0164027804e2a42016c74d0a52378c184867d1d1a00b2013ca9300fa32b40ff8195153a1084211837b0b8e1d74684843d1a0a0a3c0058513151a1cec7268499151e3bac20d8a9900222a6c1aa8e9d1d1a013c7148231044e08b411a863b05d62a5c70a831f11b61ebc1328ebf0592370c39e81ad004e274a048c1c3007501f654c801115360cac54e841b00c618ec210842306f62a2c54687d30de6197c24a8a930e46040a013ca9d09f618ec2ba8983004d00ee27d803a80cf127c4a8403b866a2122016ca971c2a0c7c474402b95162a6449a88110ae2189c2dd814e8023018c1ff804f046208d415a802b064200ec21983d1002100ae01687b1046208d454e80c901c5004654e8011083e00aa016c491005a105c11a802d002e0054489403b885e0c82008c01700222a7420e8282805b013c2fd82b51532018c1ff8231045a08d43628a91093a2a7427a83d10056003c0c1841f09be0764223870b1196019c01d89b7012e024406d82e701ba0c641e2807d08b100ae1ff8149005a00aa362c231046a) (q (ReplayFast.packedGroup 6 0xe2454746e988361fc236fccf91a050ff620a83fc87131b441c446a381a6034403741598a7a1f042a188cf0d45019e54e806706f2056236bc6d112ed1b2e2a486828d8f14dc722853d0e8226ea362cc5112511af620d89d68abb1a742ae46b78c4a15a2357ca9d09ea105426a46ab88da1aa620d89d88a13142437e45539a76004469c4445953613d42a984448cf71bb472687408bbb233c33d85dc8d4738cc34cc6ef064d089e29e8741044d1a4e69c8a91151e17fc0c8884f13c20ab2341cdc307ce1fdc2ee86b089af13a427084d68d03131c67d897c8cd71264236464f85c22522037c7cd00dd12be2578a928ad3052c383881b0ad1179648a82e706890e6e54c896109950b362a68a270735003e007855b02bd0af61668a8a80872a2c15380430c360af22e3c3b10fca08da2beca8d128618e43f287668a7f136c1718a8e8a670b9c170891685b3385471483e70fee177416c45038a9a234a26cc78312ba1e0224ec45d0a65123e2ee845d9bae377a218c0350291102e020860902950fe612987cb06790fbe27d8343070d0ee635186390cd90e7e20b813887331e0c4ae88ee87271b4454c4389951e273c2474385882a124c3c7878d0bfa26a41fa8617125e067c42c885f0b0e0982138c2710a0633040fc42ad855a2a4a1c1cdcb109622ea1a4ccc111a10ab62088772849b15341d4423d829e159440b41e7953220343ee417b85420dba09bca8d18721a6c12b410d8c0219bc05c40fb909619bc1f540998aa20e641cf81e280db387421e404d8082124200aca8d002a15ac2f9817a802b2a341a48a9515222a7400a85170a4a143c11e824d013a25844b1863702f6013441a87e101be1c6c54580990dee2a3c0368465152e0c4407d85f901b503ee54b8a95062217e459184f5056a195c1c18a93072a079c1868723096a12ec35b814c80db106c4b08963153a05ec11e8a8d069200542928995133a093431b8a95013a01344ed88350e36037c49689230fc210c428b850f13322d7407d86f7017a2a3c435847308fa01b207dc6ab1525036e27a82ac81331aac549406d952e2a2c54a8a8d06222a742fc8b230bda002422d833909ea226436e8a9308ba0e4c29f87230fbe1ecc3c286af033e240c2f2404d8a4a0c441ff8b2509ea0ad43518383082e0fdc54b4015951a25844b1863702f60c4454e841b002a0ffc59284f5056a1a8c1c18417152e0fbc17382d3081223dc40889d71526289c06d4015951a005420d8a9d06922a5412683ef05a605ec18888350bf2013437b80bb151e2a444d4847d0902275c036891f152d01364b1841b02f6258431b8017153a20d44ce8349152a05544cc857d13ae01342ad8a93152a2c8c3918785089a224c3a587470d25013606480fb152d0056546824d02f6106c2fc846d083626544ce817b151a0d2454a899b049a258c1c483f5106a00540aa809d12c218dc1888a9d13322d7427a828105060ad42ae84d50dba2a4c338804d07020ac41fd830d1646002454885970f0a26a44eb809908fa0fe405e80bb096a247c54b810d0772074c09b838487f320d454a857d0806224c52b819f070901b615a84f5066a0e0c36e83fb061a01b40b943ef867e2a421c4c41b049a05540a482df08d90d2654e8b5d083614841a485f302f50d262b58155049a13d41c48a9d0a420cd41a48281152e0cbc47184750c2e204427684df15210e2622182df0b862a4211ec2e104790ac654789cf093909362498a90847b2a7428f841b0b862a420c2c4d51526153436886de82f705ec0c288a11525061654e841b0c9e06142368521152a1f94546418582f6061454a83f911422a4a0c2c41b030a2a7417282df065e1484064418592c2258c0bd8185151e093420d8a9d0a42275c17282df065e26744cc8a93152e20443398a2706020ec4486823c849b2a7417282df065e14844ce899908361b841588389153a093420b81388713032454b42b18f561ec43be4185830a2a4a13fc40b129d06e6290846d05ee0b9416f81b9065e08f40088240830b26740bd899904fe061454b864f153a106c290846d05ca0b7c19780c884ff2a543b48a8c830b0ac454e85210da2193c20d84f508da0b9416f832f030a13620bdca93153a13dc0bd8a950a42106c10084d90a9a0e2454b834d0c9e11b413f82e71022249c4eb80da830b15344e7869882f705ec3f28a8c82f72a740c285250a4225844b186e102f616443918a9282f732b40ff84bd151e2a740c285211a72147c726852512c2258c3708dd71d7e3bac4ce8999132a106c5488cc1032217fc3408a8d1872139c6e1800911a2144c165884f051e21dc11887c11526278420887230fbe1dcc25d87891b961f3c3c887470e921d2c6ef85410a6621c42e383ef153a0614292896112c61b84327841b02f62044435815287df2a5c70a8e1d1c6a14ec4c2874104ee0fbc54685f7128619f42b543ef88920c1c3354185953a13dc327841b08da239417d8683152d05ee27b82e705c20b4c472840901be105c43983ef07fe2a3c15a87bd087206140bd877b0dca1aca341c811153a13dc20d84d90a9a134c5ae834b08721aa44eb84ec887b3a3470a8a97119e13fc29b843d0a7a38d44c283070e8219aa33ec45f017a1102336c51f0a4a037a24ec5830939199e408892710bd0fbe40883ee8c9f124c54846459526) (ReplayFast.packedGroup 6 0x1aa439440939536001c546841d004e24d435184db151e1c743918a990caa053c002856500c60b2424c85df0f9a069c02280410126185c4e589d70fa203f420d84230516246c07684390c66247405e8675088e23cc2a840ed82ee102a039cddf09de372a02fc37905d2017a031ca9912c60c3a003c0270e3a001c031892514c61f342af84bb017a1cb439780410de1018e28f8a9c800f009c49a85df15361f3402d84db09320634546800707e60b8439487d100e62a6420d83571022289c38282bf0c0a03b4083894706862a72003ca8d004e12642ef8a9b0e3a1f3454c8007013a028c05e80b700de2a7432f872300c5001e01384db151e126433189350d462a6c38e81c11532011451388110f9a1cb439787bb008205dc2b586090de217ac38288f5029e297400341c1953a009c26d8a8f031a06bc54c89350d461c743e6844d039e0f4c37d818f0df1001e003842a835f099c1238011040209020c6c027126a10d42b184990d46177c54d87cd151a15c432f865900b22a644088a270aca15ac4ec830f123a0fc2013c0271539062e02d817503a9038e1ea80c505c2251a053ceeb0d61019e231814a80872294156403180b605d41b540278e4618ac38e87cd004e298c29084ba804f1c7424c8a9b0f9a24bc0188a8d1532010c1648067004e106c4b18b5d0cd6275c1738505014e24bc54b83351536107454c89d70e3a126402182c90cd60b9c28282df0d3a1f34197844302d20cc430c8893012620340ae818b09da12c434740a7889a02f437c8509039d009e0188a8d00ce1c7454d8499125e010c1648a990f9a009c4e58b49139a275c3e8842305ce0b8421c83591c9a057407e891b01c602f40e785f50b4a0f4c25086fb0672029c37c40e3889a2a6c54c8355083a2a5c19a8e9d041203bc3f3818c804f00c454680670e3a2a6c24c892f083a010c1648dc31d7e01a454b831f00622a6c546892f0f9a1cc42e989830e3a107454c849900860b241ac8041118238a470a80ab0eea375c687841100ce32b40ff84bd0a2a370c0c884e7098e147429783090a6a33042ff8e8d1d7e30e4468884f1a2e1cf43e088cf1c66391412c80e30636393401340e39a7212ec46a890f1dd6038a0c6ceeb1a1e104465681ff097a14541648dc30bfe3a3475f8dd71c2a33040c884e7098e14742978309187223444278d170e7a1f0446786b110e2377c6e588bb19f2212a07ec9450d4d03be0a788930e721c12034ca9b06ae343c2088cad03fe12f428a8dd7152e0cd418f8e1501ce17140a788931dd613bc0f6874d0662372c1888e290dba377c0c8839509ce1b04128851d0a5a14bc43886fd0612268a033c71d153612644978a97066a107402182c915321f3402d858b139e019c368832b089a25dc03481e5059e08ac073841b0bfa05a430a8619077d039e2cf835705da0932021ca99083a1f3454783890b16273c36880bd0e12159402184a906ae201c2e285f310cd019e05e8a990b16273c195870100d221a4021835700cd01a60698359112e174c02040678b8a053c0f685d901fa225a021c6d10f9a106c2b5843308da174c17385b10c2a25d42554031952e0cd4018841b090d00c654b849900b61f340188029066a2a3449781c10ab20b2454c804313061cc41ac80e701de174c0c682e700820dbc16d87d10d9201da021ca970062004438e87cd1536126454c892f066a2a3402d844d005207040f384fb00d2084c1264031951a2a5c24c871d15362a6419a87cd00b624bc02184bb089a00a40e081e7006213ec24c854d049a019c47281c30e7d00c6018841b090d00c6164849900b600a44978a990a9e13ec19a82e70bfa11c43e88421035e00c42ad8379049a1734313874a8a9f0d6403444878aba0b7c33543598a0a2d243a14069817a2a640e783d30df61be436480690c69079e24c86630592121c17b847108460b9c21c815d0dad070654c8a9b0f9a2a3c2c589cf0da2119c3848429038220344d983570dd211da0e0c7cd0eb9010e54b8335125e126454d8a9909f61f34100824f049a079c2a786270b461d2c2b28617139e2d244eb87d109961c1421184390c66053c1ac8005010a010c2a8858d0381079e54c87cd151e162c4e786d103ce17ec384875d93ca0afa353c6690d4d1d56664810c8e9b29142cb474b86ae07a42ec859e857b02c415e453b9c2a2a5c37e8e33130a14ec4294749919e17743f383250ee607ac48846bf9066221c35f474381c21d0a049ca99125e14140a7880d01260d5a282c0e10a09183e2be85c50c1d013e100804f0a9d1b5e3e681ef02321b5a331c05b03ca00a22fdc0ab015e167a243c05b036600a21dfc5c5077d0a1e3d181e309d60ea208dc11b050e12aa031ca2700b6111c0318267040209042fd8663029602dc24346ef91761bba2f9c5f303d91d1e133804f04811cf620889408e730cc4126412b831e04ac4e3472985c219aa38dce15119d0efe1df814e8a372a64408851a8d7b0a4438286bd0bcd1c5e35087138a9a167a1e1c8710cee1f9c1e146fd9b961bf2029c84f00a61292387c1eb109d1bbe3e088cf1b960c24377470981aa0344251440d8932269a113cdd71b9a19dc24e8ddf0b9638cc29d840d044d0f0e1e189288dfb1524247406f926a01ba377cddf10e21ac234cc5430d311bae67c884a8d632a5c70a86b08713))))) (q (q (q (ReplayFast.packedGroup 6 0x3934546841d030615940a787750c2e27642658ebf0592001421c86331b8619d428e8cc10aa207e4041884f0aa6083205bc4db13ae031405b81cd0b260f4c0ed831d0ad6060a0e1c57701ea106c2118e8d0e0a070c2b2814f0eea050c4ec84cb1d7e0b2400282e105ca10e43198dc31c9a0a0433a81dd0aa205440418c390aa612941d241c3883a2a3207ac8110932136c54789270196289c4eb80c5016e07342b5859307a6076c20e859e8197038406881e505922152049c06709b62a3c391818d1536032c0e0857d00ce18fc02d8499031a2a6c52280f50aca024c20d86bf061e1b844a68a8c8197070c07080d109b62a3c24c8811144e249c31f80c508361afc06581e58592227c3e841c39022289c54d805b03860a44493843683871d3443483b103ca0b3a065c5e901962182062c9870bfa275c48f4093924e136c40889870bfa275c48f81a7016e024a033c0c5151e1f2c4e786d10e120bac0338a97031a2a6c19a84fb049a054c40387bb0386106c04a41c389f60bea04ac24d0129031603380c5152e016c01d4071893213ec54b833500521b940ee855908b21b7404d80a10aa210e4038403b862e138c24c833500521b940ee803b07da0fec14340c58afa2a2c03381af1a7212643318dd7018a063454d8eeb0bfe393470a8a9706aa3a746128495097a016c391812d10d2139c289818905f6106c7468a8d18723afc1648dc305960cd41268cf912fa340c660802903ba211c10c88770a5e32b418481c284331f2c4e786d10129070e6e187c119f2385454b81f9114a0ab46e586fd1bbe1a0c35883d710e21f9c09041898932016c0e140678932019a069c3370d95019e54b818d15360cd41208a9700ce0c7c7148dd7092a12f42088d0f0a2a03147268e15031a17fc0c480ab0152034c3ba8c5119823afc1648cc91d1a370c30084e7098e147429783090a6a14f410c87c1119e38cc1174241951e1f2c4e786d10e12090420d8183151909063918335043a11aa117ce450e8222ac77542198bfe309424a8cc90c02250468b871f109d062654b8335031a2a6c0c489cf0432106c0c18a8c84332a5c19a8a9b0da2273c3e58723043a11aa0c4c0671c52125425e84111a1e1454062818d195a09c427384c703122a34746841b152e0cd418f8dd70e46393470a8a9b083a1f940c18b49059203bc6e187e70a3a14bc18485350a7a0b246e18ebf152e0c7c6eb84111a1e385477588ab0e82391471988cf0f82250468b8cf91a0506265468067195a1c8c0628e4d031a2a6c1aa8e9d083a1f946128495097a1044687851504e2139c26383e11b86147454b83351c52375c70a8a8b1dd60bec2358e8d066213c427484e31d7e11d42cb8cf908fa1dd468188cd0a5e345c18489410a7622ec61c83ea80cf1c8c54b818d1536019c54b8335151a086420d80c5031a2a6c7758a450e46393474e8a8b00b610742fc812919821ea43ba81dd111e15f461284950bfe332430084e7098e3a346eb84bd0822343c28a8e1506aa060c4e78cad1d7e0b240fc8dc3109e147461c8d170a5e101c4a086ee80cf2a3c3e589cf0da20cac38482eb0e0e122419a806681eb1c8c2f8878f0731019e522821d08d6106c35f83570ad2019c0a785f701ea062210ec54d02a618640848260843303140c68a9b06aa3a7454683e11b8617fc6eb8e150e462914094841d0eea125425e84111a1e14546608cc90c02139c263851d0a5e0c2402d85f90f523bac7268e8d19f2340c68b89410f82233c75f84750d6206cc4388cad1bbe07e41c141f39a1e212c660825681830b8439480c1128d07ae473814a83cf133c17f82f080cf1c1c03341c3843208740cc4183883a1c8c3f280e6818b2a2c54b833b05c212641ea805b07e6251c0c1894901890706545833b05c212641ea864f08da10840628946831b063408f84150bfa124c4938811144e261c1cf80c9056a04e4088834b0d3a179c2cc8444834f21cc1a8418d952e0cd409c417790e20f143f3832503d624a2096c4950c023304664411f8c2e26a2083c6610add03f651388110b76249c43985b90b82192204ac635027604b2049c5b910ae07cc41481cc808b001c315872307fa24bc19f82e71352185c28287cd0126177c26d8a8f1532289c4088045116e217c0c7822f14ba1bc2049c0931a1e001c315871d0e460cfc16f84150d3a375c1fe892f05ce26a430b85051b8610442498ebf1c9a017474f87cd152e385404a8a97000e18ac38e8723067e0b7c04984150d3a0ff449782e71352185c28287cd0266295c52e810713aa0cbc22680bd039e0f4c37d80fd0c4a24bc0a586f903de2a62083c71d0e46024c003862b067e0b9c497813314ba295c54c83850f0617e454640959c52109403283350f1633e404a8c390a1a2a6474685270a2a1a843448195083214742978309020e13d422141079a721ab443b8a5714ba3bac06486af070a14ec2a682af09dd03fe43988a681fb047c2e783851531024e00384f7082a017415a86e280bb1c8c003805d082a18ac49586a30e3a26a430b8a991022005451381450b3e26444c689b70a0203fa02eca97066a001c3e683fd067e26a449782e70c2e141454c80150e2e1aba013c05d09bd001e315871d000e298c35685211539001e54e80270932001c54d8a8d083a24d43518a991022289c2b2809305c2) (q (ReplayFast.packedGroup 6 0x2a2c30e80af0579038671480e082cb13ec10282150d3d050651988f10a3104ee1ff83f301bd04b605480f580361dd4128889305ba0e5419886e681c3152c0698e3281b738a429c85351c660c7c70986fc81ab08a407d40d388ba172a068c01b015215045198892803f343c33b8871078624a4057801e816b0ad427a85ef114100667148e330a723a7c54d8e8d0a7a115c4388e8d1532006405484550169032e46683d6816b126c34c409b81360e5436e40b19316050423040238b8a1362010c023004205c2054c0a901561dd200dc0b1016a1dd200cc019003605c2039c009153900ee54e80098076002424c805b042501a67468e29063e22ba033ce8d1c520c7c71986c680bf1144138400980ce15f401d8009153619c4546806700b6126452285f90ed205d40cc822b1a721ea420e87e50e9a1dd402f83551d3a15944498dd700d20b2409d40699b86203405b8e15092a12f468784110a2a0b2c29783091dd63afc1708e4d19f2065426388770f82233c034841b1d1a051435889cf00e621c205bc46d0fa2106c1ab40699dd63afc17b8e8d0d6221c46ef8dcb09de190c0d98cab04e1019e02f8e15152e2a340048a9b083a126424a84bd1a1e104428a8ebf00762a2c7148335063e019c05580d503821dd466a8dd71982370c664860109ce095c36082650a0e1f0418488cf0a6a38cc72280691b863afc17082e51c9a0a2c3a08dcb04ee377c438825a80d325242368eeb08423a3407182591c9a22b2033c05f152e0cd454680091536107424c87e51d7e00ec3388a8b00b615940338dc300d22a5c18f8e291c2a12640338dc3092a12f468784110a2a0b7c172832f1a720b2c67c8195098e21dc28383090a6a375c3e082e11c9a3afc775808d198233243a48e331c8a1d0413b88aa80d311b43e88703083612dc1ab859f028a01a444985c5029e2cd45128a2105b62cdc52081ed10d2190438a842d0daa19643348aa9072e0592046ce291d7e13bc016406785a60bd4238405f951a002454d841d06aa3a7424c8495097a343c20885151d7e00ec513831d0386136c6e18cad09de3a347758811016e09c46e5856509ce095c360854900be375c07a82650a0e38a46ef841b093a276438282e10eea0732004ca8d0fca00ec338834507fa26a4173861701962a5c06d85f900ce107452286d3133e264400481a701c20354068816710b224b4143406781b615f474f8a8d0076105434e834505be0cbc06587e50ce2034c3e58447017a073c2d083cb00ce2a5c3f28335047610940c28175087208bc0ae808c81a73bac70a8a970fca330406940db951a0ff46e18495097a343c20885150076105434e834505be0cbc69c82cb19f2065426388770a0e032c70a8309152e375c3e089a90c2e13cc7268ebf1c520c7c29a80db083a069c05580d50eea3354467812d1c66190c7228dcb0e82377c13b887104b5036e1fe8dc3184a125425e8d0f0822145420a869d068a0b7c1978d39059633e40ca84c710ee141c70a83091c522a5c19a82b509ea13cc72684990fca3afc3388a8b1d3e08ec2128065187205d421c822f008e3a3412080db00061aec1c786890c02190c29d8eea834f005419a84f5082a1c4c26a40cb80762a346eb83fd1b86125425e8d0f0822145420a869d068a0b7c1978d39059633e40ca89a90c2e0b9c2798e4d09321f9475f8671144e0c7426d8927102203d45478cad1d1a3bac06581a71d3e07841388d03080201941068599108d034e1fe8dc3092a12f468784110a2a105434e834505be0cbc69c82cb19f2065426388770a0e0c242798e4d09323afc3388a8f195a13bc2ff81e103f2372c746884b01a5029e72680a68517190c210859483eb370c40983e70b95078e10481f481172a5c0f187a30aa2022c1d9836e850f248c4c54269925a0bfa00fc01f04a10986188824084b73bac224830704d209ea12bc4e70d8214b20f0c4550d1207840c5822e84830cd415086dc845f1e3c12d421995360ad474f82a10ca6193432b864b1c9a115442841e58e823bac41641db8546156a0e6ce4d032d070e169840c83830b2424c82d3151e1f2c36887d10e11063618f8ebf1dd618c209dc499151e1b443e5841d0e461f9452285f90656159444981ed07ea273c20d813b028a1d4440185af104e1f520c4c42910d1019e27a8a9a8077019c01d80b78932136c5478811124e032a049c811144e275c2f380b680bf21cc24c894307e21aaa01dca8b0126019c26d8a8f035e34e424c8663195a375c4938811144e063474e8a9b00b610444348eeb0076063454d809300ce126426d8a8f0cc621a44938811144e21cc31f81890526170417d81c10aca053c20d806301da1834546403b9c5200ec70981c309f6126414482d500260b8402f41c39c9a070c27d89271022289c02d85a90096220410b86dc83873a341a9849504e2139c2ff8355097a1dd475f82c91b8633040d281f9109d02de4938811069a261c2fe89d70221017e20d805f13b202842b2804b0db900ee26d8a8f00b600ea049cc25092a12f468784110a2a019c4088a27031a2a6c1aa8e9d1516375c24c84db151e32b413884e70126249c77580cb0386019c0c68a9b1516024c19a8e8d1dd6125426d8cad04e2139c2638a8f0bfe12646eb84bd1a1e104428a8811144e0d5474e80b708361084211870501c6) (ReplayFast.packedGroup 6 0x18454740a194ae09a202cc047151e016454b80cf01a205047268a8d0fca104470a8d391b8632b40ff84bd153a33e40ca8513059630e405c897d10ee141c1848d0309f60cd404d863915362a6402e83551d1a3a747758e291bae1f0475f818d00d20944050862d18490596240816e82832a7419a83f305c6004c0b280e308420a22068c0cf153a016454b8047151e385475f80c11c9a370c69c8191195a07fc25e84111a1e14541658eeb09ce131c43b8507061201a437e88d519f2340a060c33505c60f5406040cf953a2a3c0308cad03fe33e40ca8dc31a7210440c8897d1a0621dc06784fd1b9627843b940cf95362a641aa8e9d1d1a2a7428f8e4d00b22a5c18f8e291c2a34e46e18cad03fe12f40238a8d19f2065428982cb0a4a06444be88770a0e0c2429a853d0a86340c3ca8c251dd602847198e450e821bb47538eb71d7e0c9a050ca8f0bfe32b437e88cf031e006c010886d045230e203ac8d519f2340a02cc059151e018454e405d80ba01ca031c41b0e09016654e80d109f6249c0678a991022289c54d849900c60b9c41988350fa2146c18085d710fe016419a889c80c7126454e80d109f6249c0678a991022289c5468a9b0e46018c52e8a5701be106c47a816d1532204454d8a27019e034454e84fb151a037c20d870508463afc20884991b860d547468e9d008e34e417288e508720a0413680a10dba0d946eb8cad03fe06442738cc1153a13ec05086dd124e012c3ba8e13097a2a3c2ff8eeb00ea0c3461c814111a20e840b54075953a13ec05086dd1dd61ef403a830b028105b60af89d90f1e17b44d88611097210ac3e3842682d7213c0d24141924e012c3ba8e13195a07fc25e8a8f032200a427381dd0aa2175444783a7034a1efc61c8c250949037e24c8a99153a11b447282fb0125018e3918a9d09f6249c31c8a991022011c13487df080604ec0f8816b01be059c4a281e700c61f0c0aa80bb018a247c42e83791396067c0508aa902820e1a0b5c49915322044513853f05c21ca4060815f06f20f5402580a107dd0346546831d019e2a644088a271536126406882e7106620d43e885e881a31264546831d0fca104454d841d1a1e249c0678a991022370c51383551d1a3a7454785ff1dd634e475f815f05c239340688a5d14ae05ac17b841b0e0a1dd46eb816c81a30b847268cad03fe12f468784110a2a1f9439189270c720d5469c82690fbe06442738533128a375c66081f9109e03441d2416d995a07fc25e85151dd6064427383a519f2340a0b5c723124e2a644088a270c2e248433385e70b7219240a7856b10ca218c05d84470f8e2aa4519816c82bf2a644088a270fa202dc2f3897e819f2a7454d8a8d02d6126431c8b0d0a4a2a644088a27151e1c8c18e87df0806033c27d84991532149428f8269124e18e458688110cda04ec0b381f1128a079c37280630f86055405d8921123e217423989cb033e0b7c4728aa91466146447883ad0dba02840af416b953a2a3424c8639161a149454c8811144e3a7454d8a8f0bfe32b469c8e290e460c743ca87df0322100c6128ebf019e2a746eb8dc303fe139c26388770f8212f468784110a2a0b2c28387e51532149428f82690c7239341aa8e8d1dd619b40b3894503ce330403181f90f86213c05d88d5123e089c4e5898b0cb630e436240cf85ce033c419886b0bd1046e39187e50aad03de69c8411066e33e40f9405f9532289c40285650ad9011e023805f15362a7427a84150236298c52e8a5702d6257c33880f682d72a6c54e8a8b12be2a5c19a86af153215341c282ae82372a2c3ca8a8c808f34e402f8a991d1a046c5318a9b153a2a3c2418a8b125e047c31584150bfa16fc24a84bd195a09c427385131b860b2c19f84f51d7e3bac74f87cd1c521a74279842503460a041418e4d0872131c27780470d4221dc2948dcb0dba1a242a4849d02d614ea08dca8b0f2a2a3208bca8b152e177c4978a9902360ed408b8564834b38a40d282e11c99063e67c804282d72a2c3e685df031e247444a405f953a017c54c832b151605ac292805d034e126416984db139e11c40d98a8c83831bf403441b38e462a643688a8b0c561f3415d82f905fa260c153821d06d1069e545862b057624bc04f85d306660c520b5ca8b0f2a2a3202fca9d00bd046e54c8a8b152e16cc2ef8063123903d620b85b280bf1c8c54587cd03662a641aa8e8d1dd6308c24a8cc11992017c2738a8f0bfe32b40fc884f051e12f42898d3910ee09940308dc30a0e3afc24c8a8b0c5638a408d831f066a2a3434d8795130615d429281a71d3a03d427d809b19f209440218c391b960f5c2a4849d07ce14d40cb816b1c9906ce223871c81eb3a7454780610aea2a2c31589830fca0cd454c83551d1a1c8c20884951992017c27385ff195a07e442784bd0a26370c75f8d0f01ea06cc18f8e29092a332402f84e7151e17fc65681f9109e0a3c25e851310ee09940308dc30a0e23546e58549093a14d4687841109322a2c0b5833719f2212a0d9ce4d1bae0e920d3c11f034d06163f283350e46126417087290fa202dc20d81830b8a053c25f81ed02c6098208dca99151624bc31587cd152e16cc2bb85630bbe289c48e856b0986046a0b5ca991d7e0b844dc80b705b219540a7415f82920de40b5815e82cf24fc4918916815f))) (q (ReplayFast.packedGroup 6 0xef4005841b151a18e401c8a9b0fca1dc42c8805d08c2297452b81c9139e129a005c001153a011c54b800300160cd427d803915362a6436884d304060814146846f0c2e00da023c0030e422a6a000cd391872149c0018cc11992043427384c710ee1c8c54687e50c7216443e584470dee3afc54e803915322a6c02e804b152e0cac023800b02063bac71480011c9a1b7c46a802c8097136c0014039953a000c00c8a8c80172a3431c8a9d00062a6c3908a97066a2a644e786d10072002c27d8dc30f96011c69c8499005e330475f80370836108421180e31c9a012c02a8423084212dc2ad805700e232ac05c8c3880ab02543cd86011992149c61c404b953a2a5c67c850d198207dc28982cb09f60cd404d84991bae3854775897d10ee141c3e0830900d2233c0548171012a05f42ad821112a900ee2ad8057042500de54e833509f60bec3f8869d0406081401b815280732a740018019151900be54c89cf0da21f2c338872d0e5e09b4020854d02a6201c3dd81190af60ac42c186630e21006639180188017375c0058cab03fe000c0238a9d0e462a343f289dd0f96111c37b86f51d7e18e425d8a9b083a00bc54b8335025a385469c8dc30822343c25e851505963bac2978309153201740008e4d00d2233c3e08877098e139c1384001866a193c48280e300021552017c4db0005005e38788d48017005c54d8a9900062a340178e15152e1f9420e87231b861f2c0238d39088e330438088690eea1044687800b0a2a0b2c75f8a9d1dd6375c060852f1c9a0c2403488cf0f8221dc2638cf903ed00be26d8002802f1c8c0018a9d002e00663f289dc802f2a74001835f1b8634e461d85270bfe3304664860109ce131c43b8507002e38541848e29152e0c7c29a851f1c9a10446878e9d15363bac6eb87c11d7e00647198e450e8209dc1164019998230ec2938cc919f21d2200bc4db00072a3c54e8061153a016420a80170006006400b8a9d00b2105400184f501be068a00cca970192080c102878a800734e46e18cad03fe12f468784110a2a0b2c3918017153a016420a84f51dd638a454c8e8d151a30e43f280b909ce131c43b850700322a5c70a831f00ea0c2429a86fd1c66391412c800300322a5c18f8e291b8634e465681ff00b2005c61c80b909ce131c43b8e15153a01d437e8e331c8a0cd46e58a8d0fca3a34391841d025a375c69c81ff097a343c2088515059602e427384c710ee141c70a83091c522a5c18f853504b22a746ef88710c0609cc75f89b9005d000e74f866502ea08bc01c80030d123afc4dc867b0b9100e654e84150926019419a8a8d0fca18e427a8eeb1d7e0862017ce4d04b500660238059002e2a343f28a9d1532047c20a85fd0e4613d449380c5144e20442dc831d00322a343f28a9d0c720ad427a83350d5e0d94329865708d2117c323803a80330064332840102ea166411781110cc204f40838477076a04743a980bb088d006654c841d002a017a00bc05900322a3c6eb801703be098c33f40179b8634e465681ff153a00bc54b83350032016467c8195187202e44be88770f823a3428f8e4d063e38a470a84bd0a260b2c28383090a6a14f454c8415034614044db8015056a087c27a809b008e143c28b852509262a3c1198551007205fc00b4039953a2a5c19a831f1c2a3a346e18415151e3bac0b8814d119e00e47198e451d7e1d043768547060e180c4388ddf1b9613bc268854d09c218d41ba86b8806f0b6c1e0401788962a9a007ca9d082a005c00782030c6626f4268402f80322a7402c80471532204420a84f509262a3c15a81a3151a140400a89b70ae605143198617134a19d41a781dd0c721494493813b03e21ef43598439005d006654e851f006e2a5c493852500b210542498a8d0c720c7454c8a271022006420b8409012e0fdc089834110d601ec364879680332a7402c8037152e2a3418e86391532204451387230a4a100c3f28415092602d454e8a8f00b200dc54b851f151a18e454c8c391022289c7098d391b8632b40ff84bd1a1e104428a82cb0e4614940c884e7098e21dc28383091bae1f043f284bb0f9e249c75f804702360ad4726850f0a2e13d42ff8eeb05ce1194299813b0ca601546608099009623440df8251109e00f446788d51396372c0678ddf003102d643580b501a204ea05aca971532204451382b5124e105427a81cb07160e0402d804b0622117c230807b044202d402f407591aa33e46814037806e2a3c2ff8ebf1d1a2a7428f8e4d063e38a470a8d391b8632b40ff84bd1a1e104428a82cb0322139c26388770a0e0c2429a853d1dd601d46e586fd1c6639143a086ed04f60c1c3018813066e30e467c8349109500de54e8927066a1c8c2928059082a13d42498a8f0bfe011c15a8a8d187218e43ca811b08060c7454c8a27102200dc54c8811144e370c54e8dd71a7232b40ff87230a4a064427384c710ee1f0425e8d0f0822145416585070fca147c31c84bb0f9e249c75f8795184a0cd418f8e4d082a3bac714841d00ea04b46e589371bbe14d443880d31c6603e400a84ff11ea033c435805f0442314407b40378876109409182e70a6610e409d89810ca6021c1e8835b006d048e435807b0cda03460918040819f1f9428f8639124e149427a82e70a660ee40b389450622262a02cca9d00b2) (q (ReplayFast.packedGroup 6 0x2a6c54c83551d1a3a7471486c9008233e41f588bb1b96036c6ef8871032e034c7268e3305c2235c493815e804f2a642b2859f0c6a050c5a488c3138a03ba005ca9d1532002c513854d195a07fc25e8c2304e2139c2898dc3151a2a2c34d8c39094a0a3c28e89c315361f344c1803b0d4a15d42088cf907ca250475f8e151b86141c18484990fca1c8c0018a9d161a3bac54d841b1bae1f0401380010022000c54e842108462c347758a9b04020824197808d087201240c28e4c804f0c5c0968183119e1f4403482e11c99002e65681ff097a308c13884e70a26370c5468a8b0d362a745478c39094a0a3c28e84110f9a000c20d8a990aea2a6c4e189830aca18d40a18cf907ca25042838b0d0b3e1b3c24c87d1029e1b2401d84231dd60b8421c8e4d02ba002c2b180ec8017385418480670dfa221445d4003805a000c26d8a9680072a740008003005e032410484f5066a009c3c54003805a2a6c0018721152d000e001802f09320fd2001c003000200bc54e83350d6a343c3918eeb007239340168a99001605a410382090d1d002e54d87211c2a104467c8495032a10642868515195609c46818d17128209946e185070612273c36887cb077a054c40685c519821e6c0fc884b1d7e22ec0e04003800200bc54e800302d208ac000802d093206e2001c02d005e000454e833500062a6402582470e46135c368850b093200440dc82f704de097c23e81bb07b6042a001c72300062a64017802d15360cac005849907e9002e36887cb0f920bac02a40038c5600b454d8a99005e0cac39180030bfa002c01b8055895e18ac4e7858b125e18ec0f786150296174c20780f1112d012e01785ab05a600bc5458039153a0114315802d153200040d389cf0b160c843e4892f014a1cb437a86150b7e1b5c0a7820f025e2a6c16682ae80731784000402d805a00bc54e8a9b0002109434e878b04120a0a016c02f151e0f840164037805e0f82016ca9d005e2a64000802d0d6a080419a8093152d00b601c802d151a1f94000802f15322a7402e8a8f0bfa270c00889d70cd60bdc34e82df090211f446f832f04de097c0b4804b088600dc27488c7126223dc49383ed08be04fc54b831102e60c0c3ac4037951e00bc000803905ee12040088a9d005a1a7433582df11be09bc23e825f073a0cbc2f08e4d1532275c75f87b5195a07fc61c80b909ce131c54687e50e46104420e8d0f1b86017477585fd06aa270c2ff8e8d1c52110c09c84e91d3a1cac46680371d3a05a40ff84bd0822343c28a8dc30172139c263851d1dd60d547468e2919f2340c68b89410a0e01546e1858f1bae1f0449b8069119e385418e88110b7215ac1ee80ee80ab309406a88bb1b96152424e81971bae377a01bce1300fa3094660803680970cd420b80dd152d00e60168cad03fe12f42088d0f0a2a370c61c80b909ce131c28e8eeb153a2a3c0178001007224bc4938c25152e38540b2833509ae0c6c67c8e4d1a06345c4a085070612012c000802f153a081c104868e8097032417d84f11d7e0bdc034847d0dfa233406a88ba807300040178a9913ae2a3c0168247195a07fc61c80b909ce131c2088a8d1a1e370c7758a9d0bfa0d547468e29009605a401c8001153200bc54785fd153a2a3420e802d0096275c65681ff097a104468785151b8630e405c84e7098e14743f287231dd60d544e18e8d1c52059419a84d7063604b467c8e4d122a340c6eb8d170a5e25043e0893702720bec74e84f11d7e0bdc0cb806908fa377c46788cd1b96385445d831d10f603141f5851b0b02309201cca971c2601f440881f10b72309401e81530bce04e475f85e106a618cc74e8e4d1bae07140ee80388097081c104868e808f15940a2402d995a07fc25e84111a1e14546e18c390172139c263851d151a1f94391841d000200bc54c8a9d00ba3bac2fe89c31516308c4c187cd0d36129401d8d17066a250467c850701aa22ec6e58549093a275c096802d0f6a3afc2f080470b1e393409c81830ad601a418e871a805b10446878a8d15161a6c61c8cad0172308c2528d17005e00044e187cd130600ec67c80d5117607fc25e85151b86139c263851d12822a7419a8a991dd617f471489d71d7e17840238e4d0272060c01689630ac61bc2023c20704121a3a01dca97022e25ea01cc1ff097a145428e8271108e223c29784a50612345c29a894102b100de0ff84bd0a2a14741388dd703f2213c68b894104621f0418485350a7a150c1938eb71d4e1bb43a08e451c66233c2ee832d11762334203402f8002148454e400b8dee0672001c00700e5000654e8001082a00bc54b83350016000c36187630d1d000e0018a9d00322a32017c4db0005002e017800b00020ff454e402f953a000c017833509b62a5a017c02f1b861c8c000800b0d5e153400187cb153a105454b8a990c321b4408487751d1a0c7c70a8d390822343c67c850d0a2a0b2c09c84931c52375c2978309198214d40fb84c710ee1f044678e331c8a096461c852708da3afc279869d19920b7c726810d0b2a1d046e5888304b500be26d800280172a740018019151900060008047152e002c54686391536000c54e84fb066a1264017400b953a011c54b8001001610840018a8d0c720cd427d87e5006e16441d58499007500de00187cb15321b440008a9d0212) (ReplayFast.packedGroup 6 0x1ee023875504f2340c75b88d509f2372c3a08ddf108a1fea039c49f00e501e654b8335076208fc0e88101020a05ea038c0711536002454a8521082a170c09c834b084a10e203ac51109c60ea2039c26f087d01c654d8009152a2ba410382090f1501be2938c3880b7016c138406d8a42081c10489c1084206f2035c05d0c6e22c2034c63d0c6e08fc36d867280cf1f8c3f68aa880cb2a54100879880bf114c24b84a280a713e41aa8052803722446e580db1bbe14f4438854301c2006a005c0e9001501764e781570e6e160c20940538a86014a004c0091531016e337857e801f02e4337800e80b314d4467853d0bc6150c3a0882e80ab14d42f1853d03c9014e0248eb700a6092200dc0490e82006c124405384f2011a00dc305008d005e46785dd0036005a027c4bd0a29012e25e851280933bac1ec40479dd60bca016c0290059011657481e2807702e40294039866a135a01bc09d056100c62238a94804b0b94012402f87ca006613884a4801f043c30040098012003c28f8a9c801f00040078019083600244088a2705c212643e8835d0d922a341f1802f09b60b24547402f808203f200cca9d001e10840048423152e0cec071400f80120b8424c846c801330e429380190bfe3304664860109ce00040178a8d12d6385454b89651116221c7758a9d0c7200dc72680390dca34e401d8031076209d422081191d7e0184656852b1b862344427828f10ee141c1848009106a01043dd856b1bae15843e68c25001e34e461c85270bfe3304664860109ce32b4468884f051e21dc0308dc31bae1f0444588350ad60b9c70a852b0a0e0c2475f84990dca2a3420a821b10d633e4349847d09020d5c6e58ddf008e30e429385ff1982332430084e711a2213c14788771b86375c3e0888b106a15ac70a8a8d1286058c25a812100b609fc1eb83611172204c0228e3d00d9011e0fd804700420aac43883671c3a113c065843c808f149c664860109ce2344427828f10ee370c3e08e1510da05341eb816110260114036400f9d3a013c02380050c1d0026000802f151a006401b8a9d00722594443888b0c7200c41d88441007612640248001151a18e40178133126200ec24c896b152e25944458417110e2a7401b8015082a00241558367136e1d9403c807f001e021c14a8373029215340aa81ea8013000400c8037151a2a7401c8d391872149c2ff8cc119921804273802f12ca221c445863900620ec42208119195a2344427828f10ee105c4b5869300c2370c6e585491c2a33e4099893109223094295850706123afc13a84990dca3bac726800900320004546802f0c7200c41d88965093212d402d87d8801307ec0a883d710263874025805b001200a4287808b0652375c21e404b951a18e43ec40498092198c1a3804a809f1264546863903ba00a402d87d8808f34e42938cc90c02139c468884f051e21dc3e08e8d06aa05440a68161008a233c4c48e1d10e2377c6e5893d04a901166f680a9107220dc023403180022a340178045003200dc24c803b153a00e44b2888b0092198c018804b951a18e44a18723148a15f42fc87e510d219f4035848c80932a344a1800c808b00045468943006e0a9402d800c807700dc54e8a9b030e08ea01cc521009d00de0178001153a2a344a18965001a00240008723151a18e43f285f91286148433e85f5153608ec464868c805f00bc0008a8d12860032017ca9d14c60022016c1d5053e05d41d88672804f2a7454d8415046a1a740ed4019951e2a740008a8d1286003400c8009808a0022006ca8d0c720892005c0f30945000e6878411036900060018001082a2a72000ca9d00162a6c0068a8d0c721f94013800100061084211837b15321b443e58b0d00ba106c26d89cf059210c454b8081069608242648087083a0c44230859b0a9a09341bb836c804f002c546800d00062a745868a9b1532273c20d802705a612640d98470804f2a2c3158a990da21f2c513880f1256177c4d084aa801b2a6c54e87230016000c54c8001161a01744b481a7151a1f940138721152e0cd454c86d10f9618e400080030842108c1bd8b0d1532017420d81af035a0034104802e804f1c8454b841b139e0d5c36887cb0842009c31c809f0fca2a644e786d10b120eec075845b128a24fc54c80a1139e1b443e580e50b121ed41dd80eb0e320b5c32e81e714420df2013c02704560804197841d00ae053c0c482ce804f2a7419a87231532060c10e83168017000c54e800b161a0b24547400b951a1f945478a9d1536002c013800d80062a645138a97066a2cd42a680010842108c1bd80a113862c3402e841b035e06b420e800d0412064c46f824d12e20c441598377128a02c40e486d513961a42013c001151e002c1238003153a1084211837b1532028454687e5138632b43918411161a2a6c02e8eeb083612640d781ad083a00340ae834b0412020c46f82511872009c05580ad005a1a1c2c3806f0566132454b402d8242309401b87c70f3a1e8439b87610082052c4038ebf1bae00b431a81530fa20b840b387c305e22a5c4a28970806f02ac056812118722a6c20e834b010609443f2872308223afc0178dd7005900be54c80a10c6a02244d784ad0622056c4a280b0805b07fc25e8d0f0a2a370c05c84e7098e14742528d171282141c3e0893702ba)))) (q (q (ReplayFast.packedGroup 6 0xf40458a950a42005c75f82e71c2a343c24a8411009e370c69d82cb1522330402d84e70d0221dc2838309151624bc7268a970c3e1c340998e291d1a0c7c09c8a9b1d3a0d5402a86fd11aa33e46814017951a2a4c548849901162a542908345153602dc1aa8e9d1d1a3afc70a8d0f092a10440278dc31a760b2c660805b09ce1a0443b850706122a2c01e8e4d152e187c4c185c51bae1f040478e29063e011402a8021002e2a2c549803d01162a545488521068a2a6c24c80b70c3e260c2e2808f1c52370c69d84951982016c273868110ee24bc6eb87c11c9a3a7474683551d7e38546878411009e0b2c2838309008a0ca454b833508da106c23887d10ede07642408077195a1f5c20f88c7010d005e5478cab03f2005a047c61f125e18940998a450bf222d4020404d8c4a0132045ca930e462a2c01e8a9100021894248804d05ce022c19f8a9b11822a3200fcdd71b86308c54588d51b961bf46ef806d003e023629e8e1d004a01bc3a0408b951614843ca8a8c80a70f3c02940838a8a1c1c20987bb026901fe27084eb04d9014e12e8243154d00f65468a97153201fc28f833b052e2a6c548849905c22a4c54580830c9e022c18985ab0a621f4420d842105861cec05780010e8e24bc2db859f0aca09340a284eb100e014c01e874e81172a4428f8a8b00fe020c54b833b052e2a6c24c82e115262a5405787d108da106c044405395162a3c43385d300a50226545892f09f616dc043c24d0b3d020e310861d0c1502062c385bf0b4e26fa03fca970676147c09c8a9b151624bc5498a91151a147c327849915320b8419d8a8b0f2a11b43e880b70836108439d861f1306186c2e385a3029e167c2b286cf049a12a4198880711261d143f5882280f7147c4dc8a9b05c22a2c54884990e52193c23880b708422a345488499153629143ca85f90e76171c33986d900f60cf40d5818b1286184a03dc62b000e0e3203cca8b0ba60b1203bca97063e38546e184951522330402d84e700960b2c2ff81f9109e0a3c43b8507061214d41aa8d0f11aa372c37e85e30e8209dc2a180490446011c13c8eb711121d6c3fb883080e72104547407182722a6a037c31f0ff501b618f853680bf178c47d805e80d715140d8406995162a3434d8c391846340c0078a9080cb1d5c41c88a280bf0964012405d984630e401a80fa80b313f42474053858e2a2a022ca971c2a0c7c02c403f832a012a01ec3e9079e0f3201cc14d054202ca01acc23026e2a2a019c937093a0c8c33c402595363a740294009806a002454a8025151e148401c803300fd00e62108423007100d60048a950a421f240048025006a2a545478247007e19ac03682f705be174419e870b1532185c493837b0a9a204401e81530c6612c40e381c4807f00945478009152a2a6c036869d084a0a0a01cc03f152900d601a8009152a009454785210842108c03683a2806b002454a852100122a5454b8025151e0cd402e8e15001234ec0378025151e30e454a824706322a5c01a8045018e39342788ebf00da01843b78dc31bae00e202ec06d09a501160048a95004a2a3c123806d067900d60048a950a4200d201fc37b047100d60048025151e2a5454d8a97066a01b409c402580e21c840048a950a4200942e88c3907622a5c18d8e4d066a0c7c70a849900de01946878411009e34ec01a8dc305963afc0388a8d02722a647468e9d06aa1b444e7803f00122a542908025152e0cd454c89cf0da201c41aa81391d3a3a342e88c3904be09bc1d8831b1c9a0c7c70a806f00ca343c208804f1a7600d46e182cb1d7e2a3417282df1bae00e4211837907460dec0ae8cab19f20cf41fc84e501720654188897d1a0621dc46a85070dfa0c2402a8e29128629142a2805d00be22c40668076807f2524236842107460dec6558cf9067a0fe405c819512fa340c43b88d50a0e1bf418480551c52250c2fc8a450a8a017c41080770db61c9c0354039866a148454c835502723a74746831f1a1e104402782cb0e1600e467c84e30e56065429784c7061221dc3e088cf0a6e14f42a18049198201ec15c402580122a5454b831b1c9a0cd418f8e150932148403780651a1e10440278d3b006a370c1658ebf00e22a343388207041210e43c589c119f20b0423880b7008a3a7425f84b7032a2a6474680c300ae009439f8073098e0d54122803f00f221dc2b385070612020405580a9010620cc5a78dd70e061f041b1808f119e215402a82db1c5213744a185f9148a092c0344083951a01c40048065152e19c454a8521006a12641048207087202dc4e084bf008a030c0128057096e1cfc03c8081015202ac70a806f1a1e10440278d3b1b860b2c67c8195098e21dc28383090ace00fc54c83551d1a1e2c74e82c10636393419a831f1d7e375c38187c106c6233c242885b00aa04044038e29128617e4522806980d2192a040c5671126053c522816304c20b7203bc56700ee106c073407795320bec0b4833102a62034449403580122a542908071151a02042e883b104de097c01a849905a616ac030837915321f442388083083602fc1a586d108fe0cf41fc8077144e0edc399842f047a0a9c2cd8709095a0acc1888b2d00bd01de54b83df02e6021c1b8836f05b601da041c47b091502060048a95040e08241468035008901fe06182e50e7d) (q (ReplayFast.packedGroup 6 0x445498a8b152e16cc48485ac802b036406b818080272a64545861f130624bc20a8015023e1f241ab85c5116a052c2c082a910b21a14345837f0b3e21a40938a21144a051c0338672801f2a4469d8dc31846125454c8a8b1526004c303800f19f200fc165819500d20a3c43b850700220cd427d83ab0a4a2a5435a84210846014c54d824f151a3a3430f89830d3630e449785ff0d2e0b0c1298e4d0b4615942cf8ebf0c6a273c3678cad00ca1f1470a804306121bf46e5806d0a7a00943a0806f1c3a1fdc66083d6801f370c5498d3b15162a3461c861f130600442928a9900a62a6c009860718461a6c548800f004e23546e58d0f1982006c4098411092a013c16584e7005621dc2838549093a3a3424c8029152a14945468a8b1532014c54d8a910ede181c4a1861f130601342f0864f003216d2014ce4d1d7e00a43128a990c3e24bc43987571022289c4a682e71202258c4ec40299c2a1bf4036808c803700d42088a8b151a1a6c61c8d3b18460cdc67c80fa8033108439d85c680272a4469d8dc31846125400c802919f200fc165819500d20a3c43b850700220cd427d83ab0a4a2a545458a931532014c54d824f06aa3a7475f80131c9a3a34546861f130624bc2ff869704a6168c2b2859f0c6a273c3678cad0eea1f140218dcb0a9212746eb801a80532a4469d8dc31526104461184951a1e013c1658019063e2a6454580110a4a014c54d83551d3a3afc0098e4d1c523a34546869b1872003c273802b10ee141c01388d51b96152424e8055152600442928d3b15162a640298c3918462a3434d800f092a139c01588770822343c54d8dc31b961bf42a48e1503ea1c8419b8cad19f20faa013ccf91a05006654c8a8b15260044292805315363a7475f80131c9a2a3430f89830d3630e454a8d3b1b86308c24a8a971c2616cc3908811144e220465682710032139c147804b0a3a21dc283830900522354127870515222a2c30f802680532a6454b8a271022384c1aa8e291d1a370c37e80550052018c1a94053882a04e406480f480272a645498a8b152a0044292890b068616cc03b82e100fe0a2427d8013084201d439d823704d6014a03bca910022149469d8e29068604e45498a8b1532242c2d9831f19f23afc687806911aa104424a8195051e21dc6e18dcb0a9200fc1658507093a14d454d83551d3a3a3400b405383b2014c4a3404d8686149417084990bc2193c1f981d90a621f4420d84210e760f34240859f079e231c1d5401795162a3434d8c391c52370c6118cc100ba0cdc40980e104b2150c0248249008e09e475b84f9002e238470e81a9009a385202fca9b148a203439a81d30db61ada026c4c119590116746805f153100ae67c897c802f38a418f81a080230044549802b151601dc0088a9910222a4c51380450056158c54587cd002e24d42ef804d1536147c03d8607067618ac261807d15262a2c00885df126a00ac3e68a990c56130c17f856310f221d4142829d0f760c3c25d88bf0fd22a3203ec62f12020a4436787050736106c23c407b952600ac0008a9080ef2a4400084051519013628f89b8808b0044549802b15161f3400b89350bbe2a645138811009a004454c8a93144e00ac2b18a8b0f9a24d42ef804500ee148c4dc4077953618ac26188730a8a18bc3dd88dd03d1013631582b7098614840268607092221cc11a88431076176c54d85e7114501360008a90808b0004548402b80222a4c0158a8f09822a32015c011005601145458405151901160158a951516004449a8a930bbe148c54688730c3e260c4dc8a991536289c40886bd0c5d00ae5498011002e2a645138a950a422a2c2ef8a910dca099c34a8253121a0ebc364891d0b7a188c0484027863a289c54a8a8b0bbe1a54129890d12f60ebc1bf86c901d9005e54c80111516005c0138011002e2a2c549802b0c3e2a32015c5ad00f62a3a013c4051519005e54980170a42011454a401780222a4c01385ad195a2a3c00b8e4d151624d4015803c808b0004548403d9d7e370c68784950822013c13884e70d0214745488cc10bfe00040fc884f1a76000c46a8e8d0a0e372c2a4849d01b614f4012874101c21fdc375833680570e7c2f240279516187c546401780222a4c54583430a3e04e454d8017004e2a42014c9d700f9009e170851f144e2a2c24c80010e52193c3e880b7152a106c2108a8d00561cec30d40178c3e2a32008c017151600f44978a9715262a4424c804500ee0b9c54c8081004e021c54b803d1516005c548804500ee020401382e712922a4c24c892f0bfa205423887d1083601340148a9109320b9c3e88a9300221d1c0db873f151a09f4057808880531a5c12981ab151a00a42d1805704fa0222026c081151600f400b804515262a645488a950f9a01dc41988350f76205425d8a97009a1dac36483bd0a9a0c5a043ca8f0fae1b444e7846d102a106c20f86f30b36153418b4081952600f45488a8b002e011403b88351066148454a862b0f9a1eec25d871c808b12545488cc100b6139c0258017151600f44978e4d1c2a2a5c5498dc31c52000419a84fb152a34ec67c8e8d01361484165897d046a1a5c40a8a8d10ee2a6c74e82530b46141c6eb825106121f0475f804506aa2a6203bc92f092204cc54a86210a42182a010c0811515005e54c8a8d1526) (ReplayFast.packedGroup 6 0x5e27c80471d6e256a00acdcd0a91003e75f8048801b028c01b400795161f5c2c5892f00f1000e00680031526001c5458a8f0fae19c41e38a98801b003c0038a93001a158c54587cd0bbe24d40018671153218ac2618a270255003e549800d00022a42006c003152a00341008a9c801b000c54a8a8b1526001c54e8209040e10e42908a9109322a6451388110fa21914656800d00062a7410382090a421e2a006ca9b02a61b240068e4d03a616ac01e841b0d6d00365498a99000e289c54a8521152212640018209040e10e43e888111536054c3648a8b001a0604394815508361ada006ca931532001c5138a950a422a4424c80030412081c21c87d110222a6c0a986c906aa3a747468d3b092a330402d84e70d0221dc1c88dc31b96152402582cb0a0e127467c84111a1e2a2c06d81d30b7a3afc00b40079516005454a862b15261f3454e8003000e194454a87e51519001e00a8ebf00322a745488a991d1a001c17382e10006239467c8dc305be1254660805b05ca16546e58a8b152a18ac54987cd125e008425786891a72139c02582cb0d0221dc28385490066370c70a8d3915221254660805b09ce1a0443b805915262a2c31284111a1e24bc54a87cd000619c4546800f12861f941a88337001a00c44438813068e02f4053806b1d3d001e54e8a91068a2a4c5458015152a001c00c8a8d1286003200cc01515262a540008a90802b2a7400a800315d2081c104843915322a4424c87d115262a2c100801b083610541bc8a9b00be015c52280191519006e0018209040e2ba421c866b1521006654980030ce22a2c30f89830bf2008a00aca9d00062a5c18f8e291526080424a8cf9032a131c70a8dc3002a32ac1388a910a5a000469d83911b961bf46e18495000633e401f8a9304020654263851d195609c42968507061214d42088207041210e46878ae91d7e0d140228e2f1c3a1fdc19b800e802b2a5c54e8e8d1532000c574831f1c52370c24a8cf9007e2a4c1008195098e14742088d0f1c2a2a44660800100b634ec1c8852d1b96141c2a483090a6a00541aa801900062ba4103820908720d1200cce9d1d7e005a00ac003153a081c104843915d20d1454d40139c520c7c2f1401198462a2c5468c390d360faa007ccc115222a2c546869b00b90016343845a80072a74549800315322a2c0078011000a005400c86070a4a0bec27d80131535006630385250f9a1c8c19a85030c310056549800315321b3c20d800f0022105454d89b50c6a153454580050c0e149418b80138e4629140948a8c800b2a4c00780011521000e5498a8b1532003c3e680111522149400d802515362cbc497849900062a4c008800f0036009454c8a9b0a8a2a2c597892f0f9a176409881150fd61eec0cd40038026106c548800f0022005424c8a9315162a643e685251c9a006c0128003153624bc5978a5d14ae0064303800505ce1f440a284c50ba6010436486350a9a0c5a002c00f002200542118a9109322a2c549802515321f342928e4d0036000c4978b2f14ba295c54d80190042053c40680270b6210e454786e502ba2a6c40c800508362a445458607125e291439a81fd0ef21ddc36d827f005a104c10b819903ba15442c0820b010a00e4154401393ae11b41738021029e20341ab81d312c6020c546400395162a643e68a9115361894597892f0006106c2b585fd13ae16040094003953600ac01487751b86104424a8d0f009e2a44660805b09ce131c28e8a8b15322a6c2a2862510ce17fc0038a450c0e3a3475f8a5d14ae053c07f880d004e1cd402f88191c2a0b9c36d89cf1396133465686290f7207e43d287b510c6213c6eb898b1a72000c29785f9061230ec00f40138c2a004a015c0af151900a654586250e4624bc54c8b2f14ba295c00c87cd0042130c02086c90e6e1b6c31a87a50ea2173a012ca9915162a4c00d86070022149420a80c88037003c5498001152100560078a8b1526006c008862b002a2a340578a8d05c2149454c8a8b0c0e0cec14b8a9b09f60a2449783ab083616dc0448565169200945484027893202da012c49913b1006e549800f00022a4200cc299151500560078a9300220054549800f00022a4200ac525151618ac2798a8d15362914170872315161f343f28a91093202dc49786271125004e2bc85bf029d003e5498a8b125e003c54787d700262a5400885251532273c36888150b5a1bfc20f8a97046a2a6c29281d709f60cd420d83ab0b35004e5498a8b125e003c547858b0fae01e400d8a990032004454889cf0a4a2a3430f89430bf2260c00a8415067e1f244ea861503de004c2e282ef024a1dfc3c085c70e4a0f243c9841700e100560078a8f1532006469d8dc318461254655827109ce012c1658a93098e21dc2838a8d098238541848a8b198207e461c803b11aa1bf40368dcb0c3e24bc3eb801b0bf2250c34d858b00f200440398ebf15223a346878a950a4a2a6c52285451162171c00a8e4d0a7a00943a0806f1c3a05dc6eb8dde8037003c5478a99003200445498ebf198234ec65585251c520cd418f8139151624bc6e18c23092a09c4273804b0596131c43b850715361c8470a83090a6a2a641aa8e9d03f2273c7468d0f0b161f5c5468c390c3e00ec20f88d51b961bf402a80451c9a38bc4878e1d0c2a1fdc36688308033))) (q (ReplayFast.packedGroup 4 0x162c37f88b105de1a2c38a80668023000c54884990535002e5498a8b151a2a64007841b0016000c0088a8f07261f5c54889cf0002250c30f800505a6126423880130a9a20aa009ca930032000c545881d132e1672008ca9109320a6c001400f80060b4c2d58a90800b2a34384800480172a2c0008a930c0e2a62000ca9d1516005c54c8a930fae002c33883c71c2a38a400d831f1522000469d849519f2065400f8cab04e205e44be8877072214a44b78a95040210440018209040e0a34687801906aa3a342908011066e005419188cf00260ff42d58e9d08420b44010400b95162a445498001152a148469d8c23092a33e40ca801f195609c44be887702f2006c18f8017153200641aa8e8d1c52000c5468c390d3600bc20886450ee63854294896f06460b4c1fe85ab12923a7421082d11c9a003c5498a9100022a54290800305a616ac20d8a99002e273c00f801b066a1b4454587d7003213ec126809b103a129c2ec89b70aca166c00e800b00a1003e6878011066e00544678013001d0086726800e803f2a4c5488001152a148416480028037005c54980190e422a5a00bc003151e2a4c5488001152a1484164400b951e002c38485850965003e3a082770a86003c00b82b88033000c54d8a9d05a60d1454e852515162a3429087951525) (q (ReplayFast.packedGroup 2 0x40018a9d00c22a42000ca99151e2a2c03986f5151e000400c8007001500260048a9080170034209400980122a72002c0050a422a72002ca9d00022a2c549862500322914007841b00060b4c54c8a8d1286187c2fc8a910932002c0088a8f0fae0e4c4e7800508e2004c5108a25125e02dc039854508ce) (ReplayFast.packedGroup 0 0xa93001200040028a948003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000008040000000000000000810008080000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000008040000000000000000810008080000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000008040000000000000000810008080000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 79, 87, 100, 107, 174, 183, 205, 206, 219, 234, 242] 0x4040008006000008040000000000000000810008080000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j12.mp hpred)

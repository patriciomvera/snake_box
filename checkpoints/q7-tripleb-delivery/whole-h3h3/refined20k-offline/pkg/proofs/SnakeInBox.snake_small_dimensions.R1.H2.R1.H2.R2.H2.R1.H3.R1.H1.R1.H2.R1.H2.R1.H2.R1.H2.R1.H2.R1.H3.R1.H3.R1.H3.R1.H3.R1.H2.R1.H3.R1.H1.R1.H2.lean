import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433847) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc678af)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1a233c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe5dc4250)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a472869)) (.fork (leaf 0x102a03) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122894)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe35bf24e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c53867)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b826)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbf57723a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xce595242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe6dc638a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12789e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xeddd4254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca31452865)) (.fork (leaf 0xf21d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6589b)) (.fork (leaf 0x1da1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b23542c855)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcd593242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe65c5388)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239464869)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f88e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114195) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f478881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219422825) (leaf 0xecdd2254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1298a2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d197) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xcf597242)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238460881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd2d9e33a)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeadce252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x73066)) (.fork (leaf 0x1ca29451825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121892)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe65c5250)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a472869)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f195) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f47c881)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e80c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10114b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee19c2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbfd782ee)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1622b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xced96242)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe75c7250)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1131ed)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xcad8e240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbbd702de)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe6dc6250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc578a7)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x115195) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10413f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11318d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xed5d3254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x110197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c45682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de33c5786f)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x122814)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe2dbe37a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023fc78881)) (.fork (leaf 0x1422744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeb5cf252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcbd9031e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce38c51863)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135a199c7ab15821ea2198ce7303f639d2197c79f103a1d4c3a8432d934e284a18ec6b30d6206c218dc79b06010c5e3728ab50db90c563f387e914250c4e3c28a0286231dec3eb430f8ece261446e430b883a29b420f43019026227443d42ff8d5a26ac36d42f1903a06c2175c4cf140d0ba64fd8149091606ba172c48b091a19ba171c149082d0b7e4c5896e85bb27ec30b866e85b70dd41b881b8836706cc4fd42d9917622f40d842d58fd61f940e342cf8792140c26542c98c2e22f42fb42c78b3e166c4fb82c5819a0b0e07980f503710b0628284ca857f1d9448988de857b132c15dc307060a06aa15cc303060206aa15bce951d4908de11b8cf2856b08dc67842b1846e33ba157c23719d90a8611b8cea842b0854605429b842a3022147c215180d0a2610a8c04850f0854601421984322ff2142c21917f50a0e10c8bf884ff08645fb427d84322fd210ec21d17bd09ee10e8bdc84f308745ed4277843a2f6213ac21d17ad09c60058bce84df08ec5bc426d84762dda135c23b16e909a611d8b7284cf04745ab4227844e2d1a132c227168908d611a8b38847f08d459b421b965208fc10d8b1a84c308fc58b425593e21682129c9f3055d092e4fd8679152619da047c08f0355091e07589f8847b34143c28d06846f339c0008ce8835f06bc4fd403f93f2039c01f80ec844701ac0314221969e2d442ce421d97a607345ea421997e22fcc0a5c61d13f6052c30f8a02842f2f845248be2842b2ffc0f98c00842717444fe40df977e2ef45c88a411725034e5d380d31751002e0058bb9174e2ea4093800b043e08ec5dc80df16d22de45c4800b047604745dc80df17762e7c5d08b9117262e145bb824716cd049e51f8b7c81bf2ea45d38b5f146e2d82005c24b01be08ec5bd821f16da08dc5ae8227169a049c10a821704320874109800b1d463a8456e400b80162baa109c21315f108761108b0284330874588421784322c8210ac2151661049e1118b3e81bf08ec10f811d044e08d45c68b8f16fa2de45b48b6b16be2d845ac8b471672037c10d821716322c6c58a8b09024e2c1a06fcb2916462c9406f823c849708ec10f811d17462e945c88b9304862e245bc8b6b048f2d5c5a78a3116a1090e5c98b91147a2df211fc23f160a0724583423f842e2c2211ec5e913f108ee5b781f116e1087e08e823716b5047611d823d043e086c10b8b2b165a2c9458c8b1b162a2c2408e8b06847b08d459d423b844e2d2211bc237046a088c59e4237844e2d2a11acb3300062cd2113cb4103962d0a111c215043e2cba10ac219042a2c7a10cc21d04322c3a10ec221043a2c02110c22104463a8474f8ada8447002c574422184262bda10fc21504362c7210ac219042a2c3210cc21d04322bfa10ec21d043e3a7c74e8ad8843f002c573421d84262bd210dc215042e2c2a10ac219042a2bf210cc21904363a7474d8ad68437002c572421984262bca10bc21515f6085c10c8e991d2e2b4a10cc00b15c1085e1098aee842b085410b8e9b1d322b5210bc00b15c50856578821393e62bb2005c9ef15bd00260048a8d001508060048a8b001507ee0048a89001507de0048a87001507d60048a7b0015001e0048a65001500160028a23000d07ce0028a21000d07c60028a1f000d000e0028a1d000d00060008a1b000507360008a190005072e0008a17000507260008a150005071e4fa89f1141d06e64f989ef141906c64f889f5141506ae4f789f3141106a600589eb0011069e00589e70011069600589e50011068e00589e10011068600589df001106764ed800a833726fc00541999376002a0c5c9b9001506264a9800a830f22ac00541858f2a001a0c1c793000d06063c8800682fb1e34003417b8f16001a0bcc787000d05963a2800a82c71d0c00541618c62001a0afc62f000d0576316800682b718a400341598c4e001a0abc623000d0556310800682a7171400341518b86001a0a7c5c1000d05362df8006827316f400341338b76001a098c58b000d04be2c480068257161400341278a9e000a08ec54d0005046e003854b0009046600385490009045e00385470009045600385430009043600385410009041e001853f00010416001853d0001040e001853b000104060018539000103f6296800881cb146400440e38a2a0022070c4a300110376250800881b30ecc00440cf858e001205fc2bf000902f615e800481770aec00240b98572001205bc2b7000902d613f8000816709dc00040b184ea0002057c26f001102b61368008814309ac004409f82c6001204ec15f0009026e0ae80048133056c002409782b2001204ac1570009024e0aa800481230544002408f823a000203ec11b000101ee08c800080f3045c0004073822a0002036c0a10009019e04f800480cb027400240618136001202fc0990009016e04b800480b3025400240578126001202ac0910009014e047800480a3015c002404f80aa0012026c0530009012e028800480930134002403f8096001201cc049000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3912269c8b90c021a9c23c43a7914e0e9c4fc42bd940e140415e44d1940e141415e411f839a05cc0a1811e84e3369c6d483e904e1133e00087a30efa1d421f9c9fb0cfa0fca031c1cb00d2018a1fac5d513f9099e501850104cd0eee00083f4810b072c052808500c50d6e02089fb0af20eea197c1cd06b50c26000832e8583281c18482c0899b281c4c388b712dd0b260e682c8859f0b3c503406786ce29b41b4405580aa019c1b244cb86d628d41b244c5953e21ea25dc191148a064a075c0eb01dd028e0f880a2897319cc4fd44b789a6281a259c4cb140d129e26a8a06882f105c50144a5800e1d1a251c67513f5128633b89fa893f00043a8449b91be280224cc903140512564808a02891b24245014201840214a2064c0c913ed0a060008280890b073408f44838396018a066c0cd13ed031606289f6818f031c4fb40cb819627da016c1c9005906d60da89fa88431084501441f883e280a20ec41d140511f60fb84a680bb000c02e446d88da2812233c467140911ae2358a0488d311a45024479839a17da139c00704e511be2378a0488ef2384500447591c62802238c8e51401119610089d8801300244ee446192da281a225c71713f9112646d8a00887f25cc503443592de281a074c0e913f1039e07389f8885f13345034279801214ca135c42f086a284211ac6eb062d049e13c8127178e2f245df8bbd01be09ac0938bc701be2ef45df8bc90bda2ea45d68b97046a084c5be426b93ee03ec4fc8ba7175a2e5c11a85d716f9049e21f826b17522e9c093826b174e112c21f8449046a2e645bf826907fe0884132823f083609845898a271629112e1358ba7087e27dc5c98b97089208d2093cb91172e049c11a444981522df2223c2cb059a06aa1f3ca0713561ab41f341af93f605cc0a181ae888b27e412e804101cd110e620868518850c3e1878a0081db03b44fc441b88362c9a135c26b176110262048e6888831024733443f84d62eca110c22116a50ffe1ff8b6288671d9c44b882e885b19c44fd442b99221bc464944299b4e21546d444278f62158401a89f6884b1a4c0ed81c7000a06e21f8cccd043a332a1a2cc9f1922298c64942f39aae1fb46ac427190ca284a061c9f7018a28ec061426d92921234501426785561082131c149083d011e023857713f1090e16a83f1038d06de0db89fa8477051439889fa843f155c3d5421d93fa0874131873b13f5087639e89f884330d14503421793f6186c1d94215826a093c0c7411d8bfe180c1278031031d03c640488050361034e4fc8247146a03c2068c37306de2842055cd5705e63562005c217084a085410c822717de087413682670016047410f823b179e2ef45e88b7d048603445be8bbf177a2d3c5a880ab0bbe27da068cb5716d6034c5be8bbf177a2d7c5b080d10bce27e2069cb7916ce2ddc5c58b9f01a62ed2133c267170a09c406f8b9a84db09c406f826d173e2edc0058bd0884b05c460c4217985630a42128217183510961138beb050a0a6c13dc171182d089e13d842504d62edc113826d174110965e6826b17622e9c5d48bcb177e290c5de426b844e2e745cd8243046b086c5c042278436099c5c3421b84d610942138227046a106c10d442784422d52212c3ff16c9106e20d89f9164615dc592441b9646011c592441999b2001c66d44159a26001468a440f9a421e9c691440d881a27e46ea83a71ba510366e988a71ba9102e5008e3b126638e2204ca011cca0f8473144079d0a0804743426f9d1a0024747426d84ce2e2c13783ff043e2da2133c26d080e0884133440787fe2d9a110cb4f044227dc03b8b5082e330346078171140908f6683823d14060ab468244058c361cc4371440393f6070401d81b287ff2d7c0468b6087fb2ef45df85f50be6071a1fdcd511aca359c6ab8d591a9629c46a143f98c361cc417f43f78f4222342aa87aa863b281c4ba8977103a0c721fac2a505960a021f9c6110ce90fc63b087b287df1bb437582d482af386c2198e1c826327ec33981570262071a1f6ca0111c22aec471415793f60ecc0ab867287d7020c0dc43e99b4e36a443443e7940e25b4563897487cb0f8450043e389a2281a05cc36101720d9a0aac9fb02aa056c33843e1931213a450341e583c607940d543df82d60f7609681bd03290f6e116812d041d011e2bc804713f50f661eb83d503550f1e239847b14210f163fd8801038d0f0e3b38883100e261441743c191ba28021dfc22f03710ef603a80c48777251c1d943b99c36245c70e43b790ce21ac0e343b5954221ea106c209145a08321d9c66f13f50ec6502846d14de119a1d7c421149e106a1d6c89b1142284a1d5c2a307020d8a19ac50506690bc640f82f087531aac35483918f3e06c21c7c6fd14250e366238c5c846732441198c9281df03bc4fc438b940a0f241b6c48906b10d7e50283c909160d621aec6150db50cb64ce832c86b717fc2fb435988ca28121abce4d03ee393a1aacda706ee36a21a9c2fb099d0d464ce89a7062903ae4fc8a3301d5023604685b113f10d3e6bd8d9083eb377c0fa8de0868f39bc1a3434d8ece28021a5c3c909950d262e789fc86630cc473c4347866239da1a2c4d514be132a1a1c90714050d063b58a00867f139c0f384d0867b1a842fb433b8cfe1a0c50943378fc22a4c3ef433583ce)) (q (ReplayFast.packedGroup 6 0x27bc148412b93f6085c30d812a8c5b31043498c42894331a4638415f93f6183c371815f094118ae09c81c68c5303bc05c82c28c4f03d44fc413382661b92312cc910dfe324a1dbcda7076e36a2099c14d026620ca311c83702a220ba310c60f0469028e3ac849e80ff01fc051461f94021d9c499812e8c3b1f6c55e87dc8c1731043458c428c0733d41a08cf68bfb371c44b8dc8825704ac25045df8a76155429e8dbf0a7e0ac42ef45eb8dd217aa2f9c5f3140517e60e382430ec217de54887b0821f181c48a844882132efc5de8109021e06e22fac479036117ce15483ae8bd71bbc50945e99b3e36c22f3c48908dd179616a81c70eea1f82098c7bd0f7e04c22efc5431be617442e9ce011c26388a2e8c54b081a0cc427e827b068e0a6a2e6c6ed038d172e6388c848b8b166441c45c38782057423845c18c1e1bac37145bf8ece04be3d5812f0f6516f63b38997105d16ee2ae89310f5516e62cc85888b6f28042bf85868867265c21945b58c0e249c2244317882e0d840a5808d062d16ce156884b06c1062e0c58a128b63281c28282188abf0b5437c855e8223044c0888a108b5f27ec4a382168b5b190c32081b08aef15dc4fd85a78c8a119a2d2c16d035516863ab8771093d167e31e863b0361167609281450909164609281670909163e2ca89970b11163650089970ece126a2c5c63b065d16263b385528b0f280423884750ec6161630381c68b0722c445981b08b031d6c24f44cf8eb2133a2bcc8b10af107960d581e5023d15fe4898915038d15f63ad84ce8af716744fb43e189ce0f8421a45798ebe133a2bbc46714ae11ba1dec9f7049e0ef22bac9ab140515c61548280867f0cfc503456d83de07b40d543d187a60f440d54569831a294c0c74567837a07040dc43af875e280a1f0c3e1140115961278125031d158e45b88b90361157e18a86f305a915566d88db306aa366c6bf8d888aa7220c417455193fa18e438e844a8a9f176c4fe454d93ee033451780c68a4737ec70642af9bde372c15745219b5636ea288cd851b39143e6c28d9689eb35746b9423d847a351a279cd331a8d103e6998d4c87e30fc420744f1992e32aa277cc97196113b615c8c8089d731b464044e998da321a143c28718b905c60b88c3889cb307c61c441982e230ca20acc1f18650a8615084f51b0d0a8613f84f31ae909fe13284191abd099611e84151a9108f611e826504fe0a8467e423d847a34d2132c4e504ca13c466144e5893a13bc656449d884a13b464c4425857213ac64142b9857213a463742b9850e139462f428784fa0a1c624427d82e209f461a42238396004c15c822282e309d40b88c2088171a2c0e98424867b190445981cd0c2e180419e44099152169a203c9d510dd0bde24e82f68533127414c42978a220a5a159c5230565078629181e085271484149421b8436143a11fc21b175a08fc2058bc484eb086c13a8407175d0d5e1ab840889f713ec20444ff86ae13fa2a5c4fb09fd152670c8e288a8f385c71445459c32389a2a1ce171c4d15066fa8e068a7f37d4702453d9b860ad229dcda51b6d14e66d18db68a6f36946da45359b4636d2299cd7b1b2514c66be8d908a5f354c6b4452d9aaa35a2295cd551ad514a61478d3e846f32dc11b4527997208da292cc8f1945146e6468ca28a33323c652451798ca31e228acc6718f5002e0058c548a27002c629450f975a09d210dc50f04362e0a287cb7f173109be73e826e853739ec13742859cfa3a0213dce7b1d01049e0938c3c84c3049c61d400b824e002c61f422784c2308a093c50f04f60a6c1428127044e2fb2287c261184d141e1308c2484df39fc13743319ce20cc2204ce61081113fe72f84088883397422044fd9cb611021abce3706ad13ee71a8356883738cc20d440d9c62106a1ffce2f07fd0ad66e882b48563373c15841f59b9a07d42068dd883eb07d46f244f59ae213ce6ad84199a8a105611e8d30851f340c14742899a020a22141ccff0505103e67d827e847b0a84207841519f208f46844415882a345a207c40f1a4908de664823684ef331c13b4269998a09a21f8ccc104c90a8627882a1083232fc1f88cce8833106466e44f1995213be64a84ed98fe13ae63584e998b613966228287986209f60b88c1c84eb2f0c11f4171881605c4143827d17ca2f0413a417182e23042205cbab080f2dfc5ca4221962a088215bcb13044109be15b826f080e3a2a137c26f1d250ade15b840b080e3a22205c26f1d210d5e1ab8e4b081639021abc3571ca9106e20d8e49081638fa20dc3571ca50ffe1ff8e47081638f21ffc3571ca10ad615a840d1bb90ad60fa8de885630ac42068dda856307d46f342af855e10346eb42af83ea378a147c28f055e08f468842af882a347a147c40f1a590a26144828f047a343a147c4151a390a262078d2a85070a0c144823d1a190a2620a8d1a8507103c694427f84fe0a0c11e8d0a8507105468c427f881e349a11bc23704fe0fc466b427f8832339213bc2b504ee0fc466a42778832338a134c2b104d20fc4669426988323382132c2af04ca0fc466842658832337a130c261051e049c5f4828284c305c460a423f847e0a2413f827717cd08fe0b88c12844309a41ff822104ca08fc130841a89c7157c270c03513ed0f3e1e78a03116a280226ace4304da) (q (ReplayFast.packedGroup 6 0x1a944c5897882531ab44d58978814321ac2bf807b80060e040dc404d900e07344fe85db0bb206c402682d9099d013605089fd0bb607342ec81b1009a201c4e884ab097a12d4261807b0252262c50086490f3e220c3ac85b90ac6195c097412993fa173c4fb857500ee0f0c500407b93fa176c0e685d90362173c4fb88071402158c3af8985025209cc4fe86a50ebe280c403807300f604ec11d814513f6154412480cf0372093c33e42738aa601dc2ba412f825e193a094c75f100e04a420b4249884204a606580e58f46127a057c145082d0286026851d0a3e27f42ed81cd0bb206c4403879f11061d641da80af140611fc450889b01420e141be88691422001c50084d50f6e03943d940a181422802072c92d1252284a057c80705b2133a050c75f130a20da026c9fd13a2147428f84ab097a130c2eb80e50252117c4fe85db039a17640d885cf13ee076c3cf83890d9201cc12483f9009a17742e780af014217f4025404d84121a9412689fd0c4e19f42db8551009a09ca1fcca010ac6034423f857d1405092612483f905b51b26092848484e70874139424984922802050c6270baa177405780a10b6e00e41234389839a06c44fd848b14061df432a8a00825303942eb89fd13a2147428f84ab097a12d4261838908c604a232ac8b708a906d64fd81b5145206da1fcc123090a024c104412987121e9c0e689fd0d9604a42e789fc82531b3c1fc89fd0d4a073409489f7006627f435281cd00e61b240c98a0303b6176c2ec81b105b228044c386090eb61354498865512f104a6242812903b6176c2ec8a010362261c2b189790eb6135424d80cb11da105a367c6cf090a28040ed82488d9715d44fb85cf13f9195647688e68b53177431380c88aeb0494127820688ab1e7c2c043f983aa0764068438982da11aa072c5d713fa274428e851f095612f42618455089e03921a4ca010362158c32a42f18d9627f2124c9fd0d4a01cc4c386d312f20b6c09d857481cb07344fe8a0101ca19242398125090a052c09289fd01a20754124820704221a9411580a107f2280c11d814513f615440cb83490b510396367848505e2039435289870da6076c4bc40e58412081c072809304920e240dc45b78b9e177431380cc8b5300cc4fb43f99402261c3528003115e16dc4d585a907f2100c4fc438987120f1a36cc5d513f1175e03a85d713ed0bc616d82f10ae91b4e24288af140604ec16d46cf82420b6a313c5cf0baa189c4fb43098ee20c22365c7310aa11b264fe8073028a08ec0c9855113f5175e2e789fc85e304ec0b6848483b7176c178403f83b600fc05c81b8815302a42eb89f883031ecc0978181038d076e4fc80f3010203b20e9cc411886074c0ed81b88d8b0e8c360c08b06c1025e0c7809703210266103809904151af607b80f914211ae606781b8872f0e5c3cd83b48c77037c13a848d174d17f644783a710f5177e4fd813f037a06d22e8c1f3038d1586550844a87f30fe409c840489ab158c2c044198b9e27f2143c4d5185a27dc31d8b93083227ec1c68667050d0ade15b85fd0ac2359c6bc8d610bbd089e26a8c2f13f6306c0e28227186e312a29ec2b70ba113ee15b84fa8a0f17f429e42af8ac217f415743ff856e0ffa0fac5fd03e9127626a850687e3180c1f842838c060a0a110c4d50442127465842898c060a22294c6030a51098626a82608d6713541134171844213540b8412789aa049a150c2210c0613541508d9684cb1354301822104c908f611084d50c0608f2276c4d5044213b2212c4d50442109213fc22109aa180c13f8d728d63088426a84188d4f088426a849d19551a7626a8221050d09f626a822104f909d626a822104e9037e26a822101bd0ae626a82210572321a28bc00b0a2d145600585148a970adc2a54357856e0d5a27fc2b709fd106e15b841a881b0adc20645418ac2150229fc5610a7d0ac62fe82b0856b17f46e282b48d2f15846f846958ac237ca347c9f701ea00cc0664685828e1212341c2a906c119f60c7804d03290c4e0d8867d0eb220ba156c70d0e12071a065c2ad062503260658a2501911a063be80a28cff20c455b88328cfb203440781b08cf732441228c928cf30dec1c18a108bdb2efc2f68bbc8cef388c71283b91c16383a33ace1b0cbe3872339c07500ee20ba338c9f7018e28b4065422f80de08bc107466f9a9634bc69b466d866213f41a386688cd71e643ce81b08b531bb42d486de8a27245c21e8a0280171354289800b038a30b2005c261001515865028deb079e37b226acbe1026a2f8a15bc4d514090886110863b13ee158415b46699d0609ba333c4431835199650182ab0cc7122420b46618b3221ac416465f924e24940e34659911e13122dac5b514010dc61518371099512365df80fb177905f60be848c830728043b187b30306112232bca010c0e19563ad83c08ca7010c328c0310059193e50081c70b0e1d8c0c187b28c971ec43d98561031e19264998a00854f0a9c140417d82fa12522fcc2d50bf1177e6bb8d8f1b3e177a2fbc5f70f6518fe13687da85db0bb40dc463d8eaa127a11fcc910df6324a10dcd9b1b59037e10d80df047d18ee15b8035044118de69b8d4a8c6b310434b8c428c67386c4938e1c8097032402580c4838b31040e28c428c63369c1c38da88c5f37f470742918ed2) (ReplayFast.packedGroup 6 0x1e940d847879402244c23845a582de1692278c4f107e11e161b48a3906d51e0616d82fb067118ee3bf81d301fe015a13ec77f13f22ea4246827c88d3192423442758efe09d431d477f81522df23bcc6911a9d0cfe28282fb09ce0bac542833e8d471a8435181b08bdb20b4562883084eb09d406f85ed17511dde4418836815f280c1e882ab015d1dd609a83c08ed702043b545d18702219c2e84773806a1ec23b7c9f701ea1d42360c50b0d811b16155850b0d89019e1ba808100cd1db61348c9b195d1dae1c380668ed30be40d5471185f609da325c36114e60d8a270c7b10c961382346c9f70ce2033444786728a7b1a34252427785b60dc41b38081037109a63018268846f180c28c8c8b046e327c2948cb30a5e09dc1a786910a6a353c2ee8d650a8635e4388853c87e3180c1f847638c0609da293c6030a4d1d76301823684cb180c132423d8c0608f213fc60304fd1d6e15583368eaf262c417415982b210b22e8c5d1037118fe244863e8eab0a74140475386ce0d941d380cb0fc1080626e82008ea327dc019854c89a71854269474f940a0f2423543a98f420ea225ec81309791d360a484228e9718640a586150cae27ea2e9c36b00b20d82298cd371aa20fec2958d790a62363429a8d9f0bba36c42a187070ba614f216fca07100e0b7a031c1eb060e021c03146699b12368429d85dd0a86152c1988669068e13f42068e231c261b4c3838db10aaa1d262148d948943327c1a2842b09411d1e0a88823104206022ebc5d70a2606e21e7c3cf14091cf639e8acd09311d16398867703621854372469998821a64621474398e231cc634859b050d1cfe6ab87f51ab108ee289823a8e7b209441184488933209441183c0892b280c24a8acd0931179e441879b07690bb634d89fd15420bc2055cd571ab202ac176438b940a179c52a838a8d6b1ad42bd471b8e361c94509423b8bae08ea331ca030cc6122439dc095084101fe037807e8cc7198c5014129939a04a239cca030292195a118c23104562842399c25108951cbe38c872f08951c9e6ab83c51ab11c8e30c84788c0732f41288cba824f180c0938717186d049e0938c4e8e2f31046218c2f14b630b2342cd6f1ada202a2f8ca010c121d9c2f7c449159a0f021e6c5ef0be2071a0f1c1e3079a1a1238ac035049e065a389c8830f650b8e501850305c5179e1e485e688eb05bc2d9400d8dce00320e1ca0109362ae423a41bf838606fc50847119b1a388c6cf8e131b621c1c369470f983613946258c4d038a30b420a470b8eb203c424f469583ea15066d68daf08523654287453f80ea081a292cc910482324a28cc5250a3232446498c8914c631f20ceca01130e0f020c5c19d0315141e2838540856b0ad42a04283856a14fa134c269050509861308c4e8c07049c62845418d2a1502147c6951c050a261448603051e3502382c2891a791a461448d3a856337041584271876e1a4434682708d03045438242a7802a0a9a26ac10509a904be403812e8ca7225438545618ac227f22d9c0a70ca516763cc86808afb14342d945778aee28120b3c1670b39133e40284ce857f22c42be42639406140c1314223857e2802006c00d044505a602081688cab207432a42ad9c3638740ab82ac8af320142bc425580ee0952146c34113de0a32145c34113de0a2a272c49d09c91c361e583cd035504be4e6812e8e17166c38545598ab21ec2385c767132e20e2384c3c914051c1e6df82b08e0b1c1450042a787a20a9a382c57f0c0e126a34fc04301dd084e34f84bc815302a410989f689531d9c2dd40ed93f203b451480ee80bf017c52284a88bbb141c29f44a9897e017c09284a900b627f42e785dd13ee01bc0668031057505a605381690ca1015e13e869d071a0714616405380a6015c10546979b5a07d634b8dbd03e91c0e4908e1c80cb0184036820a80b7016c032820a8cef1aac35481b080ff008400f8019077e01fa07fc021003e2efc5de810901fe27dc2f689f88a9328046fb8dfd1c2a15242a583310cd20d1c27e8677081914866ab8a711ab10abe29082ae8e0327f431c87310895017e25484bf0e06017c103824f0e011c0e106870193ee173c4fe43918f420e4237fca07085e29dc25b46fd93a227f2370c9fd1532112a36fc6e1154e1b7a064c0c913ed1be663e842b0def321464d441d9406122c20e8a6d0c9d18ee4fb8b930c75174e34a85d28de72a6c43d407f858601fa1dfc22d077d1bc627384d68ddf105c05d841e8c2327ec3088947085a2ab425146e9940218141e04571902220540d840f993fa17640d840f781ee03e413582c2868b32841a28c7d190910e61e58570847f08fc31281c6855b10e450841d999220ab464941d583aa07645084483810e120a373c0a5014e06aa36ecdb11c4636fc70982b10da71a5470046cf8556132a365c08b04e51b26390892d08c919f603a83c28caf280c24584168c9f280c245841e8baf10ec48b8a02809b01340e689fd140222dc2bd4049809206e22bdc5db0bb206c2177c07500ee154a074c0e7147603a2026c04d039a27f425a84c103b617542ed85d913f206c41778388897b26b44bc43f98196132a1c4c7a3093e1dec3bf84ca85df176c0e685d903621d62139c36714d20d9205ec0bd05de06e2124c08b06cd01de03b857a8477197c00181b8825f)))) (q (q (ReplayFast.packedGroup 6 0x2c28c82891a86353c29582f31aca14cc3cd8815049e17642ed89fb0e62115c20987c7097e07a421c81ab006219440178097008e09dc2d78d7f10bd104e2f3889d0a021e6c2e789f71cb236e417583531afe1ebc3348e0b0826127c30d858302fa15ec33b8479023a0aea42fce0b0cd120d64fb848d18362e4c02b8c690d6630dc13a84150f5231cc27488450fbe34bc69b481d9b4236c20ebcc4103ae310a3e4c40f05e6206a1f8cc69084a13c43d183f08f4b220c3bb8a9510691c2e40e8c40815f386c11d8e1c802b31f4132401398821a2c621400f8026003c057400d8026005400645278f3e041c38542898a4e0a223aec75d051114a6293852886631d74294428586620a1213dc33104f514ce3d285328f8f1e946c747af8f4a3632130c2610f5d049e09387ae8ec732d43b147a9989a1ea2286c50d136e280a3a9c2730ea51e462ea89fc86a70d4c503449f9162127a39cc73914050cfe19f8a068e7b19243c847298e7a28021a6c649069a0cca340c1170d0116a62e785a913ed135608084d485a31e9c168461984a21ca2052c5c913f9018e052806285db0bb44fe430b8616280a2c5c6a9116618642c546a78da61522123c03301ea070401d805c822727e435e8247142104265df8bbd0f920422088c1e7177e2ef4089811104621f1a1f8c6a707e1217664d84ee84d304d41034221844209a242dc38d09d1086e10d82b0832b1dbc16d4193832a28940c94227844e1ea2387c70f0f511ee66b187b890b31cc437048578856326a42ac2a3099521462e68a790ca5213e1d1820a909b21f444d887a83ab07540dc467f8b3221ac33f403f86c200fc06581f305aa1f72055c1f301551f2600283cc81d303a44fc45858f9227e21f6c58507d903a6045825d01d118ee1478e1287fb2e4460d83fd071a001431d4819983627ec61781c51031212e6a5881a82272efc0898bbc908b0cb41198c9a9087130c2558206907b00c40d5483b9b4e36a4419c37d070a28423f7cd4305e61fba418c033032d20b665987629057386c2eb8e1c8ba30e1c2e846838a0206ac15d86829053312c3d448258c5a08fa1fecb9113ee306c1c680570c160ff2334cdf71b2a367c29d85dd140236242aa8d9b0e0e37dc33486d31c3638743198549087a208e03d869684170c1c105482181020e1c1b1435389ce0d4a40ec40b18850a9e15d82a70355206e6b087b8903310541c6481783d207ac0d54815874e0ed2408c0350f55203e5008767110616f44cb86d109321dda400cda71b5218ac1c2837d03a9082e043836084130824522820a8fff0e3463942538196094a3fec38d09d51fee1968c9b071a19ec0e944419b4e36a431885d0868f11041a347f99a72352a2e8c86b0ba11fde6b087b91b1115ae2b5842c8feb0904002823e83e3310462181d303e21a2a28acc1b0d66049c3d782750e1e1ea463b824519661d8c3488d4f0a2a14643ae85290a5e0d3c6ca8237056e18c42538d4b03a634dc15c876c8fe3365464484a119661d8c3488c85193614b46a78caf1aca09a43d28d370a661fbe6a582b6865b31cc196415f93f6057c50143eb84d231cc657832d98fa1be4642832c86d7366c34b429f86d60d9c14f83ea8fc726144bc47df995e09a23edc38d18e6321235cc36b0ba61ae23eccd9f0a7615542ee87070a861b4c7098e23081a19b23ebc1c1009e12ea071c4f901c60daa3eac767130a188a3cece1b0f3a38723e7c30508711d0e6c58d9b0a821d0c6d647cd810203b2123c25b048d0eee1dd81aa8f93022c07447c789b6082a3e2c4db096d04ce376813282f713cc27a417982f605e441b477181d227e231ec7710c791f0e3b3882c8f1f0c34193842e8f0f30b44fd86b10f0d17362cd85cc8c5718c40dc84a79b4e0e046d4417d83d2129a0afc15f080a05f431586da8f0f0e3433380568ecb188c16a407b9b4e36a4318807b076d1d7e50087650f0d127e3af877d093d1a4e3af882e8d171a2c34981c683c704940f142419922090464944a7824a1212017c02f094d1e366d3837d1b511dfe0bd83428e870d546bf43bb85760eea27ec4fd068d1a163bd83368c771e3431d45318d0a1e3c29846698f1e19a2301c78d0efe1d0a02bc78d0efe015a11bc6850f1e08da2a4c78f0a910ade342878f056d0a1e3bf878d050d13d634284f484431dfc3c682208a671a14299434f8d0a0d3a0b8c77f02e10a86342877f0f1a180c150423d8efe1e3411e44ed8efe1e3427644258efe1e3421246b18efe1ac2353c77f0f1a1a9a34ec77f0f1a1a7206fc77f01bd0e363c6838c85731e343bf82b88a2f1e3428b400b8f1a002c6328c7a86631e3c19843478f1e0d1a3dcc6851aed1ebe3c68c628f531e3463047a58d0a35e22e6c8950b79129e01b802c885f281c2538a61085d09fe37585cc84cb1e34342877f04ca13d4290827e8cdb1e3c27f866c8f4708cc63e479d8bae07c432f4799940e08640f482ba865b327463484ea82c7058c196403980720b9a39cc50b0e711e5e300819c8f2b1e343bf86b1038a0e32277c4ef04d11e4e45185e68f230f943b3847086cb0aa41b2413b8ece1dda090c13b02421212290c5211a851e3e3c78a031cd626dc736478f9cd6143473645158f1a318c28a424599160d12120c245048206e23c6cc5718b21abe35789fc8f171b4c70947898f46) (q (ReplayFast.packedGroup 6 0x14046ca83a71b72121c23f8a83049e1d9c054811d091227f455085d90bb602a46a182f318361acc61b80df082a1ea463e812718ee3224250800b0a321d8c144852f069e14043988a83130a15cc72c86af0f32329c0b780310fbe20d438283fb1a961ebc40d86691c16186c15f85830b5a06c41ad84790ca2114410a411d85de04ec311868f047604742168e0b194e1f7c41a870507f6352c6fb87af1036367c6c485550a76366c38382830da6150c7098e23081a0d5c13d829b068e0ffc70f8e0f1bfa07d46d685411b4e129c27a886703e2090411e411d914627e4054876705de220c3cd89fd154217642ed8c1b0d6630b461b8ba901be10543d4848d050e0cb428089fb0e620bcc72c8ca70b2e186c15f85830b5a19dc0d8815d06fa11e43cc816f02390df612786ff06fa137c35e80cd0ee60b543df83348b2f30b463e88351a96206c60d86b3186e037c20a87a9024e31dc64484a10ec61f7c38283fb0f5e002c28c82890a5e0d3c70586688b2700c406145778b9e27f214fc58308aa06c2050c57f0142000c14f44b7940615fc30b86d4878327ec2d6869482bb192423883c102ba0602003c007142510b64c283dc875327f42e789f686871d9c25b8573027616242c9840108ce0d0c2c183a8880305bc0b684d087ef27ec3988a6f0f821f4c2d785770c921eca1d4c6490e7a24543a343438c920fda0f1c16d03c508ee70d8e1d0802208411d433593f6183c0aa842d02c2070a0bcc4e70669057e0af8a030f42164c2c1817882bf27e450187a111061d9c09d883909ce164c2c1815f066b0bec19a415f94061e7c4fd861b0b8e16b417d815e82f3165c3cf87a111060ea450189fb0c361cc42c988270b5a06c4391812b0bf615fc0e3817906851b562fd877f038d057e50189fb07521be43988219025614340af42498a0a09222b9c3e5130a1bfa10bc5ad042e06c2167c1ed059d085e2b98731042d09fe34d827f0da91cfe2fd8478861b0c3418c83668df326140944695940627ec10c85b10a1a1cc410b861b025615cc2c1867702bd1a2613d829a8d0f280c30d828088bf12546cf423798361acc0938c6918ea31c46458345105a1a446a7800b0a3214a4297834f056e08dc6a58631094e34dc0e9845e897b27344c284bc8ce714043cc82bc8c5b09342a645c18dca2a5c2e045238df21f7a1e6cbbf079a2ef226ec6870d12284a193c4dd064d141e06f841489ef353c24acd650f5d117e3ef838d0825001642287fb19360e3400288248867136c35e437d89ee1f120ecc81b0f721cfc27981d909e107561c3837d03a9082e6ff8e0f1c4a10341ab828504de0d1c1ff8e211bee148a07ecd2f0f91036e03183ba808f144434a403f867a0b9200aca01002a130426184ab096a28144fe86ad0a3a09b422f845d01fa1bf44c283dd1406122c244847f13f6153c2e789f7110602a42ea85d913f2158c25e897908721d9c3cd85e7102a00fc22b84d50712032c3db857d0ba6013410587730356194406a80c7049a0344419813a807f1e6c4fc89f7049e018c339868f013215d413b81ab0faa00c4328868d008e036c06a803e818f0334063854d00ee10ca22bc5d90af616b426943dd915e04a200ac01514010b7644e85e68503280c4da87830929005600a8a03140a27f422b844f08be11744418507049e0b741ee85790f3615ec2ea8815015207344fc806302d206ac15d8281053a0b0c07680810372159c01d80330fae017216ec507140a0054501826d089e117c4fd861b13fa1cc43b388830bb617642c185790f36179c2bd86770b5a0b7423c87bf0ee60852283c9fd0b9e27da24fc7c70fb1104e6348c7109d2211200aca01140a27f400a848b08ba10ac2ec89fb0e62115c227845f093e104c2d6449f93fa179c44e85cf110617544fc879b102a1d9c34d89970152127c2b0432793ee0c9c19584d90d7a0322209ca05091215e4705800113fa179c44e85010dfa173c4fb88830f3620543b382f3132e17545d489f901522e4c6a1848b185a27ec72c8ca71c5a36e422b844f08be093c339868f1a5e12fc031824f0a020bec1a9841304ed12fe60d86b3024e30dc13a84150f5231dc246805718e6322c1a2800b0a3220b4144852f0d22353c6b285331afe1e943d786691036352c69b87df0df2326c04582b9075618b40e985d100fd127e128850113ee1b3403186730b121a3c17d835304ee10e4209c1e9107a025a172c5790af5005660d86b3024e28142458c2d186e1bf44fe84890b9e2e4c13a84150f5231dc4fb88830baa27e42468ba900ae31cc645834500161464653882d0512176405489fb0e62350c23f8e2d1b72147422b80fd18d2093c27488450fbe1c146a7852b0f360bcc2f38767102a359444e8533106a352c40d87c705ca122c61685791c1636546cf85390aaa1c1c283850113ee093c2468b931cb2306c6fb86690da635fc2a482fb06a61dbc1b881f500ce34bc0f3824103a600543a142e58af616b430a841305ca0f9426d87bf0d7a1dcc3464413940a12244fe8ca70b9e17544fc8ba905e6122c6168d430826206c41a8d4a8827281437e89fd0912173c4fb845d110617544fc845f089e36e47168ca71cb202a45d485e7113a018c2808c1b0d66049c2458c2d186e2e4c13a84150f5231dc246805718e6322c1a2882d18d213a442287df0e0a) (ReplayFast.packedGroup 6 0x302050c089140a001400a80a113fa122c501816b0bce0e9c45189f904ba16140d6817d023d03064fe85e7114627e4031816907b102866dc8a0504da0014249848b014204442158c1b0d66049c0058c7d0a36265c0448e2d14060ee41798e091a8612440e2816b0ece00544fe82ef085a179c72c88a313f22ea424680df194e13944148c771912327c416828902be093c2e6885105f6139c10c86ff067213e40fc8393072a0304097415f9726015c6398d2f1bee1fc2097c1bf032d02860448a05000a122c501801513fa04bc0f380a1023d04be00a8a050112001424989fd0916280c2168e5918361acc0938c6918ea31f4644800b0a3238b41dc82f31c12350c0e28db905ba179c6ca88a313f22ea424680df09ca20a42508ca7025e173c4fe412f905a2e4c14480570a5e0cb43ef8d2f0e0a34dc6a783fb1a9614cc6fb82b6823f079c2f383a7114615cc4fc825d0b0a01041ee84d08223265c3cd8a0311061d9c44e878303960a043f0861305a9031e01484448143049408f408993ee173c4fe40838642135a002c005025e280c4fd82bf13fa0cf42bd4005800a080428281e70752093c502812f140630b44fd88830ece005460d8db9040e04bc5018083085a27f2041c015140a0ea4002820113fa29bc2478db90a0a079c127812f1406220c3b3826d067e08bc1f284df09b60bbc09d862307b604441e783d507ae116c22684ad0416031c1d3822d010602241ec8031042a02840e140c793f627e439b83cf1406220c1da87a10f3e186c0634111849e079c3b382ef091e12040888883067e188c2c4813b0a0a37dc6bf8e5914de365460d86b3024e002c6348c750a3208cc7168a03077238246168c3713f609b420083b10c9205fc3948d2f105204d4638820f19160d1411582310a5220cc3c6839f02be141404582e106c5057e5d380df082a0e3420987630d2214c427784251726057c1a1422f802a281400281e7075227f453786ff07aa0f5c22d820b13f2228c2f342079a861e6c15f89fd076a0e9c45189f91752022c06f8415046e261435a82ef0b9e15ec1ed80a90d1e19041648135045e081c0dc84b1017108de60d86b3185a30dc3d48ca705e6365411981e71c5a280c1dc8e091cb20cfc6bf8df71a5e08da147c7051a9d08b613980b9070e06e40ea8033097508466d782b084030b744fe40ab81561c9a0bfc24f1882310c0bf822f081504be00a8a0511060ea400289fd05360a84281848708fe2a0c2f383a7114627e4045812f05f60c34325824905520c841bb84d703da1b9c147825708f60802097ca05000a0ea400a8883054216f42e68a8308fe121c4cb829b00ee04ba0f7c2bb0d0602160f7808483170944347412f93fa179c45189f901160e9c3b3824f03ce078c031812f0d0604b411680a7006208440c5868c85432814541800507521d9c00a824f03ce0a6c2b982ef07b604be3b381e70ae60bbc0bc85890276220c4fe81e3049e140c2f383a7114627e4045806307561a0c161816f014e00c407780cd004e178c097429b85ba27f2147c9970ece20e43298077064e032419c83730d7909ee12b8200847b183c37585c084470f641dd4217842e27ea0e5c8530b89064616a85e50ade1872063c191044600c40e583d8800b281406389fb1406186c1d489fd000a0f3c22d844d057e179c45189f900c60f640e480310cee08542ec823a800b031c50189fd085a28141368015057e001417d85d90781001660d86b3185a30dc4fe85e711462ea406f84150f5231f40938c771912128400585190752281413689fb018e1a1c4fc848d002a1d9c4418a030f360fdc6a18d9505e610b472c8db91c5a0ee47048d7f194e20b4144852f069e08f43b38a0307ee350c1798c1b0d6630b461b87a918fa049c63b8c890942002c28c882d051214bc1a7826d13f61a1c6ca8e591c5a0ee4704899718d231c464280050fbe1c146a78d2f1a6e352c6fb82b6847b16243018c85000a1f7c3828d4f1a5e34dc6a582b71bed088e33b823c8323093c4fd82150322070c111868b0ad615fa11ec9fb0e62280c30d85ad036208ec09584b6847716b42fa420b8b66018c0d5418b89be10ca097c34d08cd047654b86e4818f005450283a9091227f41798d431506093c63e8c1b0d6630b461b89fb0ece049c0058db90bce0b741d388a31b2a27e45d480630a02123406f84150f5231dc28c8c89094215dc5c98287065a1d8c144852f1c5a031c03a84e705f60d541b880670432135c69781d3139a10b40f4869109da153c7058ca71a9e02a42ec85630fbe35943478d370a6620ac1208d4b0a6a13c440d84f30f8e13d46cf87431b620ac40fa82b5051e150c709820b055e0a84634845700020e240d583190b25031e502826d09120ea44fe8e2d1a86179c2bb82dd1b72047444185bd0d861b343688767132e16e42c78c2d11462ea44fc889b074e27ec3cd89fd0e62093c05485db0476115c2b1812f020e13542d087b70f961dcc06383490b1a0cd407d8929125a062c29e81c6847727f401f8e0b0ece265c177824f01521a3c550842b05e62e4c2808e59194e34bc25f411d98d228142448d4305e6306c3598c2d186e005444183a913fa179c4518ba901be10543d48c7d024e31dc64484a1001614644fc848d0aee0a1c1968763051214bc6bf834f04da27ec7168b9305ba))) (q (ReplayFast.packedGroup 6 0x11742e789f7131627ec0b580b1098212d428e8a85111e02a42fe830108de176c2ec804d01b206f40e0856702c212fa06cc9fb08de27e44c58807036a0bfc4fc81b502961e9c403888f076a22844c589fb0d4a000c00e86270066100c01d805d01d603b410e82d701b204cc04686e5046a0e641e28243073a0bdc17a81f70932280217fc225027e28041ee8a02844b06d40a589fb037202e40468087044a06ac01381b3043a0bfc25fca03075f0a8c1d74499925a17aa1f8ca03068a2802006c08700190bbe02681aa8477112c2ec85ac83131a940d885630c0208ea089c64908d5038e2e780a913ee093c04c868f0371038641788370d8e12640c4849a8163130425f80b109aa12d44fe80b30002220c40386b50baa27e42658341063e03843d28757131619fc2ec857b0bb61e6c40a8361011a022c07189fb022605ac501848b140222e40ae874e822722f409440e393fa190439887450d761582070c4bf098202c426a84b513fa2a1428f851d098612ac0008883100e1ad42ea89f9099602fc2e789f70bb215ec05485db0682093c032879b102a0d84046808b0e9603841a28a0081c30bbc50189f913ee17cc1f8856701c604fc0dc82c3006600ec02e80e102250bbe4fd87310db625944ad823b05de09a226ac3d513f912fe5008985100e27f4441876707aa173c3c9879b13ee27e440a80a9049e0bbc3478345098212d45428a030f9e0aa422e84170842025435c444d889a281a25ec6fd139a10ba0d7c9fb092601140d7439f893a27ec6178c37073d12de6388c8b094112ce00f801901020b6c1b342f985f20aa426544ad8556174a1d7c6b9075d12a613a849d186e20a463982b910ae08821e5ca0305520f2c39c449185521b02247c5ad10b11166711840d881a116221aca07139a201c21a400790ca20cc4348006842b350c382821489031fac2ac4111884a0442237c9f901e61f32232c9f917521234358445b8dea157a100cd2f0401116627f866d09fa274434444139012163a1f8c3c90cad0f9e3f489410fb90d0e5c989f713f22ea424683f0844309d424e8c37105210541c6841318d2109411087a309dd0afe1a18a00840f1404155884f088d036e498820e805b00b42ec85db01b60f3c15f8a0307ce081c2e789f70baa27e4166806307b10afe01683c9140e280440386ad0859036e10380db100e11143d3888314021d9c3e085f681b7281c10382bf059a176c2ea89f90b9e27dc06d844511061e9c50087670f8217da226c50305d5036e07881cd01b510b650389850ac610d21eac80305b90d16403842c843f0d3c29a413d877e04f2103ca011262220c3b384930baa27e41ea82070556280c2c5821f06890f5602283a306b50f060b5856703750d6623a81aa865b1c941e0402d939a281c1ac83c9140628042c5802d0f4e24c44418767043e1ecc3e08444805b2804498879b139a281c1ac832d10e211344fc804514020f5c1ea8401041e27dc27180630dce0f64150802c889b228c196c32d11060ed2196c9cd140e0d641e48a0314021d9c19643599402273450389d10926220c3b3893106b21e9c16682e10dfe15cc273844d0b16087c22888370b121814394435993a2124c0b58358889b11345034451843e0282226ca03001e19ca0d7c25d035d11163d38883076910ce3b38985041e06042ab85630dd1100644a84a88687265c20042bf86820afc50383430f4e201c44183b50f8217da200ca01126217c21fdc8950aba0cca1a1c2bf140e0fec3c8834307ce22f445d857a8687124c4fc83a3008a0d0450182ab06850c3e50089310bfe22e418743fb857e273450343f79406052432743c1912627144c084648137026c1024297827e0b0a148c32501b20a5c148434391060d0a1ddc25d05d10ea6324846e85330a6414542a182ea0a821a1c2e70f361fb42fb411393ee27e408986bd01b219c209ec13d0451059e0f48166857f28042ea89f906820afc3d3893111061ecc1a189f700c6111c0e6821f0f820ed21cfc1c510510afe5008493068217544fc8045074624c4441835b0556280c2c5821f057e15ea157c9f9008a0974157439b8e5a112a1c9ce2d08190df62c581b086b70b9c3cd87ed0f650d5e3818e1a869301bc066429787320a5c1cd43458bb6176414f43438f4e16ea19ccd8b1bee1d0c6cd81f51b661c1c14186a6866b280c2808664865b2804498858b043f2b1440480f10722087a193c1e70a0a0baa170c1e903d6111a16ccc710dee1f7a164c88307222052007ca030a02003a158c6ad0ac612f2157c9f907461612150c17303550a6e45d859c850b326c3b140a581be09d45d480a517250a0634884f6842b353c10a4115822a181c13f42159b2a085213ec72d0dc509b61368a0484df27dc5c9827c847b359429942379afe143a118cba9045b0fc4276822c845f00640388780845b10ac27842159a5e0bcc69b8d650a661fba107c7670f55082e3b387b4840f1e6c3dd87b28403350c179817a83f318940eac67b0e15072e39882511542112a004c89f13661d0400441ad938a1c84225417f850a09ba0bec08101dd058616c812882bf173c4fe4005800a28020acc6af0d4a12ca030c061019904be013802901d5047e398869b0479044621584ee818311240b081588143188c0c0883681130e040ea4005940a001404480a108b2) (q (ReplayFast.packedGroup 6 0x220c5008985126204ec3ea843281c70e9c44e836681ab0d0c278867b03a502c644e831080bb36bc0fa404d889e107a006ca010f36003425584c313fa1bf440385cf13ee093c026800d0dfa27f440385cf13ee093c26084ab096a130c03a8099015217544fc868f1106205402e88830635017613b8a03068901361e1898511061d9c03b8777098a0ed431185db0bb20824421818713f2158c12a81350936168c0c2819b080e0ac4436806d0702038a017c06301710056127853e801b27f406a89fd1402003445b88b90af5003600a8341001a19243cd804d1402261c0ce860701ca00345008987016200541a086490dfa27f42e789f7009a1a944bc813308e223bc0ce8601089e114c52a84c1096a2a1402e80a7005e15ec32a838901960dd42eb842081cb220c05040d58baa27e202ec4c1096a27f40de83890af5013650089fd12d2067430081da801b04cc06a8015098212d44fe85cf0baa27dc4fc800d13f605ac245804d01ea03cc06280bf01d901364fe85d5001a27ec2e789f70152013423783a7100e179a026c9fd0b9e17544fc89f701620134072804d026603544fe85d513f200344fd848b02d6173c4fb85d90152176c00a80b1098212d428e8a85006205a402085df00ba27f42e789f7015200c4127854c80bb262c40388830f4e27ec1a081610aa6205403b80d90192089402e801d0521039603181aa818b27ec2b381b9027e06d2044c14904ba08a2006c88313fa17544fc85d9015204cc06a8015068202c426084c3100e262c0068757106e01dc241817d016202a44fe85d513f2201c00a8341001a1d5c03b898b106e173c4fb85d90bb604cc25a851d0a3e2a1401880c5070a0224500803f0ac6072435e847f0862107c210814b019603940c441c9817e27dc06680c9049a20cc23f81d108620a4423e4089870e02fc4fb8031058602240dc80c9006e0a4402e40c58982201c00a8341096a03120bec1ab039a01343c488150ed503164fe85d513f217642ed8a010ac60e2422b400d900e27f42ea89f90b9e27dc2ec80a90bb600541a086a50162130425a84c30dfa00341948325063e0324079804d140206ac2b180310e620e2406285ad0e6503be4fb809701dd04ce4c58807140627f42ed85d902c103be161854c81db02dc26540d593fa1bf42ed80d5140101c603880c881ab176440986a5135a021a044c385011102e62238358810f261c2b18978802b27f405884c1096a147428f8a850dfa021c20c80150f4e117406a8807131621342ea888305ba179c40a88a101da176405485db13f2262c40387a713ee1a940138a01027600fc2b18a0312f202e42ec85db0ac61d9c441898b100e0234045873108ae188429380a1019624a449685eb062d02e61b380ef02fa15f41c286bd0a4e10c405c830a81db04cc076417d8c5227e206bc9f901e605f206ac01508c611743d38087083227dc4fe80b1098212ac25a851d0a3e2a1437e80d5039200940148027100e17544fc8883102a035c5008759053617642b185810712032c1918319082e10842d480950f01035e4fc89fd05ba176420c89f703ee03d4500803f0312280c0a5837104ee107c21b80d681ab035440340d793f210644fb89fd03ee0b0c2ec80d683ef10644fe86a50a9a034c128821d0475035626084b5098627f42ea81f713f200340d58883009a20542594015810e10644fe80b1150a1e6c40385d501aa262c44185e70bb6176409985a504261d6441b86231402158c2c0815d0f6e11ac2fb8014842727f422b8a0081db27f407681ab039a15ea099c9f900c627da076c9fd0f36176405485db05ba20542ea89f90982130c083829b0eb20c4c501883700ee1dac24182ee81ab27f440385d513f210644fb80b1098212d426180ed020e04141098101020a041c3cd85d513f227dc0b780a70ca21d641648a010ac616041c4813306460c6406a80c8842707dc00681ab009a0b2425940ed8f3627f440385d513f2021c20c89f70d4a02c426084b5098600342d280ed11060b742bd8815015207343208367035600c432881cb01aa15320fbc9fd07a906f6261800d06ea0bba0d9c9f7014e00c450886bd0c5904ce065877b0c9503b605884c3083227dc00685a513fa147428f86fd06ea0dcc02686e7035600c401782db0bb2035e4fb89fd0d4a16b43988551089609442a6809708e61af205cc14b03122802043c0b1098212d44fe8a8513f605ac403898b0b9e27dc06b88830bb602a42ea85d913f205a43cd82dd102a11bc0b0804d01b2280c0d5848b010e06d407680b9052d035e054880713fa262c06b8129117a22ec2bd40d7900e27f406b83a70bcd035e06b86fd100e27f42ea89f908ba173c4fb898b13f605ac05884c1096a2a14237804d0266176c10985d90ac62802099ca0313f627f406c81b5027e08944fb80330c4e19c206cca03037a07041d7856681af036437e880713fa1e9c2ea89f908ba173c4fb89fb02d602c426084b509860034099888f063202a42fe830108de0d9c02681ab004a009c06b81bd038209dc1f840d78366035c127854c826727f440385cf13ee17544fc89fb098212ac25a8133037a07043c080710ace0b741b883f0826727e422e89f713f605ac25581b50266013409b822e8267130c4fb89f9001a02c437381ab004a0ef206cc6fd100e27f43d385d5109a) (ReplayFast.packedGroup 6 0x26a270c3dd0ffa03fc385417789161d320b4c17702d227ea26dce1b12463872256c5010959135e11e804f09310f3611a83cd1835110e616844289ab125424e804f8a42352a01cc04f007113163ff866704e90bde403880b05ed0a6e32084d281eb27e407a829a846b08d441487a90e2e0dd2178c69b05e10e0e42d876d08e208cc251437f838a20a21bcc1c50ff906fe089835a836b159c42a856706f20dfc0df4153836a054c1c1856689871e642b944bf8a020aac42744b585f612d225cc2fb0a02205c2164353940e14041a943e3905a0f8a25ac50303ce10b2218c9fd116222cc2bd43db86ea1ff21bdc08b03c61a0a15ec1e307b60af4161812e84f30e9413c415393f606d4218837906f6159a0a7c14f02a617b2255c3a7113a0a72254c76711061eca0c8c89d0321128e63e87fc89431cc436d449f8baa27f21e0c48b0781037e06f88290f521c5c283444388ea30dc3d483cd1836141a21ac2750ffe306c2218434878b145c1e2447788ce11ac28c832908ed034606889f682e311d40b8449d9ace1eba24dcd670f8d12666b38532892f35943e343438e0a0d0a247c7051aa1120e348834288fb1a446a84471993a1f7a121c24318e911be1218c768017090c0054127824e31d2235c12718ed119e093800a80af015c27443dd80ae13aa13ac05718e508d613a84e4835309d424e40df81be13920d2c78507b906860d281a103520c543cd85f6842f1aac35482168147041c0514111846a0442091c17302450ef62e789fc810b0214503439f932a1b22164c1050591007e00f89fa86370ef450341d191660c6a0becca704ea127409389f91752119c246817d08de1d7434d882d08e2074402b82f118350ae64fc8ba9091a0ae20e8cc2f13f627e45d4848d0f2902966538c2f048631f40e880a50eba0e7c2354303985e090c113846f194e1d74416830308e10f1628c83c488ef20b43ae43c5878a1d72235c46b105911d606f849c88e331dc6398244865331f4215832888df002c63b851888d731dc64484a088cf27e45d4848d02e1074663e800b0a3614642158c6918e9073e40081cf03a220ea1aec73106b90eee1dd830a83b304d408540eb9a86352c69781d88087010c075446380ea139c22dc1e90ae90d3638a834d03250bfe2fb82fe818b1cd406244598a221502229c9fb128e085a224c34514010f5e4fc81b9058600dc07542c1900e0b0209bc9970f85048e091813707ae121221bcaa1089508561798d431a5e1a446a78d650a66365410a8d371a96206c24f89d113f906463cd8190886b07144fd44338b860282218c9fb037e05ac0da442d89ce105e1de800d0792135a20ac81b0f7214842794403836e1a643fa427d940a05ac13040c5834609f418a401f82d6008c00f801b091603121fec5cf13f90f6e12783da8297052c30d83358e120cd21f8ca030e1a19921f5cda710ca36a2192c2fb06490f8e1a18d2f0d2107760ee8678844b1b4c112427984be09e21eec3690996023428686da879b27ec616844306b10f1625b882c877b0f8c54282ea877711fc2438a10875f0e9c451877087331e1c27543958d7210821c7c79714010e36008856c870b0e9c2fe86f30191059e1e98166868714ac29685211a9d0a762808710850f0a1c4fc85d513f90a1e143829d1752037c3878343183607141c6815f04dd0a1e14e8ba901be1c3c1a1881913fa30b460d841507fa12342e78286853b17544fe40118746022c1528010817f0a743aa80bf09950dd613a8414822b1c7c2cd89970229068e3f487e703460e3c2af43718a1a08621b3c0f10b990d6661b8828869703c42f34313862628021a1c1e7194e0faa126c0770cf9042e2f78a0081a3034416d824d02161d42196c4b90dae128a007ca03092e003a194cc89193d0c9e6a182f310950c9628086f085ef0bdc503431b8c1a1cfa189c471154a11da188c931089103de07b8431086e1af20ecc81b03b23562181c0a510310896709854508b105d64fd817500820892180c5d513f90bfe3b987b30c9215a2133ca0309120f2413342f78a020d2a09cc6e302721b6a17ac55701b50bbe324826d08d90ba632483b085bb00c42a642d78a020bec1b842cf884e025a164ca07101a10b2158c2d5066d0a6e01d80d2852f1e9c1af4291940e201c216420f9106083a13dc0cb0eb5028e33580a283b3206c0ec87f31aad0986502848b079211b2038c9f7058601c40dc41198912281208bc119022e12341e689f882530f3c1e48a0114062614403812913f9090e1308c41024e1acc60d8a59188508864448398809314140244111822208820e5c1cb13f908ee2fb84e0846b1a7425440ed8d3a03b208dc48f13f9045608d8114845f19cc50341a38346116a112c3bb13f5084e1938a0684130e5413d410f821e28020fbc2cf140d06b60d689fc80d70c0c035411d823a1b8a0e4c935065906f6166847482fb05f41cf41b7803a00640e9419d8046007c0e9419b8a160d8a05ac72f13f9023e05a802b011d01b6150835e80b301b402c8228831328142d28186810b261421a406b80d6021200bc9d113f9004600b8011057614141b041878c92119a0c2c5c913f905f641484430e1d05a632289fc82c31cec20b404993f60f2c15089fb1406122c0a482e904c61bbc0db809f009104ce50182ab0cc503b625487de81cb))))) (q (q (q (ReplayFast.packedGroup 6 0x13c50280fd001e17544fc400f940e05ac0ad83a3008a280415583c90a02122c441876706b6081c0a2800f084610c448b8312809f280403c8a07140a36e428e851f0dfa34bc07e83c90a02306c35984671cb20a5465380eb1a860bcc2ea89f91752123412e808b01be11ac28c83310a5e173c5c98275048a20b43bc823d009e27e412e80a901ea052450283c90a02122c0b5806b05ae04fc02080d1039a07b409084ab043903460d582f9079600fc0a9404f9afe38b40278d3702ae059c0684157940e0a1c22681ff0111013e6fb8d9505e612546cf85390bba350c5008767132e0c9c6a5804f1b1208cc3838d9b086200fc3698681003e208c2a440eb8baa0aba068c307101607f203ccdb90dfa34bc60d86b308ce071472c8295194e365463e842b0a360cc403c8d7f01a2350c2ea82f313f22ea4297848d01be0d3c2358329105a1de424a8d9f0a7228042e78b9304ea148c69b83271a9638b419c8233040200fc617822c81a3281c07e85d50556281444183c9091605ac4fc8045074628043b381bf040e0734172800e80f3329c6978c1b0d66119c63e842b0a360cc45038a051b72147428f80fd0a02071472c82951b2a01e46a185d505e627e45d4852f091a037c2358329105a38b46fb80d114020d541798ca71a5e1acc2338c7d0856146c1988d430a5e281c2ea8ba901be11ac194882d0ef208f429a8db90dfa39642e7803f172630bc13a8271037608b407582010312367c19c40d19c1602a42e78b9304ea09c410a8e1b1c3a055c07b843d01a20be412782dd097106061ab84db075901e65038a050a3e03f414a825b0556281c17d83c90a0205ac02281bd0746213c16b86cf0966159c190831f06de0dcc1758223028a01e40c9818084b717544fc41938326096c1e34187938e061a104c47b041103f62ea80fc830b061411340fd940628041dc8df7085636e460d86b31752037c235829513f2123470481c51cb2329c15b8ca718361acc5d480df08d60a541578329105a11dc63e89f9140628041dc8df71b72123470481c51cb234bc2418e2d0b9e2e4c13a85231a6e123c26b82610bba150c2068e231c261b4c383804f01fa08b401f8c2e856f350c1798e2d0b9e00fc5c98c2f060609d407682b90a5e09141428214844b0bcc1938d95047a125c0278d9f0e0e14e411242b39402265c3af857f07d90a562e789f6851b1f042fb427180a2148a027cd950aaa013c6cf42619b2a14e429a8d9f06aa35fc059404f892e013c24d41f387d20fac0f9425f9a8634dc6a584830ef20d3c6fb8d9505e60ada129c3150ea502b66fb80ad140108ce7058a030cd20bcc40d422987a60482056c79d015908762ed834a83fb179c1d383af00821a0a0f9c4dd04e102b622080ac83bf350c14781de81d72e4c11a83750ffe148c4fb8c7d13f22ea424681bb09da03aa084cc8504ea04243ff41e58e320e6a0f0cc930df632420efc2f3092906ee6978d36831334bc07e840f0935061e445839e827f27e416b80d301e60b0c09f83c0821306740844181891605ac0dd417987461b620adc64904c1055632f85868263352c06b412f90b61392085c4151b1103fe61b837e81cf1a9450340dd838a1ffa06bc81b0935031e147849c816734dc05940c18ffe216a059c48f09a902b62a184e880b30d1c71683fe80a3079c19f402b911e21ea014c05900fd009e50381e707aa280416081790dfe0f9409d858902a201dc3b38df71afe1e4c4fc808b0a0a2ea42f383a711060bcc3d38e591b7208cc5028e2d018227ec6168027140e079c1ea8a01058205e437f83e5027616240a884df0b620c1418387930bce220c4fd8947005613440e680290c721d9c3cd89310bee11443df83f28053281450087670bce1e9c2d280290c920ba423682d1015a0012014c10b0f6606040ad87bf0c21009e5018e0b0756031c1668029004e34bc6a180e7043a13bc0288ca7183602cc3d8850713ee2e4424085e101fe19d45df8514818f0e9c4fc8a07140628142d8830706f5030650385b1060a0c1c4fc808b0a0a079c37f80c703ca09742688073016f07f411440ad85a60a4c146402b93f62814500876713f2022c0bc83a711061e9c0f382c1059a00ac0148027025e009407380ad043a097c27780510f66192423684bb000a03741468833052a0da415980b70822094a059ce2d140e27e465385b1060a05e46bf8063091a022c2828ba9074e28043b382f30f4e39646fb82331406382c1d582bd06f6078c0598a0507921f0422381890f6502ce2cd80c70052009c6a18b93185a131406b80af0a29014645183a7058205e444185730c461f943e087bf05aa1ef4098816903e605e44418623018219240c3846d000a02cc14682950526078416982d1004a00a4013812f0976039c05680510d16077a060c1550181077e06e81de89df27ec31c85f702631f940984185830a1cdc5c98551183608d2262cc2d13f6110c35884c489d7201c4bc449d8cde1272274c6dd08191396119876c88b331a41c141f588b207d220fc0f7083d0896141822489c70e9c2f3434993ee03cc1a4447d885236546cd43d78baa27f20eec9f9014e0f5a0ebcc411886075c0ee81d281ff110c4fd87ff098a03fc0e9444b9a6e11f2188c31114010da61b18a7706d1062e22586e103150bf669c840e813f0bf43b4409b813e) (ReplayFast.packedGroup 6 0xcac0e681ed02da087411484aa8657280c04f81ab063e0654154843908ba0582185c08b085e07dc3c783210656164c04f40ef940605bc018854d01de0b0c07b844f02820c2a1d7c32101c608721cfc3d513f90bfe35b86cd0245031e063852109290916337824484db173c4fe425393fa003c39889fa83df022c0f741fb82de022c0fd812108da11cc0d941fb84da11fc24381b303f60dcc1294281830a0bfc140419990f620dc0cc83ac808727e41d183051406099c19a80f7028e0aec373804287370acc1ca4307860e05fa1ccc5430f1606241788281830605fe344801702fd07ce0118d951afe03f441684830ef20a0417285dd0a860624344818305e21e2c38383950bd207cc07643958c6e069a18dc56d082d09ce503808b0a0a0c6c13940c98152173c064431b86420c6a12fc1d51725069e6ca8d7f04be069a1c9c18305e20c041dc8e0b0c5d0a9e25f82a68417156c10542b98fa60ae21c7c507018109fe1128c2d13f61ac413f4383913a1e6c441880310f509ee16b850105f606dc0eb81f10956132c3f2827a86ff27e40ca86ce852f2ea42218c2d13f6119413fc27f0cce1f6a08bcc2d0a0e0e6408b82968213042430587da86db15e42bd410f940a043c17483cf07921a04501410f821e16d4133427193f60cf413842799406281413c836c86f718fc0b043799106165441c436b80261c2c3b088210ba6202c3d2430f9b2a0d541b540e5900e0c3c1c880e483cb207423e81e486cb191c2524109974e037c08489f886bf0be40d543579a860a3c199434f8eda100c06043478e0e0cfe3c582f08327064c09ec20908dd008e07f846e8037008c00d81e704ba1414045813c864b0f4419240c1818213942518470867317a4214433385e60b7a193cd430ff20c9a197cc7d0b95042e17e810a864f0bcc06b431385e60b02183c1830c5e0c0217fce1f05fd0a5633b8294860731a402b42b7815e0adc31742098352082411240ff888611d407f43019c4a0e4a17fce2508350616711818485e3388c1c942eb9a72123a0c4ce2d031108f671684fa837708f40dd42e5869e06ea16fc23d0a69091624c853481fb03f412242c19036362a11dc01d0bee08ec38986490ac9015e1608056852f138414b42dd85fe0072157c2c1055d09e613c8a0285ab17544fe42c986f20e620adc15b13f90b060758434840f0a2410342bf878a081a15ec9970d250ae63e883b2852b0a540d840eb81d60892098cd3702610a5e4fd8c2f052d0ade318869680fb0b3403e8446856736541aa85e880fb01f41f842af838a116214bc1c507b50a5630a832e8523281c1488460803b27dc2e789fc8033007400c40898116142c0444291959e10fa140c2f3092909fe07e8c8484f3142c1668447028e0fc213ac5ab0dda1b7a10dcd9506aa086a097c85d0c4a04ba138c57908a500ee0168c1a8033006401d4261836219dc30a811c84bf366c17987f684670784292807a83f3185412541f383e6310a027c04f1b1107563b3893107f504be6348c2d13f621740ea811080af07e4119812f0cce015a12dc1ff0a8e0ee4705423389ca07e663e8c850eda07e41c1422583520f3204fc1ab013e0d9210acd7f014108260e2835881d7071407541fd9bfa07f2103cd4305e614ba0ffc6d30a8907f63698e1483cb36846d941bb9b3e14e20d3cd9f1b65002e005851a8343119c28c4193801614620c4ce590a95061672c84fe8307396427e417d939a281a062c0c5140505560aa8a0082e32614261406d80da28120adc69b03c9055e0c289fc82a705f44fe413f834e0682051c105014504e628e820880a301445034123886e27f2090c50904f104560f4812280af03f402b410182020b2207ec23504e903ae0b8882881bb0d3c29b404f9a5e013a068c72d01a1003e00783d4814b1924236403b80760f02050cd2f1a860bcc140400f801e273450080a5140a05ac050800f0d4a201c44187670f360ed42ec85db0522158c0ad838f095215ec3db8654818b06e41518394814b274400786a5140a003440382df1402133445c857a8143280c0078448804f202c3c9400f801e281401380a10f36281c44183c90a021c7450082bf0c12265c06d89310ece0fdc0c1855b0b6a09fc2cc85f8814302942158c7d140a281c0078e59052a329c69780dd05f636e46bf82ed1106202c0168c2f0bce002c56188a30a362ea41988475186e0dfc2358329105a280415f899712621d9c2df8e0b0b72028433a80c51c5a148c12f40dd814a281450380270792140410c40a5801e280449886091bee1bf417880a5194e28141808ba908ea30bc61b837f08d60ca44168d2f09060a546dc871d1cb200b415f8883132e1d9c6a18e0b07f60ccc3cd87791726156c0c1846501ba09fc29185991a6e19d4716822481a3167c21b40c58c6a04543ff80ad9726119203cc46506f1013e69b8326804f003c50182be801f013c5028a0701fa0f240b5800f004e0d7a007c5d5001e0bcc6538d2f18361acc2338c7d0856146c1988d430a5e2ea406f846b065220b43bc823d1b2a280407e8a07140a05ac027829702b627e444185bf052a1d9c3d987ed048e110429a8df71cb2061c03c8e0b1c5a031417d8db91afe177422f80ac818b281402780fd140e0f24280821880f328043b3869b08620acc18988ef11e224440628138801f)) (q (ReplayFast.packedGroup 6 0xec40bc8a010c92174c0628361062e261c001808d0dda05544b284a0808727f4501850107920bec0218017139a0862021c9fd008617544fc40439402280c004848d1a86329c00289fd001e30b44fd82ed0d36001c2378329105a31f417d8501007e0bcc60d86b308ee14bc01b86410c8604e41278df71b7227f41de83551b2a0bb460d8ca706ae177402185d51751010e6a1828f1b7203c401180a90edd00fe143842c80472e4c1798d431406140470582fb004608b401f83270ff20b04159821b061e1e2c3178547060208f40bf80591c3e20ac27184b2806f0024501850105f627f400789fb0d36057c0e58037066a099c04a8042806f00dc500404387ae02a41bf403785e627f40078c2d000a10ac63e800b13f6057c5c9813d0652329c41682071a861a6c17681cb1c16280c00483550272365460d83d713f22ea4054848d04fe1dbc3b6828f066636e4011822d007e0c9c3fc82c10566086c18782b50c76151c01b89fd001e27ec0af83d713f21a6c0e580a9140600242ec854f0a020f2417d813909a6158c22b81db0002115406583f906e60dbc0ca816108fe121c0d984b8806f06246fb830680471e6c0ce827b074a0a72004ca05001200144fe800f13f61a6c01b86430c8215c444185d90722008c1da403f9a5e05ea01bc00513fa1a6c00789fb0e62002409189fb0d7e052c08e40238296211c42484a0801327f400789fb000a22743cd89fd0e621a6c55085d90bb6008c0ad81230e4200244a68941006e21fc3f3887b066e15c4420883f06b900de08f87310d3617ac509826113421dec13a82b0804722743cd87310d3616b43bd833707de047432e865b016100262ed85d9154222743cd811f0d36064400482750b561bb44d08745062a1a12002ca0513fa00142ea89f8800b00141cf89fd001e27ec01181bd0c82190c500888301e200dc20985bd0b5a01dc01f877d053d00fe1d18a03066a051c0f74037871a141403582fb04e60f64365800d0105001e2218157175100164fe800f13f6008c3208643073e28040788767132e138c00285790b5a104c1bc82fb06ee0922002c9fd073e003c4fd80230c82190c0788a01132e1d9c44181871bee350c31c8c1b091a30b46538e0b007e0d9c3d28623172604f40c980050086005c4e580071b721e4c5d480fd105a0a2401b4043873e022c28289fd001e27ec01186410c8603c42718a0314021d9c01f87a50756220c2de807706ce0f2431c86450086147428f80a9049e018c0f186830062033416380f70282013404b404393fa003c4fd80230c82190c500803f06ce2e4c2ea81531752001407888830ece265c31187a51c160e7c0c38df71a8618e460d848d185a329c6dc834b1142001c01bcd2f03e5001e057838700fd00164fe8023001e27ec500803f082616b4000839f01161414320864301e2138c50187670f4a0eac44189970c460f240c3879b0c72191400685d50caa158c01b80cb02ba0d8c41085a708da0d2c002847f11421edc14584a9084e0a4c49482d3000e0b4412b809703b900fe50183c913fa0e7c00789fb0046190432180f109c6265c3b386390116141417d81390966192c18682d7049212443c980cb06ee0c8418f832306f2105c00285ad0ada195406481dd085e050428f841e806f121c0904023804627f400789fb007e2802011c9fd154227f4129809f0bb6220c50080230d421a8c07882ff0579008e1eb8a03073e038c28e851f0086094c500809f1106008c40582ff0b79008e03189fd04a6176c00789fb073e027c50180a9010e280407180b501e2073443b85cf17260f5c5d485511836147c28e8123132e1d9c6dc879b05e60f247058d7f1106141401b866100460aa410982ff040604dc0c58381070e17440dc87eb0ade0dea011c251172612344fe800f185a27ec65381ab0062008c07980608047064c01180fd105a081c6a18df7140235fc6ca80af0e1603b40ef828f037617742a1818902fe060c178878b0e0e34bc1ca403793fa003c6168193091a2ea401180fd194e20b41038df7140214146ca89fb1b4e09241fc84cb043e0e8419b82a9054617743f287eb035607c407681df0bd21c1c3c58547031205fc0c182f11c361e7415680f7006e096406940e183ca366c383878b0a8e06240bf818305e20adc180404380861b1205ac0b5132e27f40c380a90f36220c0458505102a16f409d85e706c2092403b80cb10d2062c07040e3873e280c1e480e3002212fc2d2827881c727f400789fb04a6154460d80b51402061c6fb839f091a027c0438db907ae173c5c981531752382c6168ca71a86038c40585e71142060469781f281c7280c04383c90b6103861d685d10ade0f9a043c9fd04a6176c2ec800f013e27ec3528123016a06b44c5880713fa1a943cd888314021d9c2b1808701c2066204fc9fd01c6027c224805081c727f40c38a00813f280c1e48253073e1e6c09c82fb00d6022c28289fd01c6005c4e689cb097a05640fb84d90642048c124809f0e3e1c641d081fa81c7280c1cf813905f6022c28289fd001e27ec077826d07921e6c17d808b0a0a27f4352800d100e02d42f384e31142038c248837306de0c840fd831a81df03bc35786a1075e105a077c9fd04a602a400789fb073e09b450182d7079204e417d806b01161414091855104a21dbc185851f01de) (q (ReplayFast.packedGroup 6 0x8c16b876f00560e5c1d38013053900ae0098070804717544fc4013803e2812007c9ab003a000403a8961156a259c4b283e1049e27f45018a05079204e4001800f06e60dbc00685cf0049003e0098c1b0d6626ac00e8a0112c22814000850d140626b417d842d000631a40938287096a31f409c83c9001e27f403a896706aa093c65382f31a8636542ea89f91752123416b82f901be12e425b82bf006237dc416828f06ae34bc31b80d705660a0c2e7876f0a9a030c1a48db9058617f4011812d185a03640cb402585b606544fc86590095003600e824f140604b404d8205012608e41dd400193560074009824f140227f44b0895b12ca259c4d68a03133a143400185890276093444185d502a227e403184e3004a19244968929140a00341e4827d13f600ac55a854f13fa1cc44d689ab003a280c286816902da05bc2d285d902460aec34181ef00020aa4265808d10ca058c3a2402b85de00fc32084190056032c051857a805700ac184857a8057138c01581050af500ae41081510d1e09542d1840700562134436403f956a25844fd854f13fa1cc400e800312ca1b8409185d904aa1024395861902ca092c19686150c1e15bc07c8309038d00964fe89670baa27e400e806312b628042c4813b02a2220c3b38013049e25943ba8811140a05742b4818f031a27ec0b485a50e62173c0008349004a15ea015c767070217440dc87eb059d009620581f880272804009876712ca24c44ad8967110610ca009cab512c227f44b28a0105aa27e417d893112ce269c4ce850d0026223c015889b0bb21d9c0e484a9063204fc1a883890e360342009ca0105aa27e4200888313fa07243b38931003a269c4ce8ab501b612a409f80350fce0d440d1871b0ce21cb409180fb06c9003e4d58a03001e1224502400f801e0e8c4fc85d513f9003e28689ab14060aac00e80030026010c012800f003a014c00e8033049e00fa007c9ab001e280c4d6895b12ca143402683c9140901360dc801d0006093c50182ab0842031421d84c909620132029c24d140100fe2db89fc804b00741278a0302c204b401f84af098e08341e8808f013a00940cb404d9402070c1268268808726ac5018a05001a0e2a01fc1eb003a01a40b084af0131004e50289fd002600b201bc9fd024609442db40138f3626ac28689fd05aa27e4502800d0bb200740318a03002601f4166832501c9004e4d5899d134e25844fe8ab5002627ec38087250c721cc4502814b14060f2400683a90496193419d887f0fce1eb2009c9ab0232280a007c9ab140626b4155896112ce0074286800300de093c00984c9098212c402d806500a60da4007838a8027281403782ab0ba60154007800d0715003e3d380a90709002600789fc800f28046fb8633073100166fb8a011a86077c2f487070c6e1fdc6cd869703fa096c0c4839302fd000e5028a0113fa003c4fd800505da306c616815f17260dd4112842b18fa329c001876d021212341fa8296800700fc4fe800f0006104c138800700120e8c24689fd001e27ec00280030026153c01b8db9001a0bb460d86b3194e057c5c9822508ee30b409e8329105a0d0c6fb8d7f1b2a31f45018e0b0a020aac1b583f5175208b417580c705ca17740708d2f021500fe1fa89f88027004c4fc85d513f9004e00980070006220c00489fd001e27ec00287310d3606f4021833d00c60f6401f864302460bfc35f85bd080a202c1b8403f882600fa021c9970ece220c50183c90a0212fc1c587a7059601f42d282f7021e0ba42de87470f4900fe2c180f10362203c00085a505d1004e0038003132e1d9c2098883001227f400789fb07860d1414d88070252153c2cc8a03072206c43d285630002057400984bf093e27e2009c5a50761001e4fe800f13f600141768c1b185a057c5c98375044a10ac63e8ca7000e1db4084848d0baa0a5a003c9fd007e000c6bf82f31a8627f400789fb000a0bb460d86b3194e104c0af8b93044a11dc29780091b2a30b409e8329105a077c17282711c1637dc003800d0a9e36e42ee8037009e0382003c0031afe0bcc6a189fd001e27ec00282ed18361acc653841302be2e4c11284770a5e00246ca8c2d027a0ca441681df05ca09c450185010792382c6fb89970086123400489fd001e000c209800504e2280c2808e0b0f360bcc6a18df70ece35fc6ca89fb05da306c34d842b18fa30b465389cd08320f0c14d85d5100e153c0038b930b322ea40a9829709c61e940d8856308de03f429782850caa18f40ef80cb00260b94410822d015e013c0f28d9b04020a0c287854304221e2c178823d02fe016470f862f1b720172021c2191b72202c2ee85b9009e038201fc5d513f100de4cb87670826220c0a785b90b32201409b814d0e89000e50089fd001e000c4fd833d06d9002e267857a8007280c28083c905f627f40018017139a0862001ca0100c227f400789fb000a0bb400482fb006e19140218003194e31f42158a030a021a6c003803f1a5e30b42378329105a112c005833106860ef45c98db90556052c70583551b2a306c398848d05ae0e8c03381d306c20bcc04682df0dca1bb4057804d05661c1c15a8543031205fc0c182f10f1637da030c9fd0baa27e2026c44b01ae0bf42ea82308007099c19a809514060aac244814b0a020f24398869b001a) (ReplayFast.packedGroup 6 0x123402b80410b5a15e2020c01d0baa27e42468c1b000631a435981270b9e2e4c5d480fd105a017415f85db140237dc6dc85790af619dc0e8807b003a17544fc848d000631a435981270b9e2e4c5d480fd105a350c147805d057e02a41278a01077228146ca8db900a20d5416b876f18fa0ccc697824107ba1774179863709e2010c009804080f735fc0ef80830bba00741278a051b2a36e4697888305e61e6c00283b700f604ac30f83de812b28042ec85db012d00565008a03002a17642ed809680fb28042c585790af500565018df7140a36e404a85dd002a220c055816b00fa000c6348c1b0d66049c2e78ca7172608d4047407d80fa01cc2ea89f880fb365410f80af1afd00566fb8db9012a17740018c6918361acc0938d95002a329c03e8d7f01be12dc15f882d01420b92039c01d00c606f402283d903d204542c88073014618aa055cd2f18361acc0018c69024e06846ca80b3194e0cc424180cd1a5e02cc60d86b3000631a409381a1194e0cc42418c2d0c62129c05581d308960d6406480c0819b087c0578d7e815736546d38da90c620d544358d7f0156125417240c980fa141a04acdb9012a1c1c0484095816634bc04a40b3800631a460d86b3024e329c41684b7046a173c5c9402f800631a460d86b3024e28145d4802f096e329c4164095819a280c04a85d5015e35fc4fc80c90116173c5c9408b803a27e42468ba90006034c0db819d0116329c04380b281a700744fc848d1752306c6ca800318d2044421280b30bd20794119810b194e13c2057ca010af2251c30d8731140a007400182fb08c617544fc8063074606f40578223054a0c7c0d28883008a085a057c01d000601d42738063015d034663480c10c6e0bcc02140cd812a30b406485d513f1032e2348a8502250326502816b110600740de806307b201140f4859100e6067c1a6404582d6124c00e8063008a0e8c0de84470172088c1ec82a5068206fa04aca03000631a460d86b3024e007450083b91c1237dc2bc8ca700fa037c25b82bf105a176c33b857b02060fd408d89f904de2e4c2468095008d005600e8df70bb6280c5008ca7000631a460d86b3024e15e403e80df096e20b415f861b0772382433b857b0c8222cc23c8135002a0a1c023407d8baa2ea2008c1e300210106383807c8077087c020402f888600ec06f4011803a004401740c79406140409940a7814e1a7a061c731140a00b40a582b88177000c6348db903ea1a5c1198264816f281401683d500a902d644185db0f3615ec1a58759051902c661780ff183627ec61781c5071d016e617805a815f116c05c409d85c602ec13140978af2160c04b4099806a15741a44093874612b2045cd950c5617a200ac4e70029020e172874901b901b605485cf0ce1004e6ca82010626366c009406b9402162c2bc857a809f040c082857a808f350c1478db91a5e0bcc1c180b0808317742f487070121006e0f388a313f20974036804100c6022c1ec806a800f350c31b80af000d00666dc8d7f03be350c1cd87071bee365417285dd1402013c0038e0b077207fc00c8201008d001e0ef8d4307361c1c6fb8d9505ca17745008007010604341db82f3000900666fb81fd05e200aa00bc08b0a06079c0a480890036097400c8029045606e4151817704d6033c1d0819a800327f45018001002e28042c5857a802f280c2bc8a008003005c4fe85cf194e00042ea89fc800300046348b930352049c60d8235057e01446bf84b7105a00744fc848d1b72306c5d48001172609bc04a8df703be280c50083b91c12027a00bc017070502467048a03140237dc1dc809c80cf36546a181df07360b9404c404381ae0242000c0030086000450040438bb627f2000c9fd02fa039c03380010086024a058c131013d02be17987f680db0e9c45180e880d71414036806b057605cc0a180b70909028e12781c11061027e6a18d2f00aa0e6c04cc5dd013102762a1809c8133150c04c409d867e01fa04dc0d70c6e00b46a14099868e01fa03ec1ff03fa0bc403f402b805601f203fc02b00fd00c6018801c812f18e414a4095855e021a049c0010639024619c82b2811f12dc1e283e2811b18144938310810f30b44fd86b1060500ae015817e801330bc4fd800918d2090a015c02b0305010e0218a068003000450340078056001a042c02b0501020e01580e0800b00ac002407f8056062203ec02b03090146015805080ef00ac1a94071805608ba037c02b0f3101b601586fe80d700ac2d8406980560862033c987140d018604d84228057201c4fe8a01130a1ab4000802b00c213ac45c857a8007000c00e40658f4e01b2030c8b70fc501764fc8ba9091a03aa02dc20904be089a02cc2b3034d01561798d431a5e36543bc82df03760d5410a4053890a076420e404d8fea0b62025ca070d5a000440389cd0521010e2b1881f052100fe0498091040900c6019803105b60d7a015c9cd13f900960f086250bf1008e49887eb0415004e02e830f046d003e3b285f6800327f44e68ab5000228040428101117215ea006cd2f016500063cd80a913fa25844b28967135a26ac00e8a03156a1434127800105f60f8403a800f140a0f2409c842d02de205c00183f513f20be41b9836f001a173c012400f935600740008967135a093c4fe8a03001e004c2e789fc8027)))) (q (q (ReplayFast.packedGroup 5 0xc63480070012089c25b882d1a8602c41478c2f1836141c5008a030772382415f89fb038a36546fb8db900ce35fc1aa82450bba02440688706804327f400e80630baa27e200ac0a90b9e0d22008ca010af22804027837c801702b44fb400793fa0f540038aa113f9001e4fe801d1402281400a83c9000e093c0058267018e00442ea89f900c6008401787a70596111422385a510e604943b387c1047500be00a8007140a002c13383c9018e004401085d513f217640a58731140a00740de8063049e1224155850114021d9c4418035005e0c1415d85a5039a04941c8823b0f8221ea017c88314021d9c1d18a050d7200f42f3835b057205a40654021940a00742ea89f9037a0e8c03185db09120aac28083c9101603c403484cb01261ae40e6851d019e00cc313803d088e0a9c03682e7017a0a641ce8220802302a4018400b8042306c3c88ba901be000c6348a05000e00544fc801118fa172c00e81bd00c612341e485011a5e28041dc82ab1bee36546dc8883005e00d461680ab0bba02a42e78031172635fc04581170e0e04bc0ff807f05e207f401b8a010862073400540378172111c03882bb194e02fc28f851d099603540eb810b1b3602ea01ac167008900860548a01002a2814003848905560f2400e85d50bb617644fc8063074600c4010888314021d9c2ea89f91262281401e835b088e073405a40218042025c06340219106001c4fc83a30c72005450284890a020f2401a802100fa1e6c06180c5101621ea01aca010ece28144fc83a300060074155850107920b0c0dc8093010220844058305014e1ddc40b805f0ae500c600385d513f20e8c2e78015140a122415585010792007400184e700ea0bec03b82d705c2093c01882c304ee00e42a64031807e0182003c00318d200c41fe8b930352049c31c80411c16329c502801507921cc46fb801d140236e42ea805d096e0afc4168d2f1262220c3cd820f0b7e00d401280a90086011c003879d1afe01d403b86af006d010e00e89f9091a01745d4800318d2021c3b6832f03ce27e41e4801d09160974044809d01ea0efa018c00318d2306c3598127003a329c05485cf0baa2e4c13789f9175208d424684b7057e015c41680430af6073400e8063049e010470580150a0237dc5008db91a5e011c0038e1b1c3a35fc289843b00ea00c41624043994e000c6348c1b0d66049c2e78b93046a12dc41685d504de2ea400e89f9091a015c15f85db0152093c0208e0b002a37dc5008db9020e34bc1a58047000e386c70e8d7f0a261dbc2554041802a02540018c691836251c6538731003a28042e785d50bb22e4c13789f91752) (q (ReplayFast.packedGroup 4 0x28040018c690ece003c49883fb00b61754005400f800e27f4653800318d202c42ea8ba88017002c060400d803a27f4502800713f628040018c69194e003c016816b044e220c00680b1174e06f4031804507b206bc09282e90f3631f405185bf0099003600389fd13f62814007802d02d6329c0018c690012089c25b882d11060f146978483001a17544fc400d803a36545028df7000e27ec0018db9008a00d403984631afe003401d400f940227f400f800f14060ee47048ca7003a2814003800913f6000c634805b11061e6c0478023096e009417a882d00321db42c585cb0696006c63e40199a8634bc3bc82f313fa28146fb800713f636e404d809e801f27f450283c90a0201a440587930042001c4fd8a0507921404034830500ca0a8417d880b003e329c500800f000631a40038009185e2ea407f84b7105a0afc4fc801d091a281450081751a5e075463e888300462e4c00585cb059200941a784f10031003e15d806f02e20514502800713f6280444187671262003c0468052803f329c00e8d9513fa28146fb8007001227ec500800318d236e4113816b096e0afc416803107921404245879b1a5e015403480a511061d9c17985dd05f6009c3d98d7f13f22ea43f6801f0162091c31580048063329c01885d513f900c65d4802f9a5e) (ReplayFast.packedGroup 3 0x7f4178802a800b12a421386490976073c0028d7f05f600540da400f94021d9c441879b13fa17544fc801d049e281400389fb008a0734092821d0f820b72000c79b0022003c4fc89fd140a001c4fd8e0b003a000c1278c2f18d2000463e83fd172601e40168d430016329c0048ba901fe12dc416828f057e37dc5008db9015234bc05b88830ece24c417986370136177401180db0e26016401280990fda1c1c27882470f16004c415825b0c5e0212008c9fd0bb60042000c01d001a003c4fc806313fa001c4fd8a05005a2a140f380010a060524035808904ba00a4024400f8baa27f2005c00713f607144fe8ca7185e))) (q (ReplayFast.packedGroup 2 0x34bc441876705e6003c02a802f0bba14040028db90016003c6a18d2f13fa28140068ca7000631a400380090002089c25b882d08960bcc31b80d707361c1c4fd81c5185e306c2ea8ba90a0e147c54289f9003a1474017801718fa1ff46fb83c5068601542ee8a010fd61f943f6823f048e13c43ce801303fe) (q (ReplayFast.packedGroup 1 0xf544fe40018f36002c0018c69000e00244fe8a05001a329c0008227078a12dc416834313f605ac00e824f0a3e14746ca8df7140236e42ea89f91752) (ReplayFast.packedGroup 0 0x27f4500804b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820a000008000000800000000000010048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820a000008000000800000000000010048010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820a000008000000800000000000010048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 100, 155, 183, 205, 207, 213, 219, 234] 0x4000820a000008000000800000000000010048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

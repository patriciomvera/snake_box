import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c5786f)) (.fork (leaf 0x13224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe05b924c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x110e1a432)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x87)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfb5ef3dc)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x12be50278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12a8a4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb5563234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605408)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd4da2246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x140850)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 24 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe65c5250)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1368bc)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1308b0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcd593242)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c8a8)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f897) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1338b6)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdb5af24a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x113e2043e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x6d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfe5f525e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x120890)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12e25449883) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12b826)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb956b236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1398c2)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b414)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x124898)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x13b66f4dc)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x129822)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb155b2b4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a452)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x103e00260)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x136e6627e)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a815) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf75e725a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11e88c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13b8c6)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 29 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x111e1c436)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfc5f13e0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc758730c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12de54278)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeddd4254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11b806)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ee36270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10760740c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd5da4246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13a66d4d8)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x1458da))) (.fork (.fork (leaf 0x103145) (leaf 0xe75c7250)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x102dfe260)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcf597242)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x134e6227c)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf55e3258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x126645274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde1ac33863)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10d613266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x142854)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe45c124e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14e29451883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xff5f73ec)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcb58f240)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e8cc)) (leaf 0x1ea3b4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x122e3e272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d418)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd95ab248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1418d2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x101147) (leaf 0xea5cd252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb355f2bc)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd2d9e33a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x137e6827e)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc3d802fe)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x129e4c276)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xdf5b724c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748b1)) (.fork (leaf 0x19224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe0dba24c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11161b434)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfbdf03de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc6d8623e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x12ce52278)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d472875)) (.fork (leaf 0x16224446889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xed5d3254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb6565234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11de34270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x106e0640a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd55a3246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x139e6c280)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [126, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 24 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe6dc6250)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11762726c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1025fd260)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xce595242)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643484)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda1ac32863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10ce12266)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13f677282)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x114621440)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xca58d240)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13165b27a)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x121e3c272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150870))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c416)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe95cb252)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1378be)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x131832)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xd1d9c336)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13766727e)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc357f23c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x128e4a276)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134838)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12689c)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844e899) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11361f26a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f82e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc8589310)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11fe38270)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744681d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd65a5348)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe7dc8250)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x15a29451825) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x118629450)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1322240c809)) (.fork (leaf 0x1422744d895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1035ff260)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13f8ce)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12d82a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126e4648a)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdcdb2362)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x20220438841) (leaf 0x140e7a284)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1288a0)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x115623444)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1005f93f0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x121812)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd256)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbd5732e4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10616d) (leaf 0x13a844)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e41a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13de74282)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x107147) (leaf 0xeb5cf252)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb4561234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04406)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x123896)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x13866927e)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x85)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfadee25c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13c848)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10915f) (leaf 0x110619430)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11161b268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfbdf025c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c651278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xecdd2254)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb5d64234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1388c0)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1422741081d)) (.fork (leaf 0x1422744a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd4da2342)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1408d0)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe65c5388)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcdd94242)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf3de0258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125643274)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x13ee76282)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe35bf37c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11462126a)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7506a)) (.fork (leaf 0x1722844c889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfedf625e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc9d8c240)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12b8a6)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12163b272)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x109e0c264)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd7da8248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2444788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1298a2)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13783e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x103e003fe)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd1d9c244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x136e664ca)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf7de825a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc2d7e23c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x128649276)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12681c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x102181) (leaf 0x141e7c284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d479873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xe25bd24e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c48821) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1358ba)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf225c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13d84a)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xeddd43a6)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f637270)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1328b4)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd5da4346)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 17 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x10c145) (leaf 0xe75c738c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x122814)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x134e624c2)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf5de4258)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x126e46274)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613424)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb224a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x20220438861) (leaf 0x1428d4)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1962ac45883) (leaf 0x148689510))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x128820)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xffdf83ee)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbcd722e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12363f272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xea1942a845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ae0e264)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd9dac248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x13d673282)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x104147) (leaf 0xeadce252)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11a804)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11b62f26e)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xea1541a815)) (.fork (leaf 0x17a2744d81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x123816)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x137e684ce)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e82c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc4581300)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x12a64d276)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x110619268)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xdf5b736c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x111e1c268)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfc5f125c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12d653278)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a875)) (.fork (leaf 0x1a224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d33a4)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6d66234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e635270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x107607262)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd55a3344)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13a66d280)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 17 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102145) (leaf 0xe6dc638a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1025fd3f8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xced96242)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf4de2258)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125e44274)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xea1cc32863)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdc5b124a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x13f6774ec)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15626c45883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe3dc037e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114e2226a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcad8e240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e84c)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf0dda256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10a60d264)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xd8daa248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe9dcc252)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11a62d26e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1318b2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1376674cc)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc357f2fc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12964b276)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1348b8)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdedb624c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14267d284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x113e2026a)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12f8ae)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x120810)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139842)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10960b264)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x124818)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe7dc838e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1035ff3fc)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13666527e)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12d8aa)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e80c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13b846)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14426)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x20220430841) (leaf 0x14167b284)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe5dc4250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (.fork (leaf 0x15629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13683c)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215429815) (leaf 0x130830)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x121892)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c828)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x151872))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x133836)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12589a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13de744e6)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12a824)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb4d62234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11c63126e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2844e895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106605262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd45a1246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1386694d0)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13c8c8)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdfdb836e)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x143856)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c167548a569e073aa452a4e9b9d3628f2780ce9b14753bfe74d8a389dfb3a6c51b4efb9d3628d277ccebd14593bde75389d89deb3a9c4eb4ef39d4e2752778cea713a53bbe75a89ca9ddb3acc4da4eeb9d6626ca756cead13453ba675689a09d5f3abc4ca4ea39d5e264a75cc9851d723a8c4bb4ee79d7225ca772c87f046d3b8e43d82249dc321ec06e4edf90fe01ca76ec87b00dd3b6e17288909db30b6c1664ed7910e0dac76ac5430b693b4e2dc85310b0d3b46283850911413b3e35087dd0f413b3635087dd0d913b2e5b786b316e13b265a78e8316a13b1e37a86f911413b1608b88869d87222c12c8d5704c13b062c388f50b093afe4d589ad1d3f11c4036888e9d3326ec24189bc9d3728c47408a329d5329445298ea58a9e221c077855111113a8653d8a8a9d3b29b45378eab820e15bc4434eb194be3a245304eb7943a286c4f988c313e93af675e8a0914313af675e8eb71d4e276c75a89cd1d6226e475689a91d563a747508ea51d523a6c74c8d2b1a5224e274cce99128d3a6e74d89549d533aa44af4ea59d4a25b2750cea112f93a7674e898c9d573aac4cd4eb79d4e3ad47598ead1d5e27bc4f889df13b227244e589bd136a268c4ca8eb71d463a7c4ba897712e225946ee89629d6f261475b89809d7b3a9c75a8eb3140a281c4f989f51d7627ac4ec89cb136626ac45c89ac9d7727d44f989dd1182277a75cceb912c239f44b14eb99d3e259275bc4e511093a9e4e78e8713a13ad67598eb1136d3ace7598eb51d4e3a8c74f8987131226044ba897712e225946ed89629d6b3abc4cb4eb39d5a2692758ceb11d5e3aac4cc4eb19d5a269a757c98f1d0a2642756c99d1cfe267a755ce9d1d4e262a74ecea11d3a25ea750cea51d4225aa752cea91d4a2572754cea91d5634a469389369d573a644a24ea99d36254a753ce9d1d4625e274ecea11d3a25a2750cea51d42256a752cea51d4e349c69289349d4f3a644a14ea59d362542751ce9d1d3e259a74ecea11d3a2562750cea11d46349469189329d473a644a04ea19d36253a74fce9d12ae3a7c7508d211a3e24ba750ce9912793a7e74d894a9d3b3a7474f8d231a4224c274fce99127d3a764a68e9b90fe252274cc87b12753a5e00488f300153a5600488f100153a4e00488ef00153a4600488ed00153a3e00488e300153a3600488d900153a2e00288b1000d3a2600288af000d3a1e00288ad000d3a1600288ab000d3a0e00088a900053a0600088a7000539fe00088a5000539f600088a3000539ee440887d113939e643f887b113539de43e8881113139d643d887f112d39ce43b800a9ce321d40054e6f90e6002a736c86f001539ae436800a9cd321ac0054e67900a002a732c8030015398e3be800a9cc31dec0054e5f8ef2002a72ec6c7000d396e36280069cb31b0c0034e578d82001a72ac6bf000d394e35e80069ca31aec0034e4f8d72001a726c6b7000d392e35a80069c931a4c0014e478d22000a722c68f0005390e34680029c831a2c0014e3f8d12000a71ec687000538ee34280029c7315940034e378ac6001a71ac561000d38ce2af80069c6315740034e2f8ab6001a716c559000d38ae2ab80069c5315540034e278aa6001a712c5210005388e28f80029c4314740014e1f8a36000a70ec5190005386e24b80069c3312540034e178926001a70ac491000d384e24780069c2312340034e0f8916001a706c489000d382e24380069c1312140034e0788b2000a702c4570005380e22a80029c03114c0014dff88a2000a6fec44d000d37ee22580069bf311240034df7888e001a6fac445000d37ce22180069be311040034def887e001a6f6c43d000d37ae21d80069bd3106c0014de78832000a6f2c4170005378e20a80029bc3104c0014ddf8822000a6eec40f0005376e20680029bb3001c20580049baf001c20480049bab001c20380049ba7001c20280049ba3001c20180049b9f001c20080049b9b000c1ff80009b97000c1fe80009b93000c1fd80009b8f000c1fc80009b8b000c1fb80009b87000c1fa80009b830fc40044dbf80120fbc0054dbd80120fb40054dbb80120fac0054db980120fa40054db780120f9c0054db580120f940054db380120f8c0054db187be00226d7c3dd001136b61ed80089b570f440044da986fa00226d3c37b001136961bc80089b470ddc0044da1860200226cfc2450009367612180049b3709040024d99847e00126cbc20d0001365610580009b2708240004d91840e00026c7c2030011363610080089b1707fc0044d8981f600126c3c0f90009361607b80049b0703d40024d8181e600126bfc0f1000935f606880009af7033c0004d79819a00026bbc0cb000135d606480009ae7022c0024d71811200126b7c087000935b604280049ad7020c0024d69810200126b3c07f0009359603e80049ac701ec0024d6180b600026afc0590001357602b80009ab701540024d5980a600126abc0510009355602780049aa701340024d51809600126a7c0330001353601880009a9700bc0004d49805a00026a3c02b000135160028029000d350e0028027000d35060028025000d34fe0028023000d34f60028021000d34ee002801f000d34e60008017000534de0008015000534d60008013000534ce0008011000534c6000800f000534be000800d0005) (ReplayFast.packedGroup 6 0x3f6e7ed88929fcb38dc719857e9fc714cc73d4fe1911a0da41374fdf8ee23f7616688909f87220c7d688910ee20b327edc8850072222c01b88830076352c6a48fdb110a120c6aa8d4b1a8e22347e18fae9fb722547eccf811f5a3e6c7c94fc39f8622427bfc88b1efe39643714fb38bb2148a6e0c3ad07293f3e42e8fce9faf21547a88f611c2a39ea7eac2af11b60ac27bfce151efd3ec62dd85b49f5f221c1b48f4a9dbb16ec2df88a09d3316ec3414fc799f63a4c67e4fcb8a9a1f2a7e1c88703da22240fa888d1cfa0be47e18fcb0e123f1a7dccfb911093a867138e290afd3bbe44285930b223ee2776c5f10bde39da7e9cf4710453e2e7c5888d110a120c01b88831d3e00ec7428d4b1a9239f444882f91fa6224c6aa8a9f1a9629b46a98a1b1df23a6c6a489dd1a8e25fc75c8eaf1d5a3bb47778ef713d600dc4f98a0111063afc4d889c71dea279c4fe8a1714523c045278ea91d6229e401d89711dce260c7518ee9135e270c77989e313f2284c5128eff149a3a8453d8f091e2229dc5438a9d156228245068a211dfa292c7838f0f14ea2a0c54d8aad1592221474c89bf1de227844fb8a0b143e3bec5238f051e1a29cc53f8a9915522b1456e8d331a7e355c2418f8b111a224417c8d2f1a763b7c03c801d047a00e44458f81112a3a7c03a801900e23b743b882cd05261d8c3b78faf1f863f145468a93154a2b0456c8af30d020a7c60982a116ba337c6878c3d0ece2fac45d8ceb07e60bd46148bad1f622e5c5e08b7d171639f47ea8b3517b22ffc6278db106c60d7c133836b19222dbc66688551ea633d47eb8cd51616316c68a8d0314da234c0bb81e703162ad40e58af516822b8455d866702c207740b28b0715da2b545908a3f1b822b2c58d8b0315d22cbc5218e93159e2c5c57f8b3f1e0633f45728b2b16262d347858afb167a2ca47648a71161e2d2c59d8b6b14fa2c9478c8b4916f62a4459c8b691e2e2e245518b4716f22d9c5ca8ab91e2a2e1c5bb8ba9159a2d8c5c98b85177a2b8c5ba8ba517222f4c57c8b8317722e845f28b0d171e2f3c5da8bfb16462e745f18bcb181e2cdc5d88bf717c230945a28bc718162fcc61c8f1317ba30846038c4b16c22fbc61a8c1d18b22dcc6018c491862319c5c08c1918ae311c5c68c2d1f653f5e444854d1f8d3f561378ee5046a3d927e9cfad1f26199c7cd81cb112a04cc0a088890cfa21647af86071c563f2c2a38fcc9fa3215c7e7c54d0c013f367d08f611f6e1cf27d0c70b1f413f2e73e8fc30e161c242a58e769f93221425c84c509e13f1e7da8f5e9f8b223408a81ed04de22247728859046a1cda7e1ce851cfa221c0f681f5111221647b0873d1ea63ed47af86070a8a3eda7d7c4830072222c01b88831aaa00ec7428d4b1a8e196424f86771e6613ec27b8faf1f7615ac7e14fbb910e3eec08e4f8b911a2214241803711063a7c01c888b1aaa00ec7428d4b1a8e35244488f8b05f2196424f8fad1e661d8c3b387710ede3e0427d84f7111e0b3444a82931f7a15ac7e1cfc10fe6160a7e0c5bf0b723e0c7b08e7a9f7f3b941374fbd910e3d2c7ddc36911253ee6275890509d93ede70d8e7a9f6b17ac2f48e769f6731546218b9b18ca318c6298baf18fa31e46308bc5191e31d45ed8c9d19162fb464c8c011962305c6158c4118a2317c6388c87192a32b465f8cc919a633746738cf119f234046848d131a363c6c68c8d111a0e33fc67b8cef19c6336c6688cc7196632e27d8ccc10ff6330a7c9cf9311053ebe75281871ed13eb64418659093e134a702ce051ced3eae2a38e769f5315344434fa7829607227d2c5711f4738742c04fa18e1239da7cfc121110d3e76444860b1232180a7cdc667027e072a7ccce171c6239ea7cbc5ad122216ba7cac2cb11213e4e269890509a13e467b78f731dcb1acc7724f8f8ee23e3616788909f1707240aa81cc9eab199c7aa4f8990aa3d447b08f879c3239ea7c2c581122215fa7b4cf69111138867108e769f07213442988a09eef225409c8f769f0322443b38771111e0a3c1664f7f9caa39ea7bec73f124e1ce27bdce5d1cf53de635288390f393c9e793888e9eef0eac1cb4f75851e0e527b9c88d1ede23741364f71911a20041364f6f84e222327b6c5e711293dae74983d29ed3179c7af4f678e16128c2f8845a9ecb22443b38771111e3d141664f63910e03b41b28ec49ec31cdc727873c9ebf222442c86009ebb3a042ef85290a453d6e44480e503353d660ed813f039d3d5e44385490b593d5609981d29ea71ac439b4f518e7e248c39e4f4f90aa1c0439b4f4d8ad23cc27a5c11b110d3d26441806903b602d27a3c78d0f1e39da7a2c293051e1cdc7a1c85511293d0626b88829e7f0c4c79ec3c907213cee1e5886311113cd63a28f349e73224417182cd1e6f0a6414d8e749e4f3c9c3948f358e9239ea799c4db11053cc62a4878f0a453cbe44385b7121e16c2796c30d0642212435187dd0f3d3cae37f87031ced3ca617188829e4f223c3928e550e513c964488f211e470a441468e749e433b644484f1f852e0a5473a4f1d84ea09ec73c4f1b9a3a34b2764cec916b53c667648b589e2f3b245ab4f159d922d52789cec916a53ac67588a6a9e233ac45344f0f9d62299a786ceb114c93c2e7588a629d533aa452e4f099d52296a783cea914b1)) (q (ReplayFast.packedGroup 6 0x1e94377883511413e267bf888d1eaa222c2b4891111263fac7d083631f120d0c11a8339066a1e2c39f87411c1212047fc81331cf606540f38ffd0d42069436487a50de21bbc41a8f8309f61a0a710cf551f0a388473d8e091fae14ac7d04fdf910a1ddc7de803911163f7c3f98d4b1a9200dc441803b1eaa14cc7c24fdf9a9635246a38037007600e444588851aae3a1473e87f311063d547c98767111e22447ef82930ede1d8c7c28ff108ee13dc799849b1f8615a473b86b11ec93f0e2c185bb0b7e3e0c7e187369fe3220c7aa8f930ece223c4488fdf05261dbc3b18e7b1fe24074446859f0b32166c4498fb906d611f41378fc10d5e1f74811501d8b0616ec2df8f8320393fc673d88831eaa3e4c3b3888f11223f7c1498fc11fe137fe1a188e5068d3fae44983631fd53f0e358852b1ced3f06446889306c63e2419d83429ecf22346a48d4b006e220c7aa8fbd1a8e00ec01c888b1aae3a1473e856b1ece22143bb867311220bdc7e085b91f8a1fec4498ed7068d3f0644587f30ce6220c24f90211cf615ac7aa888b1f0a160c2dd85bf1f823fdc7bf8ff509fa3f0c6ff8f829f871d042958fa09ecf22346a48d4b006e220c7aa8fbd1a8e00ec01c888b1aae3a1473e8d2f11220be417b88851ece3e4c7e1849f0ec61dbc3868f3309f613dc3f98fec9daf0da476b502790aa1ab47f887cb0a923e82812c3431125408e42a8f470f9d40867048e1109e137fe74a886710e220243274fc19eaa15ac2c185bb112223fc3b1876f1fbe3f0444782931bfe3fb2710cff110aa1ab47018fa11c4238743e5501f99aa3a4466b4ff190aa1ab47b0874108fa3dec7a387d49fdb19cc2b58fc50b0639ec2df8f831fda40763ff86ad203a22827f6cf83111a3fb47f888a10ea61d0411a8f8911253fc643488789fdb3e0c7a38fed0d5a3fc44504f558cb2199c80d8f54a03b1d4c3a0501b91a6072a7ddc52b1ced3dee7078f7a9f7b22344438d551a96351c7de88c71f7540660f68fa6a02f1ac43e54f6788fa3d9a7f4d00f1fd13e6e32c8f9aa02b39ec34f872ca027209c48d882ca023224416788df0595403e2418884a01b2f945fd500b98b63a3c62e4eef99ee3bba804c8e1072d3e4630588889dbf0c341c94fe99fd2355c6a38d3f1a7634cc6978edf1f2201e41b9823ca00f22341b4826ca0031c347ca4fbf9fea3ff43e84fc79f8e3402777cfc719fd3f567ea888e9fd322143bb8fe89f171f6c3ec88a09fd300e444587f31fd13fbe2b485491eb938ee17a889e9fb7214442588a09fd3224c7f48fdb110a120c01b8883007200ec6a58d491d0a39f471d8895200a3fbc7c585331f093e2e73e8e851a92352c01d8039006e220c44284831fb63fa47c58e3b112a3f047f78fff1f0a3bbc7df8ff51cf6384c234846b111e14e47fc813f075a22440b6828f02ee0e5444488630c053efe01d8fe9006e22147ed8e7d1d0a35246a58039111a38ec44a8fbf06c60c4c1a14fbf9dde00ec7f48037110622142418fdb1fde3e147ff8e7d1d0a35246a580391f823dfc7c58e3b112a3efc241888308d211ac44785391ff204fc1d6816d02ee400439c4fbf9cf63ff47df50058cf219cc3408fa711113efe4468fdb110a120c6ab8d471a7e34ec73e8d331a5e3b7c7a880791c06388400e87d1047a20047df500190ba2222777c03b007200dc441888509063f6c7f48fc11d0a3fdc7088e7b1ffa3fd47f7856b0b063bbc7c28fff1cfa35246a5888d1efe38ec44a873f1c0638843e8836306260d0a801c39911a20e42710ce491c4138ee4418e3b200619cc800500389063fbc2998f849c77220c2418fc11efe38ec7be50018d023fe27f9cff309e13ffe7dc8fef1ff53ff64458e571cb61b8a7fdc58f0b2e160a71dc88309063f044458ff51cf6384422e8ff71ff21a047f78f850a5639dc71d8e3f0dc93fe60e688cf03913fde4418659093e13527fac88b1c9639343714fc1896613047e08ff391f613ca7f8c7e30fa93fbe25884bf09e13fae18283429fdb21a4428867510f13f162c18e2f0b0136c63e6892d0fa13fa67f488929eff38547bf4fcd9c6a38c42bf4fc1896613042784fe9910a34bc69d84831dbe01e400e823d110e355c6aa8d4b1a8e34fc6998fe9112a22347f083691dca0c4c1a14f7f9efe39ea7f4c777110e120c73e8d33111a3f847d783691dca08d408e8ea5030e222433e88591ebe1cdc3848fb49fb7221401c888b006e00ec6a58d491fb2225444284830eee3f6c01c888b006e220c01d8d4b1a923a1473e8fe90d023f047e68e851a92352c01b803b0072222c44284831fb61ddc4418d471aae34bc69d8edf1fd21a047e08db100f2007411e8077003607ec69f8d331fbe1c347e28fed1d0a00ec01b88830072222c44284831fb61ddc6a48d4b1f163fa43408fc911a605dc01c888b006e220c3b38d491fbe3e0444787f31d0a00dc01d870d1fd63e127f6c88903f221646c58f610e7a072c2f686010c0e15047db4fcd9f9a3e4a7c4c88d06c609ba7e8cfd111113f667ec88829f9b199c0e5814103023d7c44485470a8221647e686069fd7220c73e88551ea63fac24d8f330a663e227f5cf471cee387c294852d104e0ef40b64fe98eee120c7e081cd119e07227e0c8830cb2127c7d6856b1f863ccc3b1876f0e1a13ec27b8fc10fe6160a7f3c49b08b5) (ReplayFast.packedGroup 6 0x416644983630691415e1ca8894a0ab19cc2755053853a2242828c83d075e2252827c88509de382c826c4f91cf5412e41c877f105941261a78355113d411e26c8882a08b22ec0b850438766068c0b75041833e04d406a8172a07f023c0498e74a07b0c7c18e8e74a07722341398777110940e637986fd1cf540de447872912421caa705c88509de382c27550358e4a223a7bdc7411ef61cda819c19f033140c60c981971b0640be0d08e78a05b196432e888305da01a4059502b8a2614544504fff8fbe1f6c3ec87dd1cf6143428788a09d3332843f08ca2a03b1d743af8e7aa0533c747b74e3d911e39ec2308f350e55409e2e388a09f7f05b445b81709ff716b44434f8f868a224a7b9c46509a53da62e785d311413f0e30c8615114138862da88fb0b653fa63ad87551cf535261dd82aa9a8f231c08e4d4b9f42208a6abc039111600dc4418d5700763a146a58d471a9239f47f48e21110a3f0c44a87f31f363da47c2888d1ede3dcc13688010d6614cc441888b1f1e22547cd8fd91ff61fcc7c290051efe39ec2958fbf1d4a15344448139204e22244458f8f1ffa3a7c44a8e3d0d2e1b9437190291c8e1bc437788930faa22441e58195032640746c6884f10b6228427d8e98a04f39dc2329011111d3efe7fe88951f7e409c4458fbf0d2e391c37250278f9a39dc232888f027e0eb48138ffe9ed3221c6a38e211aae401c4494fff872e0f2c4308888a04f0c844494ffb910611ac808888e9ee311ac4474fc39a8e38846ab8f731f8638846ab8d471ee239f47fd8fc31a8e38844428fd11e8e22242a688571aae1f2c3598f6e9b6309b44464ffb9f8635246a38e21006e220c01c888b1a9600ec6ab8f55111a3dbc7b9826d10021acc7fd85431b623f943fd8893068a1e2c42a87ca9ff738846ab8d471f863dbc7b986b3111a09b440080370076352444288830072222c7c78d4b1eaa3e4c7428e7d1ff61fec44983450f16400442a87d5204e38547048ffea04f39ec8138e5d12063ffa7fdce211aae351c01b803b1a922214441803911163e3c6a58f551f263a147fd4d55954a2aea701caf5034a2bda7edc4fb09fa3f6a7e1c8871c42355c6a3900711253fee7bf885520023ffc4818e091ff61d027ffc8550e761acc7b74f8190aa1c247d3c6b11f7b1d04481873a9c4300e44458037110600ec7428d4b1a9239f471088950fe63e6c7de8f850a663e9c442888b112a1fcc4418f811fb23dfc802877711123e6c7c284811ffe3dfc71e8f509fff387c7ff860b1f8639ec7fa873f1c0614ac73b4fbd9a92352c01b8e210072355c01d8e851a8e3ef46aa888b112a1fcc4418f9b1fca3a844448887111a224c7f08369204a0c84189885d1ed13e9e44287771f4d3fee7fa8e7a9ecb224c189836320493e9e44588950fe6220c7c08fd91efe40147cd8f851f063e9c44587f31efe3e0c7c288830ad63fdc2c184fb09ee13f42df8e7b1eca3ff47fa8895111638f434b87410dca216c1e5884f1c8e2284448889302963fea7d3cfa70296079c8158f7f1d3e225444586b11c7a3d443a08e0910b60f2c4278e7b1ffa1a5c37286e31c8e1bc437788911126407445084fb20523a62815c52b1ced40a62fd8539034a05b41d683af1fdb1cb4447501d9ff622527b2c52b1ced3e0e23e8e031ea13dd64008dfe9c3f380470f8e769ff73fec18687a5108621147ba888e9ff722541c88397051e223c423872c9eef0c347bb4fdf9fbe224a7b4c6b30f9d3f7e189836520493556441889511163e044428fd911161fcc3bb8889110e12047bf888910ba1ce43598fe1112538f64458e3d1c8a1b92710ce211aaa3f7c4448039111600dc441803b1a963524442867909023da27e8c8890cf211ec2f58fd09f1316e42b485250b093da644488590a8218043018f690bda38c40e586670fe63e12710c03911161fcc7ef8889110a12046aa867910b21ddc73e8e210e7a3a147b08e7b1c36181c2f68f9d006e220c27b8d491a9600ec7dc84f1093e3e247fd4e21911221643848fa11f6a151c3004fc39106385c70984d09f13199c0e54fa5876205c26aac0391116352c4438d550ff6224c1a38369111935567ef8d551a9635246a3803700763a1473e8fa5110a1ddc444888310b212047c48667039607340a0867d0c0e1804715854b1f423f0a7c4c889090221644438f891d423f347ce860503ea17b40e44f89910e22347c481f51f5e224a7c4c88909021ddc7e1888910b21c247d08fb51f4618027e1c88910b23d8439e87371cf6386c30386b11f693e8e7118fa29f4b3f7c44485e7006e220c32c803b1d0a39f442c88850eee127c33884811fae180427884f71cf63d847d28fa09faf22247508fcd0c113f062b88f678a56148a7efc03911161fcc01b88831a92352c7aa8fbd00763e142998fdf1a92351c7f48f67110a1ddc6a5803711063d547de803b0072355c7428d3f1cfa3f047eb859b0b22160a7ebcf551fe23e147eb888d06de09bc11a8fb91c1239ec7e18f7f1f12160c2dd85bf1c42214c4268f829c431d042958fa09faf223442a890f1002224c13783430d661e2c3e7852b0fba3e847eb8e7a9f83352c6a48d47006e00ec4428d571d0a39f44418fc11c4137fe6ff88929f8712cc26084ee9fe3164c2cf85829faf38247eb4f839ffa222c4498feb06c60d0c350878b0dc6))) (q (q (ReplayFast.packedGroup 6 0x3bc64b88ef0a10325bc7784f1b9e3642047758d12a103420468d4f1b9e3642147758d10a10b420468c501fa03e334c8428cc8a03f407c66e508da11a33448428cc6a11b407c66d4ee79dce333c8428cc49dcf407c66c4ea39d46421c62c4ea3a016319a774cee9210e315a774d00b18c93afe75f908718a53afe8058c609dfb3bf475f8ecb16f53afe8448b889dfb2e2c5ca4f059e0a3bf47658b789dfb42245c34f0597162e4a783cf071e0a3b2c5bb4f05a1122e12783cb8b17213c3e7878f071d962dd2783d08917053c3e5c58b8e9d933b2478790ab167d3c3e8458b4c9e333c6478790ab16793c3e8458b4a9e2f3c5c78790ab16753c3e8458b489e2b3c5478790ab16713c3e8458b469e1b3c347878eff14923c1a786ce9d14e941e683c8f0d1e0a3bf452250799d3a29ca778cef120f23afc7748ea31dce42328bec42f1d5a220a8bdcccb214633328bcc7890a5e177c8875177987e3b6c61e51758eee2212730c83b1062414441a883902d62284447806d00d2220c7998e6109a5409e3a38743204e3cd2818d031111145ce740810101ce034a85bc2df216d45c616f888f107242da837c8870b7241ba7ffce7f00be0172838c5bd20e141ae73e906a9ecf3a047b3504ba0962252819c88901ca40ca815c7d90fb640ac7ff4f739106128c7b9516f9cfe3f9a766ce8b1d993cc67408f309e9b3a047a64f3f9e7e22528b6c34311253a5e1b38e9705ee0f828b5c88309aa23fc7995169839623240e74e9585c23a541aa83d8a2cf0e5c44a5021a04222127f7c78f1fdd4596743808ca2c716dc4435161872e22528afc391112945761cc8894a2b7182444451598c0e22228abc60311113a367468682a2ab16d444351538556223a8a8ce830d293a4e7498864a29f3a2c364514d9d2a0f628a5c0b5110545261688890a28f134c441514589a2220a8a1c4d5110545067438498a27f1cac447513d8e4e223a89dce83041d44e6394888ea26f3a1422751358dda222a899c6eb111544c674080d2a25f0aa4447512d855a223a895c2af111d44a6159888e9d1f3a3c18151278562223a892ce890acd448e73f805ca24302e4441511f8166220a88ec0b71105446e12c888aa23339f401a51179d1203f288ac119110d444e1a28892a2230d1c449510f9d02148a886c1951111442e0cb8888a2133a34102510783322222882c2611115440e12f888aa203096c44550ff8692224a87ec6e3111543ee372888aa1f33a5443850f78dd2222a87ac273111943ce135888ca1e3209c44a50ef90562252876ce9710f143ae4118894a1d320b444a50e790522252872c8251129438e1c98894a1c313c444250df9cfe116a86ec4f51109436e2758884a1b313cc44250d789da221286ac4ef110942463f990510f393ab6020843111153bfe77f8ead144a289c75b90911d5a289450d8a1d09fe2212848c883141228344fc909121a727744ef809911213ab65048eaca1a3304c7f48c14a19f04a4096889ea19b0ba47c650cb8ba23cd2864c8870202039c7624ff7910610b47fb50c7953e170455050c5862239d2861ce9707c13b5644385b91da941764438f2f20ba16f473d508da11a260a756cead1421420e8418cf0a183420c6774ebf9d7e26ba83cd079137d42fe44786a50ed21c9285ec6e7111542ee04d813d20e942e60b788c502e542de44782e305d2222c352872ca16b2f0413e8bc2a0eb39fc1489074a1672bd43098af6a163304c3a58c14a15f221c33984350b6d42b67458e78a1572cd47538b32a1532c0c5828af515ee2ba446b8ae0a14f180444450a591220b2c45f82d0a1470dac44650a191160984459825ca13f3cdc1cd509d91260c5c84dc3650685426608f8886a12f1d1c3a188a0a12b1c043828f3d9e7a2252849c89105aa3be617a82d09d7722242408f5e9d4f07c4444867d11093ad617c88851d6712042755003a006225275ec8870a9a3fea77ac5391f7d3bde15e874b111d3a6e21c8ea984de2232758ce7d08393ae65e0828b1785423e8478eb91d623aa47808a4f1d363bdc77a8ebd1d663ad47538a2d145e3aec77c89df13ba287450d89ab135a028425688829df326cc4e58ef913be28744de84df11093be64ec89c513ae27b45008a0914293bd677a89e71df23adc4fe4ef79df23adc77b8a01142e3af45174eb99d3a29e2847ca7b15153abe74e8a769e033c047578ead142e423c77b8a029d5f28ac7568a0914213ab684789ff13fa3aec848cef313c5423e7798ef513d13bce779908f21223ab4757908d1d71424675f89b0a11f41e44e0508d911a42344428981087225fa846c887130201244bf508b96823a345a1508996fa3a2c5bf5087910a31343bb8c4ea10b33043fb8cc2a10733b48288cea9dd7343474a8d0ea103345474b8d169def3bd44f68ef720f23ad44e44ef59dea420475f8eeaa10341e44e24ebf93563afc441806b135941fe0c98888a0fb22242a6866f0c1141ee57a81b315ed41e64dd900f137941de50d8a1d0a2e144473d507580c601726c0c887022e360408d5073912a20ec2eb882aa0e3109c2c4506f8a8616ca836c4690bf93dc644182e505b63dc47a0506b893a108420e506989c23d02833c49b093a39da832cdfd1cf5418e3d089210f4541864428e0f1c3213b282fc723111d41764438ffb1c5216c282dc19b1111) (ReplayFast.packedGroup 6 0x4af623b8e7aa577221c2a187d31c6e455295cc74908ee1cf295bcc8519294ad630e8e7aa5671ab473d52b19d5e3c22957ca9f0b922a82956cacb15a54aae1d5839aa5532bd430e8af6a03b304c80e8c149c57456471590a6a54f3fb470a9034a54b051c0a48e74a54704ec09e8e74a5432fac5f9529f953e1714550529d96ba1a9c5af51f5987a47d461f529b88f21cf470d9158a5331d047078736a52f1a943d3529583be076444f52938a4a443a948c85909023aec7159158a26723e4899523b9112183c91d528f943a286c05f80c31cf14a368878e76a517302c610528996ba48f45af5287820a0722942c36321fd4a0e119913aa50337cc6f590d6a4ff3cd439e527d85be3f726fac5811bea161a93dc9090b0549e66449277993232aa93ac481110949ce0828886a4e33bdc73c526fa3b2468c7e391a71d5e3bbc784526d8a6e15fa935cdf11bf6435a934c6111cf5499e0f9889ea4cb15a42b68e76a1ef2b4c574520fa41e224a85ed0bd123a43da931c89306ca49227c3c88509021cf47b08f8721c149863ce8e330f49456e71c8e2d22b5497e86e890321a940564478f271e6a11b480a525d885213e4823525b9e6a39ec34f913ea4b3221427b847721c1495e44a813f24ab0eb48715253911e1a944249034a48f491c4495251911610b43f990faa49f11f486f524d86be0d2a925c8830ece10b49254f9989f23e62925c88308de198c8a35249912604148125247820a0da4812524583b2079c0e7524391121534240885d214d48e632c92389bef37ec6fb9142a483220c27b84691e81487690a921c9ee314dc3fb87a29e533ca417184f71ee148fe04880951ce948f63548221111d442e3d192151be637e42bf510da21a231c885523b8a8a456a91cc56b0c9d48de8519110a46b031c062889ea46720e444a90510272415a918c4231d6148be2bb85751ced48b64508f8b0fde1e82705ce0b21aa37ec90a522b83da0752914cfdf110d489e2b985711ced48960749130a447383470b90e0a44315c47b3521f910611ac27b8f40a43b1e943d186a10a6a39ea90dc7a31cae1e7290cc7810f0639da90bc353241d48563ee87df1cf53a7e74f88829a8f221c6a38f4aa4270eb482890e4a42302548fc520fa226232c87f50c5861e4312906c1eb03ee227a905c2152275482644783ad00c6454a903c671111148160a7814d1ce9480e10c913aa403039c89851ff86360c6473a51fd80d2454a8fdc3a9073547e601e8109223147de25390dea3eb0bc43b4888ea3e71e1c3c48e769c8f38fc72387ca9c93392472087caa3e30d4c449830520b147be37991ed84fa222a773cca51dcd47ae6408c96a3d332046494ebf98de310c75f51e7983230b28f2d1931811478e5f78c08a3c32fbc60151df978e2f7274ed18d176146065ce8bb0a1132e745db508ba11642228c4cafb161d3c4e57d8b149e1f45fc5724f15959e2b928c8cacf15d53bee77d8aba9e173c2c54c519594fe2a628cfcf0b1525467653f8a92a10f421c8ce919f18e1421e8438c82a33b466c75f919d1889466e8cc919b185d46668cb91991835465e8c991971809464e8c9919517e1464e8c7919317bd463e8c791911791463e8c6918f176546368c68f151e1e3c4c5b2518da31a2e7a78ad1871e2a46245935187a30a461c5885185a306461457e5183a2fe460c573517fa2fe4604568517f9df645fc55e4efb9e063bec5534f039e163c0c54a4f0b9e163a7454051dda2ea0bea7d9c5750f063a042a4852f1f653f9e38584631cfe178423e8fe69f833a043c485ef1f81476e0fe80e0a1070bfc17e4eeb879e037a842c3d704753bce1ea82269dff3bfc77950799dfe283483c908514453c2e77f8f0b1dd6283a80fd01f210546968d29082a353407c8d451d9a34a46a28ebcc9f1961475664e8cb0a3a7327c65751d1993a32ba8e7cc7b191d473663d8c8ca39730e475151c99822309a8e3cc0f184d47166088c24a387303c61251c197ca2ff28dfcbe717f546f65de8bd2a3772efc5e951b9977e2f528dbcefd17513b2e7658ba89d932c6c76451b5963a3b228c5cb1d231546ce5798b06a3632bc458351af95e62c22780cac715b5423e8478ab29de728347854eff9dfe3bcc4f24eff93c227ea78dcd051e353c266818f1a9e2334146844eaf9a0634228d6d1ad1535423e8d6908f15393c367868a82a35b46b47578f111e123bfc7808a4ca35b3c3454451ab9e1a2a1278dcd071e353f1e67c8fc6a10733a484151a999ce420a860cce52181469e67190c0a03f32fc80f51a5997a407a846ccbb2119468e65c908c9dcf32dc77351a1996a3b9a843d19f18d93a8e6258ea29dd33124774500b988e402c8438c54a017402c631519fa33a467c620908718a1467e8058c5ea33b30ac8cdcc17233330048cbcbed232b2f6c8c9cbc523232ebc8c7d18d17353bf65b58efc9d972db477e4f0596d23c12783cb671e0d42265b18f0ea31b3c4c8c6908916c23b2c5b95089a1122e028c6cb8b17193b265978ec8a3172cc47644f19965a3c62855cb2b1e313c5e5948f16a1172c9478a4f13a3123c4c8458b2321562cda845d08b16894626586918795f246165719183959a460655c917f95463bee5488f039d3a29f2785ca2120f13a768428e9d1e163c0c5218a1f1df53a7674e8a70a10b282c775c9e113ed)) (q (ReplayFast.packedGroup 6 0x2a7c7b48aa0a78f2a7c0988aa0a78b13fc442510da21a22226b9cd6d1ae605ba6b4cd691ade05ba9e1c8831e8223d482352d18b7a4b429e0c6710c9d432e54f8aa11aa6432a9dfc5e50bc639da9dece371cf54eee60982c318294a3e6a18d41251e220c99b8884a773210c87c53b7851222328f3d1e71d7d4ed65cc86d5172d4e4e443810527254ece21686670b014ec66cf8e789ad705ac6b58170a75f222456f90b3275b2ba457f5327885a4c9a9d5c3bb00d205d293cd35924f140be0cf902ea7530a3c1d6839aa74f14cc3ce53a5812e45a29d1c8870b7215048aa53a191124bec7158f869f9f3f3c4444f5f911211fc2f58f5ea73f20ec998503f821a34bc01e903e9c2f0d4470b50a9960a42a456f8ae8a73b1dfc9cdd2150fa54e6609990429fe73fcc442539790aa412a81fce75207e4462962d2c5255239ea835c56d20d54d2e57a934b15ed4dde7a39376a72b4d64644539386d23b129c8c0b1015a05aa9c7c46b1cf548960809224a71b14e43cd538ba1460d8c42a87d4a713119434e8e76a47b48f4353888aa70f19c485353858faa243c3e74faf911a221c02283691b62356c7d7538390721dfc9c04e9f80d63a7a9c0c79f12161e929bfc5e710ae20ba9bec0d5033e3efa9bdc6b10e7545463589150a60739dc8f99302a6f31dfc9bbc855105d4dd6895912900c6085473a537380ce44aa702cde71c8a38129b8c89105be0a4c7ee536f90ae43aa926c34d2499413627b904ca6db221486a890121b1361e0b58d8702dd4dae3fb91109dbf22541d48edea6d301244465367910612847a04fd3912a215c7e9536594123bfa9b1c3ab25a94d864488f2324f9421e1d69152a53b1d8c3b788a0a4df223c97a913ca2f745ec93751a5a2f646928bbd177253a42047789289210e324a8e5d17723953afe94e91771d7d3b9e8bd8ee6a34345ec8d0535fa1024a748bb8ef12512421c64b500ba2ee402a8d5d0812355422e944908aa31b42049448ef1231a2eda783d2891e0d46168408ef1230a2c52782d2891e0946de94491b69e1b42047864f0b9de2420478551ada10246b28c9cef1251242048c98c029d3b3bc484092891d393c3e8408ef11e1d460e8408ef12305465e77892892102465a8c7cef121024a248c78bdca33f3bc4840919ea30f42047789186a6bb3bc48409185161d3bee8408ef11df53c0e8408ef11e053bfe8408ef11dfd45fe8408ef122fe2baa780d30b1e01479684092891de247928ecd17b23b1407e8bd901ea35345ec8d4508da2f642328d1d17b2345473e94e91cea39b4a748e64ee9a2ee3ba2751d17718763a8a9add29d18e54d6694e8c76a6af03ac898535581fe040c73a53538216043473a53518bba175c44481ed03a14d3e7018b02a69b22146e98435209d4d0683884270b7a4d029a5c6230c4239ea9a4c5e30bca221c337854d1c8e39dc9178de31d794d1e89e891d22714d1642b9135907244d26cecd9d1cf14d0e2c493419216160a7cfd11511963e7a986c89306d204248124ecb95ea06c457b518b911609ec01f91029e334a248bb929d22f622245708e031e2a2bfc7898b191e32462c7828ecb174a46f45dc900d179e470c5f191cb17ee473460591d11842476461a8fc71dd24c3463b8eef1912469c64c8cab23454cfe44a85e710b243aa99ec859267711e439d516983b645a27eac88f05be3f5299cc2cb11214cde50e84ff1435434e4ee89df21a6128444153358a7214dc0b95333817a02ec82453318efe48543d1532f9cf61aac7bd532d820a07b40e8532b8d4639ea994c421264f198c2c0530599424c1465153259de242047818d551df6431c5475323a22623a4888532180d201ac81a4eb18866107c758531f910e07b40769098a63b2eb44468bcf17a24c6e85a8bb5172e2e8298ccbcb179a42d45cb9180a62f3f1c8d38eef26194c568ab8915214d399e7328e670fa54c4e04b81db22d14c4632c8069110547d6359903aa11f1a743ce530ba10229ec985908ea53b31a43c28c6aa10328fc29c8a40a2f745ec4494ef19de245f48405289a5124a744455177987e30f4987917723ea222a987d2e511054c366858f1aa6173c348d6525ba4b6223a984c36306954c1e448809724f9355e0218d5722314c163f587e91cf54b8697087d2a6071a6c3ce53019cb2393439c52ff9caa392c3a052fd9bde37e486b527da4fa22426eecddd1bb6436a97dd0e11bda436a97cc88309f210a492e88fd22854bde27d84fd1141497692e8882a5eb23fc7f652f39cb2394c89e52f1910a13dc23a90e0a5df0d941a5516f88f645ba976c7f30a6e3e12975c21925cd4ba64438047110e0db407681031d894b9e118913aa5cb4b943b882ef11154b963b6888ea5c722142408fb89f2f3e5c44352e19ca21f2a96fc39d07354b76281850111414b6e44385b90a82458a89ac77f21e144ce8999134a5b3215495e52d7850639e296ac3c907354b4e2dc85311da623e42c44e17869a227a943c1ed250d38367068e1721ad4b462dc8e7aa59f2164966c4810e6d4b2e7088e0921ad4b2664a8ca6a58f2a7c0978aa0a58b2bd430d8af6a0f3431c547919c9d6f0d641da914c9dff3bfc75b9078a23f3ab4216911ea5872f2c960cba11769354e54f85cd1541452e8a58d53223d4a6e94d8888a57b3cd47de8f510d5a4af295fcf351f79) (q (ReplayFast.packedGroup 6 0x533664a8c1d299944161329104aa3b16342c892e0aa374e5464c55199bae374c90a55178fba1e92a8ad1812a2746248455511843e4412a87d0c526a6444aa86d1e123cd542e8178e7900ce05ca72dc7dd270139367268e5b2709542657a81a715ed541e5658e0315a64eb2a82ce4f1cba4e12a81c6ad270a39747de5501a94a444290bc893061a485aa7fd0531f2953f606c9172a9f722341b490f2a9f34b948a454f7a1a6221450493371e0553d6817905aa6cb4d94869d0d3110952b656a8ae92959395e7258e57270953ce9728f40a9e34d6c5dc54ef911e1d9c237905ea9db1ab49c28dd71ba64852a75c645161553a674f816aa9cf239c82b54e581b605b293ad17524ea3df2a71d3e11f2953864498353061a43faa6fc10524554e26447926f271240daa6ecfb51dda530c44454db8fa2248c3e954d99c2640daa6bc10102123cdaa6ac89105ea0b647c654d38a66418a921c8890cf2490aa1ac2d72869534678b8aff1625533e30a91249b13362473c54cda79a32126b6d1531ada44a2805d1ad201642049448ef1233230ca78bd1ad1e2d466e8d6919aa11746b484550aba35a42aa8dad1ad23693b268d68ec89d3b46b474e518fa35a463aa65c83125ed43a682890e8a99343141a9834aa98f027c7ee54c5812e220a8ebcc91283a32648eb917b1d3232aaa61c1ed039153061d2914c9abf35746af907ea97f4da421b8ec4a97b220c3b3842d228d52ee44a883f0e0243c293cc3691bfd46fe5d08bbb297246e45f191bf17ee470c60593d1184247449f5927922f552e65dd931ca55b2c0c85490b3255952de1dd816aa96b414441d816aa46310dc91854b3a94a0d4c83154b1a65a22f494354af953e174455054ad9c062bfaa55d4a506a61e6a9decdf5277a161aa54c4b1095e4d0aa53c3a7229952961ab87f51115528e3e589290f99528633c854d0c19527e74c8ca6a5af2f045e18eb925ad4de641c9378a93b458c8aa9369214643caa4dc8f90b0d496e6e98dd724b55266328865b1141525ea428ef4a71f4e3c44754959d1639eaa49c5bd1e69524679a943b08f23d42a47c19f02e152360b8816d282a3a7c8a3548b88fa436a9c7d38f1e4d522621b942ea87b223c3a2943ca90f37146e485690a56151ca394fe1911a3c747f054858346067444f5483978240e45e154818a62183ca3fc5b9224951f605280a3220551ee44a870d21d551e644381ed020a3d8aa3bc883285a23d490f51ad9642505458f51cfa39e46b4a3a8a96a35b46b45565475953e2a8454788cd151948c62529230a8e747cc9465471851e49f2a37c5370d4a51b63cd946b92521e72a34c6791109519e3ef888f242a11ac79354658a0a142c73d5419a8324092a31c0972021363e0b58d8f02d9518685183630fa5517e75285472725517624093a0a40f3a9c0ea8ff90266481aa2dc48125f5516616982e705b2227aa2bc22f22754a161899284a8ab1e7c48f87a29eef3ddc44a5453894e12a473b545188ca437aa27c737124a1ce26b1ce79205e019c6b4cd691ae6358c8b2544d820a075280dd01b039944e689c93471db73b6c4455431a8622242915c1332455512e338849f21c151263848f52a88f4f34a22d0b1183950e62139438a88716e4a20c5330b0d50fe8ba8f8ca6d34da4442543d8d4649baa1dcf351cf61ab43a054399bde4d0aa1bd2150a8a1f3aa1ac2e1113d50ce0ed8097039550c616d9148a85b50b4441542f910e19e475e542d88d613dc823532b9072485499893830a664caaa15c315062e4f82a14c171117605caa13c4211e65509657a81ad15ed508e4479127117644a28d7c3b9229946ce8d991af15ea2bdc5768ae111ae2b7aa10c83b0f3938468a18e11228d507e0ed813f03a93c1e5e08bc3216a1bec44553599bf637c486c51cba3964d62751cea326b1473675191cc9e2f3c5c78351cfa35a2aba9acd359239d50769ac8c8a9dfb402c60c8c32a3373afc9448ef12102466a782cf0525123bf45d5541b9e0a2e9a9adcf051749402e805935a9dd330dc77453e181364f82a0cd0a31125505e2508884a82b07943338882a82712ac4425411911a1f4c3e788010d6609aa9eccdd127b14d1618f9344a81f076c04b810524554bae14692eaa3fb223c1dd91fca69b37449a65135a26a2252948d291111148a62b58eab24513dc61a98f70a81b176c23391f6a42f485c44952f3a1460d2297ac88305be3d22835c43720d5489618b9224a68f4d1c4474f9f9f3e221a729ce53111e396497a92f2a17b42f44454eb785d63ada8f8d1f111253b8e91e8ee2a81748f443d8222a32b46ac8ca5315a62a2222a04c85521d1501e21687f31f09501642c90e6a80744441af889ea8030c5418b8e74a7ff225481e90e2a7fb02747ee53fb9bea4af29fcc83911294fde33785e724714fd6352888aa7e72254380885522694fc644993ef86a6444a9f6c31525cd4fae61a8ee8a3ff02748ff53e98e0611f47a853e7808e44629f2c1dd03ae227a9f1c70110b21cf29f0c09d1ce94f7e216917d22354f7644882f722914f6e3808894a7b3485429a879ea21f14bc88753d78fba1ab43e753d5a5c239ea6f6cdf91bda458a9e9c1db02dd49463529250a7a3472c8e653bba77642c44475369a6d210e44434d639ac635940b753cf983a4f369ad8c3120154f2e3f28ca2a793) (ReplayFast.packedGroup 6 0x2fe2aa6d54917ed473e8e7954ca1572c64855554b9556552aa87d50f112553760a094dcabeb57d44484f179e2e2242a38d47111215546aa8888eaaf755ec4415593ab26223aac6d58d112935663fa8d58a4b7376492d508ba8e22242918c57724614a169428892a8c7518c4485541a4f2224aa25d44b11094f666ea93d8a6a305049a8540f8266503a929d253111d54b6a968882a5d70c2497552218bc61e0c2a592209dc314e477055a1ab425502a56d4ad2a8146268c4908aabfb4f348f18c1cabf722242f2847f0cde3f3aafcc54b270d57de0a2805f02d557d614782df1fb94e1e4448481270d3876a6d8e1d20c557ce1d590e2abe330845ff8c0aabdf08b489d55ed8ce24bea9dcc76b27714d769ae908a9acb197c3298f8aa62f4f446109316a0ff41fc6b29106abd72bfc78955a1ab4252b2af4cbff180d573e79a92152b9e39ea75fc8851ba63afaaf3ce7b1d1640ba78bc28f1db146168c28f16abcb152c75d55e3a42a1f52af0c8850902217497890e125f64854a6d87d50a8a1ab482655df9bc239da827c2df1e463f728a0c4772281402e442904d2016413aaeed3eb2bb7324463f8e9924ed5766941944ea1db19fc87655d78e9244faaeacd55232146267878e032311574e14794309ff710dc7fd50d3a346468486955d188fa3fcaae7c6ad0d46453a777c88910ba120433c854d2629553e5e6954eab43572c57f52c3a5865682958cc852346325480f8ca71f8e4ac286ec43521b9430680f91a11f8e43047888eef1e35573674492d6ab9742cc57055c5ab8a422aae4d0771d39571ea0e8c98ab8b56a48c455c39732222c4468bad216a5622ae0cbb52b6556feaa08e0315fd54c69ad9530ab7b3a2473c55bb962e42aaadccca10fc2328a9d8cd5b276156de554954aab6b4abc96255b39796553aad8d19d1aa956be2f29552ab5b355456a55ab910a282499b917eab53355478a55a797822f0c78386f711414ac695891a123bf43047775515aa2a477aad2cba31769568e5e595a1aa9e2fcaacfcbc105062f0a98cd3192a9d554641c9550ab3b549c74592c4aa832b54aa0559b9d1641daaa0cadf275e2ba4aa05599980e4f3aacbcb131e2d56566aa8ad515d145ee4f98883110a282499b8f0ea62f4fac8e89395193232ac8d19316a30f461c84553d5a5764f5293bd1d1272a49dc8bd55938d4a20e495355918b7214cc2c2558f807a4462841c1e305e6529a8eece77281b11f4a064e9d9d3a463c8ef8da1a16a2e5a6d2c2e7229936be6d78da504ca36841b891dd21060dd2ac6c3c12b170e848b05589a302477aac3c69922a1561621a92bca68f1d249a355839f1a404489c552995ea54a457b4d8b8392362c0e55581a6d24462abfc52b20cd45be7da916eaafb465c85891e6a2ef45dc7778ee721815476a8e92d0aaf7109c27c916aaaf31534a305577a2ea4292abaced5110e39ec21a905caae71ab47de55718b7214c42c4556f83d2075c0e8556da09a45aa99dc749267551462f294509c531f7c29994db1c523b02ab5d051210155a62de84270b054b0e5d6888d11162e6485a92c2aacf4b947ee545188fe5142ab2cf3508d640daab1c49f110938067008e76aac34b947c6555f83ce0752929c46f24a5557635687dd0fa9556e04e92a2aab304cc9965557a93e423477390d3a03e430486953798e024de298ccbad111a2e8c5da9318a1db1dd48765555833a416aaa9c46522dd55463529034a33337446ea85352661545e3519516a10350f49c74ef18d3a40d2944c5c50b9239eaa93caf52a4e2bda75fd04d269a10d4805c90321b9495644a828f24a93d067438e7aa23754b488d8f40a20b44148a452df87824b7a869cfc71dde4ac28dfc48110ba513aa4fcc91192a527a8d3d1a71ddd54ce44a839d07824582a98d5312a6646fa8ebd53323ad5496a98952521a6402a8cdd53121a654948cd51adaa62434ca9291ad1d7e4a247789081233230b278cd5312a663c62992d52521a64c928bdd53322f545dea9890d32a4a46b48bb535faa62549486991ad26bd477ea9891dea31b549486991ad23194616869952523094706a9891c0a01b54c48064f0ba1a63c2a8c9d53121a654948d691929d3b434ca928e9c9e1f434ca928f0ea307434ca929182a32f54c4a9290d3235a465a8cfd0d3233d461e8699525230d4d76869952526b93bee86995251df53c0e8698f029dff434c77f4d55aa4a35528bfd52521a645fa780d5251e014c2ea92930b158e2b728f2d5312a4a434c8d691e49f8f54cc7e34eefaa663bbaaa7d53117c15536a928ac2aa97549455f5549aa622f8a929c76724a5457644a915d11aa438aaa3c5430fbe536a934c60f24d1446e972911aaa8b038c898518faa4a54c48698bad231d4c5ea9991a9262d550e7018adeaa832c045658f14aa7f52d4a9ec83900d2223aa9dd52521a629ec77d55398356227a789cf131e2d54de06c94b69ab3414419486a50f4935c66b88d59276154d6194832d22a554ce679885f19e954c64488bd72a622f5c3828bd8aa63223c1498bd8a1532bbc854552fa45e19cc327552d9e8223dc799552b893e2212a94c61303522222a93c1b1035a39e2a92cab502822ada9a7c88915c22bb49a75523912a0ea414790e2aa43224404b82e31fb93b7e44a828f1dbd547e5e091ef1785539e44a94e722bd))))) (q (q (q (ReplayFast.packedGroup 6 0x3282770c3c120913ffe0a28ffeaccf599c770968711223644186829b26195a1e1d5830d027e438a770c8911dc20a8c8298d912d0e220c24f86592af648f41b4829b29ae4dac77983691dc2535c9b5829b0546414c6c88ee51dc2535c7b24ee5a61a1e1481e94d3008e45d47724ef3911204e4986878506260e1481e804723de45d477251ef9dc63cd402388891ea2403c23b910d1cf6573c0cf81a11d1647bc73c8d570592401a771c5330fbe1e82772d67b29f63b947718ef30471366e9b4936c9dc33b84b438889248e0c4c6c9878506d2366c082936a9b37220c24f86592af648f46cd957b110648f48ba90849b37366c334867520d2220ca3b874908ee1dac3b08f511f161c449c05069a42a4e043d092330a663cec73d95cf257a4c0438a871120d1366e441849f0cb255ec92c921527021e84919852b0a663cec95e8f2b0e2a1c442108fac9dc35a1c92387850626364c1b48ee1020a4daa770c883093e1964abd923d1dc221742408671093e4bc4a25944f242a1ab43d0853320993b868ba9085acf6452415392e51dc6487c1149215210a1e847728533207639ec8f795cead0f2244b43830d1dc20a6c14c930cacc70bdc7c64ee1ad0e0eac1869667200642948ae90e31e7645d444481410ce212047159159289e57e435686b11dc14ede44882991e6e48fc023911922fa22447c690cd05ce43f41ad93b71b61502e2998e390f3542f637f888b090219c47959453084a59dcb4092231bc63aa481c90bc9ca31e749c0852b1ca23b86a2992fb1dc15a1eb43889106d2502c90896631b360a6c14c930c9b372244171885d090219c48528fdd22ea504ca2796812cfe091c87f540bad0e224442e9221090219c4b33923d11161fcca058d9b2d0e502c448829b05324c326cdd0a522ea513c35894532cee476c79584251bc643ec3b480971fb93b869118e7aa3b7120497d885d25723e1c90a85330f364144784915d02824e82a69c85d244212043388f5328a6534aa05c88b0fe6224442e9221090219c491e87851b260c7c91f95f5281608ac8ed9689214a3f748ba82e9289e1ac4a29967729a63cac21293a79bc643eaa69c48125f6217495c94d2ad130c7c3c287f31122217491084810ce20e241c0905329ae3cdcb44946f274e3b847c691751ea65244a2992fa9b3336646cd8ea8ad1339f442e848110923b847c691751ea23d4c38d8e7728a64efc92756879122503c4444e0b8dfe222c3f9879d270214ac7959453084a43ec87e8de31c153b860239119015202bc7704d6980ca35a2b31c8911b260c7cb3154d3a42a534c7c34e399c5a38e48ab568588fa1cdab41c48110ba3d4c73b4ee19b0e3b840b55681a6d2436ab3fc6b31d5159f63598fe0acf736646cd903aa75b2b4c9d69596a1070d548415079a32a56dc83c954aacf314ac3ce56778ce23acab33d667112159d67a39150ace71fdc87f5669833e59a2949c53f252559c67559024a61b0da4986966d2049558e65591a3203e3abc8ef91a1194e325464293cd183a2ffc6035667acce220c32c923d248e0c341c5956327061f7c442957b242a51dc972914922ea1c0496c566f9baa376429993bd0f3559b60808e74acd745d495e566981b63efab33d66711160b8c9238d9307160c7c91f8fdca423011c908566786d2599c1c594d72049599e380923d214a45d4442940f111221642f384810ce238ac95c8f61274239eca09842b24d63f7412887690fe643f2b32c30d21fd3a360d28e8cacc748fc79c566195fe42aaafcc88910ba57e2b0cd35b2c31597e3ef8e3120c551ce29e852728e55976441842909f2450ab01d3652c05596e2409158aa6342aca9850a3a146224aa77c92529dd59665e79548acaf27cc4418885141245ec99b9655aa2642ccb035653ac0e3c3c8599512ac074654adb4e459c8a580aa44d489110d594621b8f2aac9f4b5c7439482a02f3d1c80b564d886a4b8ab24d649271d57064468bad216a5702b25c5e721e1592634f926e9e3722542eb94ba9b4b0edc6d24fc79f8e3c6ab23d051107e4572b22d62d2429590e670915d0756576ab20c1392751572e78995cb23094d1e2369346ac7f48643eb4ebf9ba23afab1ecc1d1dd158ee9f09018ac731fb43ec87a49ff7221c3398ffaac6f506c5dc5635983e3ba2b19cc2126b6586460555cdab9a520aa6cd4d922ad3af6443866f0aee10dc75e528da45e4a32b18c8551e763702aebc46b2bad58be90a8e7b1c5e5152b16c46b0e921cbab15ce111cf557769e895dcac532eb44468ba32c122ed45cb90b52b65589e2979454ac4b1a748a84f09a0a220e48714eaf9d5e3c229d7d3af2b2d588e50e9465143558862938e7aac3f49544758dc0ac3b23ac871561b9dfe4672b0ccbb92c2f2f3caa6561597fe4782b09cf371e7937061478dc0ac230eb4034816eab170efcac5560f972e5822b06d1e3288d56fe5658ad3232256fab05cc0d18415826844954f175a4602860cca72181581e56591832a26550c9ae56058e921cfab01cde3277d58066ea8dcf271d51462519450aa732bd457b907b2a715336a668ca6a5132a7c9448aa0a38314d4892516f9b96370c8b74f05827e50caa43cdcd0bd2521a81fcd331a6240fa8dad1b51e093b267648f04a36f46d48db4f119d9246da7e3cfc71e213abe7e38eaeaa9355248e055ffaa92) (ReplayFast.packedGroup 6 0x44427b9cf732d4e4e5a7adc673247136961a881e31b4947beae191e0a1870bdc1e390c29ee73dcc1869246a9af1acc87952338fe6222ab3cc6a31cb53dce7b996a7272d3a561dc8e94accf0bd416953a78786441ab4ad00d23853dce1b48f73020a4daa7b9cf732d2a4e9c44196671122491c3c2831d063e2214b3c86592af636c4919917527c23e3499c8f291e6e573c023827d200d48ce6d88f35111204e495e8f511e7611dc73d92330d46535c8f78f36acf30da4b3c810526d54e9eb4a92470f0a0c4c18e831f2442220cb338659110a55ec9d38f5b0d662244a69917529f6011c79b94e29eb721747ad94372179534e9108369274e534c082936aaadb41447f15667893e2212850c34f04f24282b4ad69511095a4e29587830f39390669a8d391c815a564488f732d2a0c7418f9692ad2b0da4b4a8f732d4e599cab693b7204a0404a6b8f092b1a1dfcb46885526fe2224171918b24223cdcb498eeb214a576489d8263201e08b4881947d205e029c886816ea76f3dccb3390530e025632b4acf732d2a0c7418f9692ad2b3dccb4a8f7306d255b49db86a52d1e1fcc841966705324a0c852917505ea0bdc8df888921fe56341a7877f1e9e52143ce900f221a3bd2b4ad6931a6a4c32886c37f22194ede78494d722d955b60a181c51dd55a4e91f8eeaa7734bec7c34e41863e4c327b9c8851ee63904441865911161d9c3f986a5085a43f424f8df71c223fdcb5393b92d261e147f18ee3108255b485e86f1276d5a4e1b49692a76f216c97b4f739116390444187670cb210b424f87f30d4a3dcc1b486ff276e489cb4a956d1ffa4e043c29248ad13039473c4ddda05e0a14a424e419c82225444888392d4e1c04a02940f111143e632d90f89c8322447208ddd281e22226eec88511220c7418f923f0f0a0da46ee94d72d1244426eec8851122222c3f990a51fba45d41748ddd29a539064488e41281e22228edc74b1f79390644283691122222c3f986a52cce4884338813f1c821dfc3c0902528a6535c8529175237e476c9418ddd1c1602449864e0b8ed23f72720c8850ce2224444587f30d4a599c1b48e4129ae4092720d0a51e1239048ba879d237e534c29c92831c1645cc3b492be9c831a943f98ee3110a19c4240885d214a3c248ba9381237e534c3d78e411ca2455a95fd23f1fb95a9eb538890ad17354ca578e7a9b6314cc3ef9062abcf579c77a526783d2499a75cc6b3207558a6ad996292b3e3ae4a939512ac4b1e04b1256a7ad4e225448d93f2a1f716f42c25015907e4052b43d4990b115a9eb538884a4a3222c3b3925111153d6e42e933a9cdf529487f56a7a48e1e1418696a71cde220c32c849f2af60c7c18e83691eb6414ca6b8389070a3cdc9b58e7d008e5a1c87d84f71fc6248473491ef1ce636c287dd16b22fa4f8488c4f5ba48e1e1418683132d4e39bc4418659093e55ec1b48f5b21f65a2c919810526d53d6e73788830cb2127cabd88890ce221749108481274e3d6cad79215217a14cc2a28e2b0f9e455c31f86b11c6a39dc21085889b63011c1b484f720563f8c83189210a6647bcae7917504fa36c2b43c85d2d0e1a743588ee3257d5a2e3a484771e525a2a919d2151fc6418c91985331e7642f287dc3692cf204149b55679a74e14ac4418659093e55ecb3c90630e2251dc90a50bd9e6a55cc73d53a79106196424f957b1e5610848b584f7242a4edc9c087130e1e3eb29dbc7150e223eb2737c8830cb2127cabd888b0fe61a943b3842d297a3b8ca3b8ff721fa55b47bf8fe309f613f47fa86f1108239a438a88a11cde3ef2b53d247063e0c7491f8eeb248e0da4b5394d722225a24a078888ad4f491c3c2830d063a0c7c91f8369214a3f748ba82e9281e5a9aa37c84928dd3bae9088f38ad13535c829830d11161a943f9831d063e48fc3c2836929a65a248ba8eeb06ba4eda6eec6ff11161a943f986712442120479594531bba4e9cb3b56a791161fcc3528ee3111219c442e92210902534ca2786ff1e561accb538ddd217a59dc87d8e4522b1442644493bf270d3d6e79492b922ea452282dc883093e19647e2956cab1b400c79d82e31fba024485282f705ea420c908836921fe4094986834f020244ec11695d9201e120444481392b1a5214824920d20b63d6c0f0810f221203049998e78ad4f190cafc94529fc748543d195171fc55a969948e76acf3545cb3c85330fbe1e8ab3cc883093e55b473d842128ee3cac3879678abb3429479c91752bb248faab6c8830cb255b2a37c7f328dd35a68178d691cf15a8e19583271f7d53f609a94fcad43436448390d69ef31fcc29587891ef1501644a85e728095a7e082834aa10b42142c1569bacda39d40238f62accf599cb4d9396ad3b049c73c569bacce225448d93f2aaab07acaaa50f98eca43e2b4cc1250246227ab4bc17b21714c5e5d094b9177655348dc8c0b2a92472498b5397912a1c049cb56958a661e6c71b858aad27041481250f990ce20dc87c4e97879a07dc74b5691a2ea52ac7a99452a95745d49d0546ba8d652aab47d673109214dca36568d8bba4de2b45d14920d345d47a85085a94a43fa8eecf2b23b959b6084966ca26744cc4454ee5a07a0d2aac5c3132b153bce53d90789b2332cc8d15687a442514473b4df9884e45ac6fc9342accf599c44253cba796)) (q (ReplayFast.packedGroup 6 0x51ae3fb946aae9b10b4976574b910e10d42de8f2ea18707bc1b390c2ae931c049b8888ea9633dcca5857478282052c9215745912a217c42e916102962222841c093007a420a7a0cd531e824b1a989c13f26254f062f393c0ae8745d48df514d83be4532ba0d0d11d0a49c2b9fd4a51f1d5cf642f885920115cee03496bea8431fcca105739863e3cdab9bc7ab19215cd610e8ef7225d5b0e14796c2abbb192c32090e4a5eb22247da885927415316a6292f4ad9331fc60691c92d925772b99d6f71cf55cc642a9409122e43aab97cea50a9a4e4ab0ad3cd2c2a307ab96cd9322a5587644a961d20ad3a4e7e18e92a78b4f148b2572ba44e16027bbc85f10ba3ddc44457299106127c92557279ee6224ab92c893062e4092b91d17d1e65383e9b295b0add30eecb7455f3abe6225270dce1b1c1e455a89ec88f1b9e375479a87012279588e6eb8dd52c462212954ce0325522222b90c49f08d61d9c27b842d0cb2137285fc891061a1c0441c831f063a48fc845838b257e42fc74f86a507060e343c2946f0fe61e7429c81db02d5386670c8e0f2d415bf66e296fca21b473c53d8f0cac87590c44a5689ad12221aae5d5cb23093bd66e28ef4ac93223c3b39648ad375a6c443511ba236220a9b1c13926c55bee18996fa9df73bec88650839a66420ab58cefb2d6159d67b98892ac5358a4446530da61a224a6e5cdcb2ce9556632c9558a2b3350c8ac4f1f828a3c7ab5cc7812d714c4632a9310ad4f5a9c4494e419c82224aaaad55511115c7e24f8f5aab17562c44a5677acee22126e0cdc11129587eb0f8894abaf575c4475347a68e223aae9d5d3112158066eb9600ab0f1bfcac34dafa14636ba804c8952012457a872c89521de249c8725013a0262252798c5751e6143e63fc90f8a9fb0c44a7e54d7a2ea535ab50d6a1110951463819450a81b1c0ca065271a4e2304aa04d4091129352e6e38dcd112a21546a5571d9a7e34ec963571b9a8a3504963571997321b6c5cb52a5a54a4a1ab8bd2151cf65c563569384ad0f1174b4357138efe20ec90e4ec386a63b0ab88c35321fd3a560ee8e949dd33ba460e8c1f2e1f42c45f591e0ae1b1964b6a4fa9912640949238fa928c1543e44983532a1d5bc6b78888eae171dfca04533385724cca79dc1411e7620648af568dad1a225297fd2ff1cf54b3642e92cca88b511477457099d124342a65c83529955c1e2998ec0ae0b210442188a0ae0743cc7628d951af24f827b7cf1d1edd362697d8e7aa13342646a88d889edf22347b788b521e938069a99024a7e30c3c9f84e259c4a3802b80d4150cb2073a86cd04d21b15bfe29c852f02e14a3629d852725195bf62a48ef50f2a1f4aaefc063026e05aaaacd4152ab15bce6eb96f29c47388caef56fb87925902938cc15277649c2b7cc89105ee4522b7bc53326614366398873321b15bd69b993e4a77b486c9de56f3910a413473d847721b1411629c904526694156442843709524152977c10528564bbab78c21522a55bbe29c8168addb026c04e93e1218a480ab75c529264d5ba6033816ca6e7223c1d982bf26e55b9e9b492e2adcb08549f656e3a7262232b70c883085a19948a156df910e04141b481ed2d115b7644783ad051e454ab6dc139290a05c2b44cd4721320114b445127a47a449a6a8d0991aa23b12b6ccea51d895016a028894a2534cd41dd9090a76335b49d89128adaf19642b59340adab15aca21521b8a6e20ec90d54f5a9ea2222a02d40512564cfab69c5dd2da320ec8784ee1878e3b82b67c89306a60c3490756cda0a2592e44a88572c95544644583532a215b2e60691c927a247448ec8fc7234e468c6558c99272a4facb64d5e918453d362958f4cad8f41441d690eea3db373c6e8903923d95b1644994a522255b0e828883b22b9453e72b914ead833aac88955b1951a221c53d90c72b615afe09f83ad1b0d38ce71b8e331d813ae639e8eb90e755af63a88759114155c63319570ad773cec42c915ead731a6c8a856b7a1465382b5ac88d06c608c48795193a326479c8d696b3a1622faa798c5ef1e61515e10894569dcf47a477355a1ab4256fab58d10d2b2d5abe60f93cca6235054988816aad5b45d439b56ab9ec23edab54ce9f22a54cce16090489f3f38449684d859afe36147cf51599a76359c8184e459ee62232919d23d04320854919879c9ca309fca4254218a6e5082705d0a306c60da43e58549110d3bd62a4928c9ae7019c6b982b49e9f39d4841d35527cd4ab6569934f15de4ab2b47cf95214a505c4414edb8ed23b6aa39cdc528e544369b291ab152e56dc56a917f2b424612a3ec317062a48fa969c56b25a5440e21687f30b15576644a83ab060e438a775c21b284548462bc9024a6ff22243389290ac5b1d9cb16569d8f5a3242a4dc3612221572e8c195caa6bb2b849ae5499901a201c3ea568788e6437a76ecedd0ad65a1ca4c949aad0f15ac76e9686a61f0ba49874f1f9a5e3c7c0319122a58f2a7c55090c7110e4b1cb4e536f912a179c9b7568d8bce43aa8b4c13d22d156360a09168a57f4afc44853b7a7c24a94a61547b851e51eaa1bc85708ea1832aa1cacb11122b847019192a30b4d948d58a972b6e46746aa95bf1596460c8c295431e25538e8ba9258a9a710ac9a1527f9c5649fa8a2c8830ece10b48a256a7820a) (q (ReplayFast.packedGroup 6 0x1e14a0993b51b8a37242a48891013a026c04b903d1106221444a867310aa3cc42f793d70a4e4394875904d0f2a41f481156218a92215479893d72c414ed644893b5172e222c44993d5196657745658f01221a2b5c8d988870f0a416c0e294130372027404d8097207a220c442889519be4e5c9b28673111a21545f58e0f18523bcc95695bf236e42ac9ad94b9110e22143398ebf112a2154384870b1f4248bc21b925f1e5e417427b94ed2c5d52e6a04940521d641444448ae10c82380c78a905d1e2610dc5d08eed175a2eeca5c8bb51d0646e4aa4954d27c25b246bb8bf302e235acad9819f25ad4ed644993d51966221caee8acb0f0a416c63f94131122027404d8097207a220c4428895272e19cc42a888f1d7e0b6c9da8fa10e1a10dc8a4925f22ea13dc82a9215202d4ed63c28887110630a44428e0f26ca3bcc5699191221a2b5c95693970ce63afc5f5889510aa337c6488e991e0246cca04940521d61904314905d086e3bb44468bad0d6242d45ff93851f7a540c3ef8793242a3854868904d22a23c649da8f32a02f1ccc9c2505d910e3afc42a888524be3cbc27b9215270a1ab473d95470b861ffca6553d5a8562242970c88509fa1dcc8704e49910a1ab473d904d20fa5a1a746ce8d02e145e6a719148a5674da485185ab1d8952fe3d2890d0f415bae5d096eaabbb57742ee889511260c7c18e93e11121446e1b4936aabbb5774441809711213ff63398ebeadc710dc80550d9910a1ab486c4f0f9e1e380c78955dd8f0a416c0e38891013a026c4428893285640f444a883b10aa4394aee90f10c76219c43496e309ee13e48158ffd2222428c3ea888d0d5a0da495d904cadc7026c04e903d112a1c243c2905b107657744428fe72856025c0e381c128265b8c83e870910aa22147f3883b0cae1e146c98d9522360cf4a529199297e1f74805936921e6538c95988850fba48543d4900b086645e47d052b38faa1f7490a9439201552fea5288850f4a1e8c3e78f710a5e3a944458e770d4252fc805511b90aa444488d90a308d222341b488871d7e48549c592bb25655b8e9f08e811af239dc92f9369086e5b8a7fed4a51ee24874445525fa4be221283ec7330e624382b6cc47d21c1443e8878fb32db15baeae08bf2ad7b5af460a4fdb84ea09ec6b1505ba0b6026c448505ba0b6224404e90c511253a3ea96862521a94d2e191832502d542b606d948e9f5b10b47d64f6f9ede2232a84d509215a4d2aa5bc4692a594fde91393278fe614dc99354078a723b02984c3532611566e9478d532b364b1a927c70b249d55161a983690695446eb91911aaa473a946d1c8890bce4e1a82dd05b111e071c0e294130372224c6ff91132d8a4fbc6d183511116224404b95231106221432c842d2a8a22349238367110e5c7c2b5940727ee17747e28539111252dc1dd8e9f02e2451ca969485261e13fc826909305ea3a2c14f8ddd1d1d551644681c5038e416c6598dff214629ec9f7888b172e224404e8097110627cc44795231236192c6148659085a5b147e285810a7255142c1886910ce2214449911306a2368ca0981b9248e0d9c84988870b7e16ec7ed864b1122025c4418659038e5b1492388872ad23fac0e2905b196637fc8518a7b27de222c5cb809d13e6223ca91891b185210b47e285810a72551431d88851126504cb75907d102e206c7fe91311d4a3fec72492e127aa39dc826845f2a593ff6443888b012e220c2168659110a428ca0996ed0d66099c7d0938529f210dc7fe924120b941f632581c72d8a4fbc4458891012e220cb758659085a491c44395691fd6071482d8cb31bfe428c53d8b97013a27cc4479523123630a47e285810a725514442889320fa14e4441952322623a947fd9016a0fb5bb4359826710aa3ef4a7c8f7f1f593f6ea5b83bb1d3e05c48a3952d290a4a747ed88890c3e41f280bd1311d4a215480b55459e1a473c985936520f22b648d98a09110a4cdc9928ad5215246dc447952317d60a3c7918bff19be3a0489888551d4a4e1caa2920126ae5d044438a8d1ff622348638bad2c9e56ac8de95a1201a42ac8e1935b17722f3caa68c0b18424fac75191d7279a30746038bf32b662ed45d09185202f3f9c80b8e76a0b7416c4425761885a16028a0c4f70e924502bafcdeb22d55d7642f885922c15ca66eb8dd31bb2217485e575b8e021c14af9505ba0b65d6c0e381c5282606e49f788830cb2222c3f9842d2e5252f474f888d075605ac8329675110d416ebad8883038e0714a0981b9112a221444991132d8a0d4c44586592af652f44469751110e3a7c445972911061d9c21686590ad641947e2905b02d652dc7bf869f20a21c047f6524b9e2a492c56553efa7de224abadc0971121551606b9544aeb322148ba8481289559c62b5888706d259c2babc0d926ad54ee547888313e64cdca9d52ed8caa4bb2baaceab20495b2e489857ea62f2eb45dc91b917d640344468b9711162e8498b931d176a304c60a93bb2a9a1d6cb65975397e65734ad94f3b97324c5a965d0612596417a7c8cf911e76455ab22c7670d4a1c0441c96450f495d4644981052a81419629c8f84a9cf217c42a94e69c6f38dc87e8ffd20c947ee14791faa497025c04f924aa23f0b7c88f574fa54650ca8a2c8832496198c23789052289599644983532cc9) (ReplayFast.packedGroup 6 0x57743ee87df20163d6c40790510f0a4ed4322886710d221543178ebf2c423bd47464d939b02364a6d1c8892e5e368a959d36f0c76225444880971106504c44995dd0fba1f7c80593691eb641449da81c1038e1914446836927e6215444287a90b564acc9c38d811af239946ca93e0abbb22549b78f5b20a2224c0e393b5282607040e287852bba191431d8869112250ac04b8883111a0da488894a5110a4fcc42a862f0c9606e4a4c93870fa61f3c3598f4b1d12399492f94cb1cce51027a5c893112a4dbc448942b0f0a21540dc9413038207140e395dd276a025c322863b110622347ad94990f9e1acc3e993d7110a4e1c828836927e6223c826900b26d216acb3f90f31b023d2c7ed8d5b0592358c4458d992761364e0e381c11b2539964468369038e07049b485ab1b2743cc86482c927c2364c9d85499a0a2224c1b49111294a220c434863b0c96221475294990b4e4acc92f94cb1cca389c8268e8b1ad63b02a4ccea511260da488894a5110618ec32594990d5a3bd49c993691c52402a6b5c5391ad642640b84e27912652944418e271d813d6e44981c7276a504c0e0905b0f0a4dbc322863b112a219c43488912856025c441888d06d24444a528855110a43c47ad936f11262244a0981c1038e4ed431d8097110622341b4862f0c9635443ee87df20164da42d5970329c650e490a4d51912a1e149b7864511262244a15885521e21c340e393b5282607040e2905b0c76025c441888d06d24444a5293f3111e22143d287a3247a14e46a892b32a4622549b78891112607040e281c70f0a57749da8645285622341b493f3111e21540dc93690b564acc6c08f4b2e063a9416387cf284659fc6cf8d5b2a153546448888524be354427c84f72cee3ad498b4d51910a497c27c84f71aa23ee48ba93169eb73d6c3ee87df2056402c83e93690f963a942d28ec49eb71f543d194db0d5a41f4713904ca62f1cc4a1887cf1116389c3508e7a9aa3403c39993850f9e3a947138d51292a53d29b7d5dd15963c045048eff2356473c56b91b326de2e5c44a9413110a224404b88831de64ab48db88932856215482d93971d32324466f8cb3276a1e1463f81c7111a0da488894a5262e22549b78891112657745658f0114123bfc8d591cf15ae46cc5cb80971de64ab48db905b28564e5c66f8cb31eb6179c4448ae12a0e42ac9ad96ff18525b1a7adc895282622149b7888b1122224c5d695dd15963c045048eff2356473c56b91b3172e025c4418ef3255a46dc82d942b272e2fac42a8cb30f0a3d6c6a590eb185256fc38590ab26b62ee48dc900d2782224404b865911054f069138895106220d45d6888d19be4f04327888915c219d43348e031e2a569c7898bcf174255345da96c8a62f4394a0486330bce17bc4448ae11f4230a4701950721564d6c5ff93171e263c54a9d94ed1d7e10dc92f900b09ee5bdab7fce03110a220c99b89f314123c4c78a8a7b264941162999102ad8f3a646488c7f17fe4c5ab64d5a32d914dbe66f88952bba2b2c7808a091dfe46ac8e78ad7236622146598893276a1e1482d8c7f038e0714a0981b9112230a404b942b110627cc6488e99272e21544478beb1de63a5416d92ad26de1c24385870d2d8e22549cb888f0e1a1c2444186410c52179c7768889208a2232b63cf5b2d8e56fc85591b5111a0da484993dd22222ffca52834f0cb2489ca9c93c111122b8482294851e2a3e84b7f8f13252616046fa941b21a210b479d536f9596282477f91ab239e2b5c44293371de64ab49cb8beb112a2154614889319be3c048d98cb30f0a31fc9b7940921d6222457090510c8218a47019507215646d44468bad216a0da45ff91bd2222403453d94a5264a3c54789941b17722f3caa696c918162fcc8e495c127a22e84aed8b9927d610b46108fc50b025d0429c948ea08b224416d88931d2a0da484993dd222252941a78421290a41142c054e99d3e54b27adca09110a3d6ca9d575f910a13e46e886330c525d7c805567b88d645026ccc1c5282606e46c98d992cf64f849b48d7729d23a3a77ac8850ce6551c2d2900aa76343cc7548f4b058e4ec29eac88d175a4b5c8de53b591264ed444a831d063e4f8444853b5a76a18ec322889327aa32ccaee8acb1e02443456b91b3110e416c63f9413112230a404e809b012e40f4441888519be4fcc75f936524862fac7078e031de64ab4adf90ab236a3bd42a1854d21a22b8478a8f1328362eb45dc91b9263a4034aa691c527a2576c9f58c2117fe302a77acef5276a2244a0988870c76025c4418ebf110a2154325889327aa1e1482d81c727ae41744078fa1086e3fec92f8f2f2016428c27b8e2f22225294998505d91264ed444888870f0a4f544468ef5110a025c441809d013640f4434886710aa18bc31d864b0c8a504c809905120ba4da421b8e8d0fbe551ca3093850ffa1ac4a6b94cb2db239da8a7c88510aa3e8421b925f201643648158e4d2a0a453a746c885086e4da43c293d72486504c04b88831d7e57740e281b91cf64134a7192592d0e50443b98e771f163a0c35893e10f9635dc2c98e8c9deb4ed44489413110e18ec04b88831d7e0274449809b207a2154325864527aa1e146e48dcd1d02152477a962127c24f5c29394e324b23654805949d0b26528cb7e873121e14ed644993d5110e)))) (q (q (ReplayFast.packedGroup 6 0x416e82d88929e8352bc7a0505ba07a491a9b7d42b2ebd3d8e5658e03230d3536a008d4d1ec552de82694b6a35f0bac8d7538d8a724e3449587a0a47348e49b79247111948e691c8883012e224291cc89326de071c8b6923906c6223291cd36f2472071482d92551121416e82d8e9919222a34886930b14123bfc7798ad923663a349a79009173246dc9da9413110e22143398ebf21a24cdc91c8ce119662b844448c7f17d22244614809713e62ffc53d95b1218e52b47879530a01340240e2936f247249544485009a21a4c2c5048eff1de62b648d98e8d269e2b844428e0f295a42ac8da8887038a4dbc9da88892472504c3398ebf2012223c79a8d932906492a804c89520120f244479161212a1d9cab5524b9d1a222491c936f038a22445ff8c29276a43446708cb315c2416c63f8e0324aa223c5f48bad237a40348e193d12bb64fac6108c0b2a9a2f3c5dc941b24963c4a91cc88711264dbc0e394132472220c8e486450c9618ec433886911224f3475f973f2832453a8e4d1c9172e222c91c8e8d276a4dbc82d81c72d724dbc0e393ccad73221c3bf88552a0a220c659889328262214339888d204a402c82684372d723e8483e8e0aad7344349b28ef315b24d3c98591b315c2220c4428e0f110e19cc3bf88552a0a2eb475f8e7b209a52dc565889129c630a456a8ae921a23a646488c7f2d7258ac3b394f90d962ffc4478beb051e2f0c78c562bac56221ab5cd6b924623bb4b8f4f1999be3c62a82c6ad2a0a39347665239812e22429e6d75f111947268e481c726de45b4851888711261914325863b0c5e219c4348891012e220c9a096c5229e0d8c44651c9910e4ed4a0991c911064f349b78893038e45b41b1888ca79b1dfc42a93cd247217bc8dd8fa129da5b8c442514f812e220c9da94130efe21547a6914f2aba221404b8883276a4dbc0e381c5282639ec8059687086e39dc74186b127c2528c752858f280e44c28ddca8d221a221c9b79413218e29ec7868a972b6e2b64746934f15c227cc9b295b1295a42ac4448883261646cc8da93cd247217747018acb1e2a3c4ca0d885520b64ed4b6b90d10ad6071c88996c522da428c6598c7f038a06e44468bad216a2ee48dd8bcf2a9222444428a09266e43b48c393192bfe4714ab188550efe220c32c96d72ec2094c12a842d0a724d0c2dd85bf1cc2404ca769645209a53a4b6e5563ab862fd46068c21239a30a46488e9923a231fc5fa8c0d18424fac9ca8c992ac54f363398884a393025c4485731ae62225298ecbad28362ee48dc931d201a553460591c927a2474461093eb272a326465591a3203e3abc8ef91a1194e325464293cd183a5bac6034d93911e11ac35287672bae417c3828f08a96f195ca5b4e8d91223a344478d93276a4dbc0e29413013a025c441888528a219c424095171eb62174446945f209a45049f9885d110a1204338888328a23c2479b8e810cb255ec6ed8f3526f639da8a0d1412eba223c441888528be4134bac93f30ce23a0479b914925ca420475f9247110d5d764418e770d621cec79a8ebf248e221a8a0c885086e491c443545fae52223a7adc8850ce2223cb94900aaa2f22143388e8d111e025c4419451276a4dbc82d81c7038a504c3828f091126545c4498e8d111e1c149b781c50e022254b5d88850ce2025c4419451038e0704a0993691eb64dbc923888c9eb7221c21b888d1e565d7c7ad945f2832528c39895e0aa2f402c4468f8f1eb65294a8b4e8d91223a348a0877f2eba07149b7973d1b264ed40e381c12826025c4418885111a19c4240904d20164b84a2593690eea224c9238fa92e5e221c6b2860d1d7e506473d94a30c2e1ac47248f8b10ce54ba8a0d36f038e5d7c446575daeba2232bafc89306c64092baec7dd1d1a1dfc0e2936f2e7a071c7d44e8d838a4dbc92a8890ac4339ec93484790c1958ae44196d70cb210b4b154ef5a2ea574a6c9d413276a18cc3148d93111e224404b85e31dea3cacb1081c526de22342f38705112a5aec2f388950bca071c9238f651eb653b44434ef5a8264ed4319888f1122025c44286291dea504c0e2936f276a18cc4478891012e220c44688850baa18a40dc8e830d3a4f8474691752eba4134baf900b1e6a39ec9b4926f1d0e11ac8a090512a5a17fc30e933b111640a40b84e8d910a1204447944b25f6413479a86ab0e7d3bd69df97292c41376e8b58ddb24bd58864428883209a402c6ed916aa0531acc06a9028aebb223c3558745287a4144bae8fbc9b27179c9b781c524aa22429dad3b51106025c44850c9885a15fa950d0b125414ed69da8892a01322541e49008ac27584c44a4d95842657ba9dac88d26de071c9da902506c6409492390a321e7551c44353b5a76a4dbc0e288910efe49529dac88d111e4dbc0e38f8f294a3dccb8688869eb7071c9238885204a428c75e9218a6df224c9b7831d063e4f8444852b39d7e16ac2d2921529b5368e60982b9182957769b48ea50b4a4e4a9b7c88511260704a09889526de18ec44880971106215444695dd0fba1f7c80593691b464acc9b7863b112a224404b88832826224caee87dd0fbe402c9b48f5b20a207040e393b50c8a22341b493f310aa43cc9b4942b0f0a1acc6ca87cb27c2169486450f3a1e6538c6c992b326de18ec44a8891012e220ca0988932856) (ReplayFast.packedGroup 6 0x4d6c5dd50ab960242aaacbcb012b2d44368868ad6a0f3443456c530ba21a4c2a8e7d1cf15ad372e8e78ad8a323473c9855325a64a464278ad3251e2946569928ad4a6cb4d948ca51aba6ca46aa77fceff23293c3ea5290a321fd4a4e3f992929df73bec7875645a2ea5912b9ad735111d572e77d95caa8e717a4a394df99bf2220a76cced911215c2eb8588949c1735047055757826a5d5a93cd2791125598eb318890ae8b2154ba256d3ada622529b1c30726c5371e6e38dcaa1ab4da475390d4aaa71c1caa9528d8f124a32850d0a11115589637f9624a52714dc90a86a510921e9ab25c77f2c9548c68d992309d9356ec7645231a4623b22813ceff235555ae53d8f0d239e4c2cab5889114f63c348e7902714f64a4c83c8f0d239e58e48db8ad92a122244ad8940f112556c653d8f0d239e380cad8963915b246dc5818a8d1bce223453d9083112a224417190a915da2b8433785dd24723e347ee8885141245d43868eff10b2120483c919d0e7a3d8456a8d5525122a84957929f1c32163cb105027910e409c83c8a091dfd409eb1c8ad9236e5424a078892aad72b2c56b91b3236e4ab483c8a091dfd52c64448ae11c064022949ca091dfd56c67868ecca10748e478691cf2106282479c8eff20f258e456c91b72152542456a81db2b6203fc915550991122b7c8599008aa5354a4b8e94af2a115286240885d29414dde308967a9bcf29ec78691cf16163c44b1c907914123bfab1cd30b15b246ca841d08314123bfa9bcc8911d6a3e32841d1ab239e4c2c6978a7b20f22b648d991b72152420cad88ad4a6bb460c9ae4f1f9a6a3c7a880d1011106127c442510190aa504c449888d220257d4ba4888f26f2191c31c96391116379c7b9888526ee2244449888d2c72222c4429101282657d44478f73110e490c1718fdd071e4a4c9bc862b0c72191c41c877f10aa4a34a589452a6ef5d2c95e5639ac724a4ca0995f51ef2223ab1cd2930efe224c44694132bea223c352963922024de431c864710d2219c41c93772ad62214a298e830fe64c34930888728a63e0479a9027086a3cba880c5ef2202179c44488150c7a18c43138141252622344498855282657d4a585101a8a62212ab5c31f2bea55ac4474daf9b5e4402a58c6b10efe223ca5896790d3a221c9c087df227a16f49a18deb1e5d4a4e44688932826221425489072bea223c7b988870ad64a4c776974b1c894a4e449888d110a504cafa888f1ee6221cba484a709523d1c48388552526428c1b192bb1f021d143a490a32ae94aee95d94531eae13a4ac2529391260c3444688851122504cafa888f1ee6221cba484a709523d1c48388552e963914a298e8125263ea495e8fbd22ea535c8528f371a9e4092722c90710aa3e0479a8e4509ca13a4a244fc18a923f026f3d1751c1322441718f8caad70c741c590bf2ad544f63808e7b1e6a44f4704873aa6bb59549ae52e187163f729bbc88528264ddc97088911bce0a6c85291751126241c89185711cfe3d1c447968f201e3ffab47c5ef0e023d44b47888ca247224414d90a522ea504c42a94532892017c807813f22455a3e7b98fa8a6ef4ddc2548884a6ef224414d8d351a5e504c79c888b26ee45d4b475377a6ee18e4323881d1cfe3d1c448829b25c2223ca0995871cee59d48078ffeaceb1c047a8888d2cea22147d4d2932e963cd29bbce7f1e8e224414d92e1111e1c0442a94131ffe403c9bb944922ea4ce29bbceed1cee489c9bb92931f523d4438b87191e6a3f7417191331be237ecb504fa9a2ea5a3aa25d4252e814b86a0995f49dcf3b9c8ef573d9ee6223abaed4ad03a957b644294532bd93e9e37f8fa6a7b3225438088592025372e6e68fa11b95423e424908ea757036c81793aaa2cf225409f9166ae2720ec3bf97131cf6247c9ec537b910610b47084ddb9d5644428a0cca10fc2328aa2fc70d11293b6669a8d2f1e463b62700ce0111253d6e1d6918186260e6aaa7d54f175a4602a8bd5132e3a52bcace5451912604347b256eba03e3abab6ec8890cf2151c75d55538bd6554aa74c8552da5591624087389a93223c0318d48ad975b2c2c25639907258e2730c1052a895746ae88884a08701a482155638fe636c26e1cdc71b861fcc212972a9bd337a46f18f2ea4db5294331926ca633186c0d28888ac870a7438090e2abb732cc44988950272338479f95db061a590aa03cf3524dd55765d6888d237246f46d0935aadc71f6484b54ed850239428ddc435226d596e42c965aa3ef17c48fb4ecd910e2a348638f12a4634ab4add4f9f9f3e160a9aad35529853c663fb9058ac5722449878fdc9c1734ec6a18d629c1f383c78a507d911234f40cf94f51afe05c41528172aa03540444956b991061d9c352921f2cba498473d4e458b7239147975709ae1249c28a7c42126855af6b5e8c12a413223c14b9208a37346e45d68bb8ae7f224c1b49024a79b4d948ce51c98d421f74a5f4f13952e56daab5c88b11220b8c95f528d9b8a37246e685ef2519492e3c2831327093ec6443866d1f61364e8519754a1d301a40b7961121d159a61dd9668aa6301848914f6b913e1f847b554ad83ce07bc44f508f8f02423a761cec311154ed62de9136a0132bb45814e8d8cda19fc45054818a825202779cb99049e2e5a759c8850cf23aca9fad3f50f49)) (q (ReplayFast.packedGroup 6 0x52528bcc883093e37548bc572fae5e57fa6c4d46f111d496657b931915e953ce6a28d4325ad351e6e78dd129054ace6eb8dd92905449e69d8d3d25ad3f5644782df00d23f548934efb9df6225444188912566025cba452b39df653a644a877f29d15cfe9ae95a4a24f223c03491272841592eb2588949df7224c4418891111a0da47208105204a0c74a948f73111d37ae81295011bfe1e148e45495a92a4b1a844cb972c1e4224aff51dd886e47726f8cdf11bd643f291dcca119464f2c98287e725b949de9f58ce124ed516ea2d8884aca745d48a4559f87820e6aa8fd5b32a9e547cacf8f412ca550e679b9362ad13225442a94baad4b22344498f732d49487644a877f1f4253a2920d2412a0248728d0ceab2341548eaa78bf2ad4b5a94a91888d2d4a128c23185db1122223cb4494390cae0a3c91d8891111e0a3c44696a50946118cb4494390cae3bec442847d2e7e223c44896a5110a3f9c446828f09465a2432b93691baa14d41d6915d0f0a4acc449810506d254046a385cd21915cfe449810506d25cfca8094f30f0a472492c8d88a477222491d847f110a224c77d810506d25cfca8094f30f0a43848e4904caa47225441d88550e161dfc8094efb9df6224a91dc88910ba48eab52d6892d4a225441d88550efe404c38493f6ad4b5a944478891111a548c3c29689112654ac0828369063e0c74a9495012392444444294b72d4a2234a91889306d204143c295012d121f7ca5f869b27ed52dea5b8e7b085237bc936552391260da40829024ad4b223477d8892ad531b84b5451799bae52da77dc1052a815a26b44888f2e4e2232834c29d20d138a65708e29111153ce8ba84e322924294a79506da4d241b2b44c88b11225a24446889306d2225416d94390cae54ac082885524f21dfca80883b0a6e5b4c77d93310e1a45e2867c8490d3a4e02b44c89111160a3c91c8f209f5f48e478b514783da48e40ea55adab5a420ab09c8950626584aa1cc63328715aa644786df05b6087cb5491469a7f594cb07531d97d6585a836d06d1cf5426ead995fea02b223c3809014a87350e484d5529a47e57d272fc6b11cbe512295fd6372a99485e60982c1182941de6a990769acb2e846b25227ab5a566c8ca4e29ab5a38a284dc893020a426a887d5ad2ba9439615e92c6a137224c753909b112a20ec3bf885521ca5b4c31a87090e164da429b888d06d2446c8879226a13730a4445909b1d323244448921718fe224c6598b9917fe16a4547930b1412409c703907923663a9c32b8a7b0a6e22347208f7306d2446c4478beb22da444477d82db051e3c5c18e83552df24afc442909913e64cdc3388f11232a22245708f5721062ba4a94931d18263054b8482c1110e22341b48d3b1a7e3ebcb4482f5219d489e91396a4abc74a64af14efb9bde37ac2bf5557990a47a4aab5529aa523bea6b2d5b11ac950e632b8637234154a6a9494d0ac3342d4b0c4e4997424facad88e48a137224c189909aa34314dcaa551dfa3be32cc8d05703911e087c1d491529aa337446ea8dd92e25426691c8b0aa15f221c2de90aeab8b22245708e032b895536b0b931b2a994eb670193ac9c532ba46b5ce0329a1389e1e283bf113d4ec6ae0960ea9a71fcca2192d129a639ea6ccd74b2179421e03490869ab70a4c4485015a02a223a7edd50915964ab2b1ccba12c71510698790369ccf0ea48ae5545861a55128fed1fd111d4b4e32a92d2a2e74c3c7c652059a6248148b954b7a96e220a72fce5f0e7540d698782db20693d2e5d19088a9333a9c33881c89f97215c7e55181877e0e848c0545b8ce2516aaa8c7672aa1399665087e7194535e61b190fea907520c44590b511194b5e96b888ca67f2254384933ea0535cbcaa4571f820a5c7c443533b81224d82a97d0c72c3656a2a72c19f29c939266108c0b1acb5534b97cbad176937ee85190fea267109c7c9567586d25a7aac3d35d2b115a3e44386730ad655d2891cea70ce60722a6bc10d1aad5c4618283632e21552e3f99760a6cb4d94adb954b28ea4f3288fc069223d3ea63869408ab0b1a8472d56adabaa5344acb8d9d9c0635528fec2df23f944ae895914b1b39381e53d8efea91329ec78a502fa2ea3822b02c4772c094a5e3f99296a27b44f44484ffb910e15dc7fd513d912644f43dc878524c640bc444847f243222341b1975529122212817c8930efe22543c283c90296457c14c829b1c020d8c446513d91261dfc44a8785111a2244baf913d11125144085814b2c2544f63c2913d205e221289ec88d0efe22544488893227a1e14baa975f0f821f0c3de87b928a2498c08588871f2e4da4442948924325d1c73f96131c02429cb5a8e072d5940be33c9263110d39467288287205d3776add955c9ca339446ee4f579b964d3a7adc3c902723d6a95dc6632e9939169e695a8a27b224c1b1888ca55f4c648924d5595be56a2a3fc53328fd4676b6283332a01533e3ef85cb299d3e9644f94851f49420e4448ae11c06379e57496609dff3bfcadb954b28ea586a8dcd0271d9953bea77888eac0729ec8639602a4a729ec8ca54ef8d4a2124a779252a4633c049184ec9a322372c8d9934f1d91443e3c1910ea56716a49594f0ba04e3c2aaa6cbd12a9957fe5e895feaa932f44aa4541ba83646e2ad8d41b17754d6e9ad91b8ac73) (q (ReplayFast.packedGroup 6 0x3f1c77391e723c2544cb63559d959656cc9d894f3258e5712ac3cb9711162eb44468c13182a4eec15e875b2b0d512ead993b129e64acc7a09606ab9b2e5c4458bad111a2b2c8f38c13182a4eec15e875b258e5734a259192acaf2e5c4458bad111a595cb8e971b1aa652bcace964f2a29595e5048bad111a595cbb255a785ba5302b74cd431a8234ec1dd96e91ac614e49d94f0797823c1ca4195a70dee425c4198e32a563546c65596af256158a65d69597258258a2bc7c89306d204146ff56f7a352527cb7b56c7ab125b1cb17578b95965e2abc6cacb1dfe2b4c78193252d5a53449e39538af1757546ce578991260da41869248af0f581cac44e61861a3982a04c70128115e164448ae11c063914af551bb89f216f48dd5783a39e46ca7e9cdc90bd23f4abc0c13f2c3d352616d8d48aeff4d4c6ff512da47a3a7c38f912caedf5dbc73b4e139106413473d8e13208d5df644488850cf23f4442b901122ea4b8cb6e8481086e512473b55c1974656c481492a12b82583abbdc26728615de6a428e92aeeb04cc1dd9774aeef11dc7f957759eaa5c049a98063217605dc74952a1ae5e594e8e396531d1e4a84945577389d23d4c8335491910e153433c8f97086a5ca49d19575292213a4a3b577185ea3e32ae4c29b05323802babd75728a250e2b90d72116153b1e33f8ec6ae43220c216830d110e15ac32c86732e424b44aba8f0f0b054806ba592012ad15d9656589f311065624bb292b31d125094ae4576f8d623f2abb6ce4d21f93a4e0b690b9282a4192b6ec5e92db95d96565958929e6449c96b95272ec938ce7198e92aed7585caa694f3224e549ca685769a6ba570a722ca8d1c8a221ab17c9f311062214504962eaecf29ec9e65765a51e463aac3d2c72b9a561aab2d5651cf55d8e14c9352ada73244b694d9dacc236748554e4594f6431c72251d78ece564ca69514fa29e39daad0c10b2e4956ae086809d1ff15d5e0859756ac933cd4b2456e983425ba2af1c77f2bc54d5e2928e76a4033a9cb8050178a56552ab17d337231d37d663f96529fab321c7ea8e99283a37d2a5cd3cf2b8e3a64a385023990e3f528e9cc851faa52748e996fd9d3232aaa4ece9927295b6627b952c9c5f50547c24d49911e0a446a4505da38e2fac747965317e64a2cad991272e11512e92c944a9d1f2ffc8e38c072d86594aa47d1ab1d9952ee44a885929753cee83c934eadef4234a9dd1a71d5d5b26a4195b2a7832fcc9f58c0723613df6b0b8f7cab7f223c827d04f1121430654f8aa1278e4b1c095902aa29b0e8c8a6549b91260d3ca4d51a3aa3632ac8d191c5279e4f44642941d192a4302768ced11cf5352e53d9364ae075c0c98988909b7736eca2cc2f528b15b1eb8d92d6adff4bf4940857ea667304c9998c14ada7546c74c96d2ad3f0d84b4f56a59b864f3cb5255079ca23aba815c2b70576227ab69d1d12da55a96ae396a4a62f301c6a395a2aa1729ec77f57539aca2e848e38bb527a247446e18eaf1ca2468c655951b27d64a2c8d88c15180e1d6cba95277a3864a2c9e89276ada7370cb52ccab2d4a3aba927d24f1ced51c68ea8df4a3a747648e956a5a3463942a3ed1a71d5d3d766428f5c9efb470c9459653a7a24fac8e8951b1beb476465591d39d5e468c8d35525a32e307ca924efd983a3bf28f4d1e919515076a0e91d29fab507464d5395a72a474a7aed39519355b0e6068c22a38f302c8e351b19816308a8c8d19123613c0678091b0a36746448d9530ba61646ca90ecf012365476666f91d8a353337c8d451a799be469a6e1cce123b151ce67091a89ca333848d350df9d3e437a9d5cd3d27554cee69a933a9f533ea444a546b86a651aa913ceff244d421e843888eaaa3554444754eda9da39426bccd7911254c2618293089b9b3734a39517fa32a45fa902c28d2415533e29994cea6474c8c4495711ae22224a992d19526495d5e1859756a46f3aac91b52bfa57e22328cad365232956dea4a96b0abb304fcaec5703ae06224a785cf0b2b6d54d680691c4aa53132486a4def9a8e56cab81d7031ee62232b81c88f2e0622444478def063a0c7ca945703912a53a438693069bdf37bc7b9888c9bdf37bc448888f05be5c0c73380692a6a223c4488def2e06399c034877f10760b7c29b828f0752454c9198331240a54a2a9ad4e90e1a54d490757039122223c16f97030caa14dc6e187f3110a4874448888f05be5c0c29b87f31bde5b0c147946d247a421a90ec895243a53a441d877f233215c47ae870d1faa51546fa8efb0f5e3fa423b96531ef95c0eb818f7311195c0e447889111165c0c44a94e90e1a025c79057039122222c29b8def111e5b0cb81828f28fa0b8ca36923d210d5c0e447828f05c601a4b81547da94a483a6f7cdef11122214338885d11220b7c446947d2d4a51c444a94e92da61c3475a91489bdf223c7b9888ca8e30b7c14794712292504c75a547d91220d942ea947d06260414baf547d912a216441d8105204a51f43c2937121e15b4e44a9413094e12a49b891f32da548ee3c29024a86f351cb844de791122b7c8598de69ccf22541478e66a77b4ef47b84efb9bea4e7ab52d6a51df549a693494369ccb4f2c7328ed12475456e8ad879a9a9b357c6a653038fe615c42b99302a96f1b7497c54cf8a8a533aa4acd53295e) (ReplayFast.packedGroup 6 0x58d424e906729ba5792b1ac883111610b43f98889285a2a3c74c8c9117fe2b2c99b8a7b141227cc56f8f15172e46acbc191cf26ca4ab48db8b0b2b764d6cace8ba12b6240a49928c7f2cba4dec9958beb2c52595c6b28bf323c2471c65993d123a258d2b87c891185228241478883110a4cdc58595a711161fcc2168a7b172e2b2c4f98887151a431cb878e032df64ac444896fb19223a64ad38c7f18522e5c4f991ab15965e0c8e78a7b26ca4ab48db8b0b2b764d6c4418885266e2824ace8ba12b6240a4863935d21122ffc8e393d123a21dfc701960f051e0eb444587f3085a505c04d809d207a59046a3876729f22fac8ba8bf3180e5b0c9f5951b2dfa463c33c84812bc24b8c7e48ff0a31f2b848c791e12aad351e445877f10aa541470190c711064cdc58587f3085a29ec5cb8acb13e6351c441817f031a52347178e9f267e411c75595912099351e570918f1a8d4ac6b15901122ea50b4570918f25623ee442a8ea709ce5c04a24957f1f093ee6442888309362e5c4f98b0b266e2824ace8ba114f62a345658887218e4d74b078e03111610b43f988912df650b4570918f17ea324474c95a718fe30a48d59783239e4d9495691b72b764d6cad8902921122ffc8e393d123a21dfc42a9505175a3ee423b84e525a23cbc9328cb30d3658d477194832a853ee6441849b10aa2ffc74c8e03266e29ec4f98acb1412431c8c183ad2b4e31fc44587f3085a2e5c7dc9449086a419c932852b1ef23e247a693b317d6434440e8e0b21055c3e4f98883266e2824ace91ab1596473c53d9365255a56ec5cb8ba12b622a3444390c726ba4224b07918318525e0c8db935b20520a3c63f888b11122b7c33c948717fe1204b2b8bf52e1e3e74b1594f9282e45d475f8eb5086e3e849d0570f980e5b0c9f591c727a2324474c92431966474440e96352e1e468a958cbff218e351aa16c8550efe19e4a43848125c6512421b843520ce3e847c395e10b3e56426a3cb9713e6220c99b959d174229ec565935d2c1e2fd46038c7f192246ac8e79365255a56ecad890892d864faca8d96fd15c23a64bc191b726b640a48e393d123a2222c3f9842d175a351caabd5cd2d5e555a6a3c883266e27cc8f0954317d6351ca16932a9f3b0d8c189888b1112120433c87f3110610b43bf977d0a9a490ca0b8f9d102a3afcac297552b22384a9d0c88910b21fcc9d08f8725ea205434d940a9c5f52340b785391c5d58d660396c32c6a4ac2ad3c88d2ea2224c443888b0fe6220c21695a71d5656444488b9713e646ac5659783239e29ec9b292ad236e2b4c8638a8d279a5e2c9ad95d52af222247018ae11c8a57ac5d095b120520eac1868bff110a4cdc086810b28723cdc84f885f0efe541450491872c1e42248e38ec7141230a4445877f2a0a32444418bff0fe610b4ac88e03218e3a6453d8b9715965ba485688830d664b5c90196ed0a565dd47c252d791061acc35892032dda419cb1597751f3d42b69c287971f0a4ecc32c90ad16165d04b17928b17ea4fac6038ea323a2222c3bf8c9111064cdc5ff87f3085a564470190c71d324e143cb93b3215a4b5cba093cf2b8e32ac8c98c87293e32cc8694ec7911e1c0435287671072475c937908121fa199433087471d8e5d2a8c9ca7b172e2b2c4f98bad2325569e4498c2911222e5c4f991ab15965e0c8e78a7b26ca4ab48db8ad3110e431c54693cd2f164d6caea95791112380c5708e452bd62e84ad89029111a0eac74c888b0fe6220c2168bff110a4cdc50491872c1e42248e395a7111e2fa438088392eae42c45f99551175a50f4648928b180e3a7c9f593cf1d265394b908ea32b8e50740d092d7195655f4643949f211a45dcb7555a7a1860c3492683ab051e424c96f93e52b4e52b4b6d81d10cb24192ad3c3512b4d4e3ea828f9eaaf3224c44695791106221c44288910cf2222c3f9842d1d5656449c7830d0756221c086810b213e217c79b86791d56521c3f9842d212647ec3bf974b2a0a39ec99e817f03223a4c85d8e9f26a645bc74190671cee402c6f1906aa67b153418686792efa3aec70d93e110424cf410c9282a71f223c380876710725544a1e938f23ae12c475f51fb91260c348fd83ab25d64a141df83c526a60cbc70b80631b1d55e6446888b0fe6220c2168885110e19e41d58893061a3e3ca0c877f0a9a0cbc7cb9579086a1e5c90a8f8508ea505432c817103a218740bc8f9caecb59244475579912637fc42b9578aa2b27cc5049488a6ab4f849aa56c79106127c32c957aaca70c3c9f74ee7959656cc9d894f325663b9a83bc1ed2b554cfe0b0815903a13526447821f1a914a3e4f9928eacb7596c4444e439c864cfa947d59d251e2b2c53d936515a65ab483b8dd729294e9ea4293a727c941de56589f314f64d9456988832b3a41dcb565609ac12594a8aec30d22b95766aec8894a2cb019c0d782bf22c95b76b6e88889dcf3d04ae2559d959629ec9b28ad3264a3c0cace4fc7911a0da48039743acfe5d0a75bc1dd1d6d45be385916eab3b53447658acb2d5a534482ed2a9292950de89394369f5b3eb44414defa54237bc82e5083a3562b2cbc191cf296246dc9b28ad3210655748068bad29e22b8457493cd111a5344bb58ba1238e2ed49e891d125164faca8d8cab2b3a2fcc60393cf190a3254653908d203e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c72c888b11064aa472081052f12491ca808785063a58ec9f091c922f258ac97c9712ab3f0e7cacf4edf910a224c4478edf2e9a0a3c44383691cb2222c44192a91c82041492395010f0a0c74b1d93e122f258ac97c9215297e1a6c44193f708c63eb2954d417093e4a1aba6c893111e39644458883264e198c29b87f31d565d3444383691c825d546f588851112217418e8883085a198c24093e129323f6498a84690a8a39ec95491752dfd58568f19614abd357a4b61576197fe471a914c6b122114ad635894a2a6334c6495a50ed90d243b2aecc8890bce490a881c5b90a6615ac88150458b7241126f8cdd31be2402a879d0a306d243ca954c31d063e4f848084e599cb2222c3f98883085a4aa432c88912bb2587c44792510d4a1d9c91497610a5637f47088e052bad37f672c88932bb20c4c448961f111e220c954888d11161d9c3f9842d0d4a43f432c9229268637f47e292851c6e221489e8d5922c2590c42f90bcabb3220c954952b172e220caec8bad159629ec9b28ad32356473c9568893255222347b98a8d279a221c863978b29e25e0c8db92b311161fccb8696d7203a19642168f850ad630a43b38e99192222446598e59297a4deca41965924ee1c8476f905d24a949de5f4961717fe49dc63f87911eee3e7a82ec7851fc55766aec888c9d973b2c82e55d997d62e5c4f991ab15965e0c8e78a7b26ca4ab48db888311263964448888f110a4cdc50493252bb2380cb30935b201a2ffc61492a92a560a3cbb68a8f1dbe31fc74c8c910cb232cc445842d175a53c49d88dd51b9e3844868962b24ee4264bb553b1972e2eb4a788c2917d63a646488cb315964ec4a4a91832ea6585aaecc88311263964448888f110a4cdc50492a92a5629ec4f9828f2eda2a3c76f8c7f1596222456f867129125764a7c94e32761576644188931cb222444478885266e4aa4147976d141227cc53d8a8f15962b7ca44952b1dbe31fc32c888b26f64ec65f58b9723562b2c8e79365255a4c948558c291d3232446598bad29e22ffca4a8d652c2e4614ba9cd5329054c0644586a1260243f2bb6cdc110be49543c2856b11061964445952b1f3e53e444295050ce6538ca694f9f91161fcc441842d1f3e1a84bb652b3975a46f4aae94f325663d04bc55495972e46ac5659783239e4d9495691b726b64034445927718264eeca4a91852ea54aa64498e5911161fcc441842d2552223c3528767111a22449d8831306c6498cad094512b925d5444396132bb23c24ac88889110a19e489e974b1fc63cd4235905ea76322445cb89f323562b2c8e78a7b26ca4ab458595bb11064aa44478bad29e22234bc191b726b62fa480688931cb242c49d8888514124cdc992959d2ed62e845da8c292d4a2fcca258a8d1c820414923831d2c754ec6954888f21622e5c4f991ab1596473c53d9365255a2c2cadd8883175a53c44469783236e4d6c5f4900d1cb22b4c56f8ae92ed6221450493371e2a58a45f98c292d49492e42f924aad4b582cb528bff180d5a966598c911d3242c49f591c51d464744b5252a9972e27cc8d58acb2f06473c53d9365255a46dc58595bb26b632cc4498e591106224476f961f24aa31fc18e831f27c2221499b92a92bca4a1c5048bff251e221c5468ba1218e581cad8902918524ec2954c883110a4cdc44888931cb2495418f831d27c2370442f87851dbe31fcb0f828f172e27cc8d58acb2f06473c53d9365255a46dc58595bb26b632cc569888b11122b7c57494dd2b2e2e84ad8902918523e545048bff22ea4ec4a8b9513151e496495486792a0a593473d53b19d3232449d89089238e49dc9e890b12da62fac9e04e5991161fcc441842d1cb219647eb888f0e021a943b388392b26223487e8e5311263dcc443856b29a53f5e446889311223f5cb7d8855110a3964880877f051e0eb444186592b4e222c3f9842d247258ac7c9937b228659749c79215110e07b492383871efe221c91c88550efe196444587f3085a179c338848120223ad4aee93d71c2618327bfd01122ea3dfc77185331d423f34892869b22593dfe42a888b085a41347bf88132b0944b6896972b0b9a45647c18ef72dbd3dfe8268f7f2ae5384e7e6904ca71f220c32c87f3085a15ac9c74fd79cb222144498891051e569c44486711106127c2f3865911161fcc216877f10ae3f5c921965b110e041491c888b110610b4b158fd92cba384c7bf95851fea204c7de4e59ab4e2e5c8d58acb2f06473c53d9365255a46dc569888b0fe6220c2168b0b2b764d6c4428e592e1e224a72cc88f17d21c04352876710724034aa8926f2b2622345d690fd1cb253c4449968b2bca5754b56976b17422ed4964831306c6498cbaa888723ae56443328661096212fc7bf8df10df2425c33f925ea59332cc6148c7f0fe6324474c877f1b62520c5ff95b32162471c5f9928b27a2301c9f591d1279e546c6428cab2592434aaf2c9f329ee220a964cc911d324b22a6eca7b1596282478a563594f62e5c4458e9d2b125c6c6a9964ead0f3ed47d09686acaf282453d8acb13e63c54b2b570fae1e2232a8bcacb14f62b7c78a88892a2e581ab87c8912e1e58d494390770136416ab1ad70f020a22441478c29110a569c44496352e1e224404d809d20b558d6b159011293245d47ef88831f36222424088592892) (ReplayFast.packedGroup 6 0x4149478edf112a222c441836926fe20ec29b8fe71bfe4c0c993537f910e220c76f8895251e224491c8f73111e40449bf82f505ee45d45ff8beb06d22e5c4f991ab151e352c6e591b31412221499b9253215246dc24f81050cb2222c2168c291596380c6f78887020a07b4a3c931f01da537c9b49677274e36a40988ddb268537be53d8c91264a3a64b30935b201a2eb46f794f1230a32cc6ff971d2e36354ca578c7f2e12593c7be4def9dbe4a3c4438f73175a3a645ff8beb06d204146148b9717423594ad88bb5196637fc63f8deea6ff45d4442849f11161fcc21688890bce19c442c84812eb2516c9bf8f87209a1c34b159300a74f07749d350e79256439a9f6c28d27d94a3e53d928f111242ccaf28e0316162b2c4f9936515a62b8457494d12356473c95695bb172e2e84ad897831e224d6c8148c291dbe220c5d68bb51dce5cbcae08887151a431c7ea9761110a2824b17933717ea57a49f58ea317fe301cb1a8bff172e42cc94788891c062c2c5658a7b26ca2b4c5708ae929a22e848d591cf255a56ecad88891112657945d68bb51dce5cbc7ea95c1110e431c546888d2c5e2fd4af497831e224d6c814976118524fac7518e452a26222c3f98883085a3b7c1b18cb32b4249041dd830525d643fc9f0977f06a20d34808806305ee0bd4bbc563599223a648e8963517d642c465994b89fab42cc94788891c062c2c5658ae12b82221c8638a8d172e29ec9b28ad315d253445d091ab239e4ab4add95b12bca2eb45da8ee72e5e5e0c788935b205230a476f888f17d242c45f98cb3238a582c9f58ea317fe301c9e78fd523ce58bc8f055c1a1664a3c5858b971112380c56589f314f64d945698ae115d253444488893111a30a48d597831e22473c95695bb26b63b7c4418105250e221450493371e2a544c5ff8e9919665d449b78c7f19225702b1acc91159629ec78a9513175a2234b1a961523c2571cae696f6a483301c63f924125f25624a1b93cea51f224444990b31616220c53d89f329ee282494791ab1596473c9b292ad2b762e5c5d095b12f063c449ad9029110a4cdc76f889510b230a444587f3085a22345d68bb51d321dfc6598df1218e19e42a68bff28962ffc65988950efe3a645cb8ba1175a2ed444695b11852222cba88c7f21fa58ec4489247020a4dbc6a8977cac773244b1d92a10e0220e4352962d2ac65b2287ec105110a19e43bf888b0fe610b44478fed0ece1c0441c86a52c5a558ca0b90fd20723fe40898fc6a8972a34a2596072e5e471c9288e8f285a0eec44883632b424bacbbf93e120ea018cbbe817d1d2550b66489505285a4ed48ba8beb20221c0441c86a52c5a505c04e809b1d7e43149ce8e7b1b265642928cbff0cf22254a438cb31d32120442c8c2911161fcc2168b97111e2fa43b390b10e0220e4352962d24a2554cb948bf3251643f49688c0727d637a49e78ea31cee51c48e98fd51ea6324463f91e70eea0d8c18291e12eaa4214ac486610cca3c1a747c8950efe2eb45cb888b13e6220c63f93d12b0e49045f9958917d62f045e1870110721a94b169563207137c66598b9721662c2c4418a7b13e653dc504928f17422eb45da888d1122224c8d58acb239e4d9495695bb2b625e0c788935b2052221499b8c291dbe221c5479751248e512c63f972f1be232446a88adf17fe595c8e393d1248137c663f8e991be231fc44a877f1d322e5c44589f311062fac747870110721a94b1696792ac62fd4a41968b2f0d37c65f98e8eab0f301c63f924125f2561c9e753b597e657a460393eb1d4651c4a5c95872c295a1eb438e76adef32ac64396f6a3db13e48f693b49fdb222c44787670e0220e43528fed24c237c479a52f9abd24be2a38d5c728e15dbe7a3976ea16742cc44192bb11154216449975f06c63aac84250b3911a221cba890b29bd74654574563ba9e22fac5d08d652c754be69f591d2a16742cc44192bb111542ce44688872166491a800c107264d3546a159286ad632c2c53d96b0a16742cc4458edf1aa22252859c88d1106222c44890b311261e1480094172856324495d8e991116220c4498885266e28246598c291dbe225441d8c7f16162e5c4f991ab110e2a3c996810506d2542c97c94151bd6372c3b392e50ede1d8c92996d9209a46cc5f58bff215239ec78895bb26b64034b138ae115d229ec6b5968b23122e846b29608a003222c441889321664a1c95d8886ac4f225442a88851076175c24090f10e1a45248ba90e126da19ec33584331f16589c7d0524198fe2fd4af48c0727d6474cb59d3cf2d665852934cdd724d14be697c8893265a04141b49415248142ce76f88951112175c3c2883b10b243c4a5d8beb1116220c5858b9715be27cc8d590b323223c4465988931852224463f8bff110a282499b90012856324474c950b1b96494ca848de7275e4d6c5d08d65175a4034ad8963aa0031c2c384900122ea472444288890bae224c08294991d764b8c7119326a3934aec44356d9adb2220ab1dcbb51bdd49a62eb92689fcb51543f98fe49c9739547258fbcadb311a4b6c4e59813a026c82d4edf9dbe2232b10c85d0a9a19bcb104edf9dbe3964445914511093b7e76f8890a4d3153433c9268af1357a49f5574d86be0d3487f4edf9dbe220c44592bb1cb13b7e4428edf1126221c1b4974d111e)) (q (ReplayFast.packedGroup 6 0x4c0eae391d523b23abc8d395df9d323f92a3ed1d91fca51f2bbfce99194d3fae95f96172b2e53c4565946f1731495e3c2877f24ad4baea0c96c51ff648647f15581ab023cba82ec893020a446c82e9246a8e34a2c7e952f991065b049a05589a7d656b6a8d8fe4a5db220c21392eca6173c2c9854f57a21a4c2a83cd07926153c2e6a59078abab381c83c522798fe3f4ab4fd19111260d3cb4f52ed89f23ccaacbd10f1aab35ac6aa9596a64f3c4473b5527ac0e5692a79d4f3224e549ab89cbff2e253fb694595e921623fb2b89d5b32bd2301c77454b7884e46ea9e1c88308ca126c9e156f39b9e5bca97fd29925fd566e4f98d4b11064c94acd910e9e233c444425421a3225084a5b9712a7bf464444182db27bd440e42a888323fe42f427b888308de47fc79a8f81284d439642a870123fe4af2a13c8830cc63f9c83394271ced38867108886a7774034b4a8d65182630549dd90e51c51561e44284f72eed4ff69fe8890aa473d2ca915657975a5692854d0b12151437627c90dcae5f13a4b97506fa0de23ec76a572f89ca3d42b14c7b11f794ef687f97552ce64ef2814cf0f2e0d5c067539700a3ff220c331957aac830f24b208f172a8247fa7f6cbeb2b455c1e96897071cf5432e7a090cb04ea3ae27e9d3eb1d4647446e18fd31d5d541e7f294732a0d57768c695a2a11b329c846554997fe5522bc7d10f1b393d9e9df8f669a7f220ca3b94e31a7d55866ea8dd729c65584ab25783911e37546eb94e32aca34fe76d9148ab6f46aca858dcb236646548db95bb26b65a548068c13182a4eec6b2875b2b6d3f4ea8d8fe51ca14f263a693c8a31b572c9ae8ba3231949a66e79268a3db109c8f64dc5912a37147e9533b912234bc99d535fa35a321c9af501f995a407a6c8ccad1b214236656908ca35332ac8d45473995651ca7f2ccab1b21471e6438c94a3d732148f555b1974656c26e1ccb31b85476665991d8a34b32cc8d25659acb2471aaa4d549238d403680691c6a38759648e155ffaa92470a8e2d659238942a6aa491c4a32b4654854554faa9e57fa6e6d54f17e956cead98bf4a2271e14889506da0da221a74ece9d11195aa6b549190ac431754b10577389ca5dca9d5cd4527554dbe9b78892a2bb457444a50f386c643caa04d40911293dde42a8f76ab4356844494fa9851e3ea26e4cdc91b994c9653d9324ac9304144494ef1911e21247785565aaca223a7b3cf671ced411644796d70cb215ac8229648aa4b2ffca92506d911204cc0f680ed1d1653d442a900f1ec154aea958882a2f7520cb0b5241912a1c243c39012aee3224416b9770aa3f4d4c98455419122026c76c5701ae024d026fcd7011bf15d864f98a092b394ebe44a85d72da14e1e33c870d1f42452421b8eb4a0034f243a7968a9e2310dc75951a182be05748a951ed886a47b29f6c21527d94dfe0228fe09beb1c3479056b1951e5ac28c8c88d111646446fa9145110946464499191027e4dfa8c8d1911121395e72b8e7aa3234644443888311164aec6fa51919bea222c4419191234222128c8cbeb16162e5c9bf8df502a62bd44f991ab02662b7c8c88f111412220c44293372a16372c7ed95bb26b640341b4888b200254049c388951076050453d92bb085a14dc3319195151e4ebc5d08d652ec25d449238785243655046fa83691106222c8009501112a2214ba892470f0a486c6598beb16162e5c9bf815315ea27cc8d5813315be46447888a09266e542c6e58fdb2b764d6c8068a7b232a4ebc6b2976117422ba495d8a8f0cc614dc9c38157185220ec0a08bad176a547c5f995e927d63a8c9b79241240e45ec94894af20d95506aa08fe52bd241b45f994af1a7d4e1e9bf813311113c564f98883110a282499b8f14aa2b220c44293372a293d9e2a38f669beb37d49bf8883111a04cc0de81c3038a04fc0a0889511122164442849f0ce24e1cbc1889311225e3c92395dd06d21e1475a950120223fb2bc1d5d9110d439e44a90e721d537d66fa937f0266050492188849beb2234443937f027e2254099888910b2050492387851bea30a49bf813f110e5e3c63f89f323562b2cbc18b9716163c448e78a8f1a964ab4add935b02662b7c5698ae91106221499b8a092912565c5d095b1205258a4b97976127a232cc4448a7b2cae2ffc5fa95869beb223c380883921e155066488e992a814dfe9bf8892aa8332cc61495411be949065d68bff2a2658a45f99240a7b3225441c93d8a51f225442a877f10721c048094edfa802498a9bfd37f11063b7c44a8885251e19cc24f888b0cb2440c44892391d7e4c9c446901125da45d475a948710b210dc7d08f86a5db220c4458edf112a4a3c32c937f2206221424f86731d7e4c9c5cb888b110610b4947937f25da2b2c50489f314f653dc91390c72baa22247018ae12b5257ac5d08edf0fe619647c28bad176a2ffc8818885093e19cc75f90d1266e3c2c8d58f572b5a56c46e591b3236e4d6c81491c30a72224491c8c292022538ca4193052b665cbc94593eb1d46562444286592206127c3398ebf21a22ffc6148f7317d62fcc60393cf19665d4463f92f8ab132a347b1958917ea301c9e78cb328e2490464892eb07760d8c7f5977f036e577a993c88f0e0220e4b2451a18cb2225441d853723424c9c7f3954126054dfe4468885110e) (ReplayFast.packedGroup 6 0x4004442914d0e023d1a8a6c891012e5384447937129d13d1e44a883f110e15ac339974b0bba503442a96891e8e10dc79785b91e6a4af485e917508da560aa70c8891122224c04b94e1112a453480d81df02962234861924517fe36244478f3b28de37fc186953306be535444f4f3b96162224448889314f63c348008a8d110e431c7898ec91e7656eca708895229a2824aca941b1b122fa444790b12d2a052c446946b1922222c5cc90b51bb6359463f928b1d3247348e88dc31d5e39447f2951b2c7a301cad18bad25813626448809729c257d444a514d91222224a708893012e22540a59245111a04340858f3722ba45346c494e1112a224404b95f4a2bb225444990c30296025c8ae830d25be0e8cba69459113d5d36ba68892a29b2ffca7088951122224c80088871112052c446946b19222c2c5468a7b1e1a431c7898f3b2b763b244458b99216a45349ad8a0918fe565474c96391c7622244488893012e2234a708895021a042c79b888b02960b8c16982f5218649147a494c1207a54c444a8dc103123d6271dc88f17d242c4b0b900d251647348e88dc31d5e39447f2951b2c7a301cad18bad25814a4e74c95069bb7376c44954e19122025c44494e103b6406aa70d001110e224444980971d56042c086904f111e538441f9749268e1dfc3f99292a9c32244449809702160434446904f111e42c45f48bff18522c2c8008a8d14f63c3444390c71e263cecadd8ec911162e6485a8f3926b62824b4a95951aca4a2c9f58ea3175a4b04ad18c07279e4e9ea3e93a726054a4e93d9292a29b224c085810d05c6025c0a5830d21864534a708f37248a0d7c16992df1c75530644990ff2b3e0d7c94a94c1113d3d2619f959f20913b46448809703b6406a96ed2dd1da15196a328f48aeef53c49609702a4db109c9364e65910a3994bbb9304ae072ffc84d8fed2a925c0abb3c8870cf25204bb356c397d2223c8f196c327d6472ca239302aeff3aac71054bba60a52ea8f9c78723e5471e81191c723aa36448d28eaf2efe477aa97ca7b2a5d3ece443856b0ce65d2c7d9921525a2433c8ee8f2eac6758ccb295647a516594a8a6c2f306b24532acacae1111256546b554219d323f9280ecc7f2ca54c5e5f48d65258246c65f4888f251646c498b901ca4f710ac2de927b21f545feb0d9596a1c714e47c254dfa9be224ab29cc911d323f4a944cb0b251147ce3f991f324ca1094ac854df86c640928c4d1891e9543ee21590faa5135654a684e499c9254eabb3d74b1cf551c69ad94709e17368c90b94acab2b46e4546888714f6431cb0d9594a003224c4489001281e2222a5dd28b2e074faca9dd3d12a754006800888f2e0622542eb94bb0f0a491c446560ba162582a800c89311224004a078888a003400444656d19126041444a836924765b42b22cfe92c89400644880972e064dc4923878520954f269e49000a097225442c93aea9df220ca778b9913e6523c9858895111e4fcc2eb91ab0e02215482594eb1d922a3478594b12b764d6c444976715c217cc57b883f287a464461490b117d2221c4428a09266e59ec9448e291aca54d444690b514f64624a6f960b27d63a8cb298c9126064f3c5ff8c06a383150c3ef85b923814c2e448888f21622fa44f98a8d26163c2c44391911106221450493371dde380c87194ef173222345d690b514f6431c8ca917f236e59848de94f12c2e54d4a108bff2515438e4438eef027e224c8c88883111e11bc1d58353061a4fbcbad96b72d820434085906f1e6e198c87196471fde440c89994172acd5086447942119223a646148c7f1fa6223ca1088830cc6224c3bf8fe71fde3bc46d895470fbe16e4a529237219e453aa10c8830cc62124777813f112622448c8831306c64a14a35913d1e324254a1097551ee221547698f352c515dee8338ebea7bf3fbc9ef810d02164d4c8628f23240a5dec87f53dfa322087c448889306a64f7cba888872a3e221416d954110aa220c9f78dff22264fc47ba8311218a4f8473e90111bea39dc8ba82650d6254449c287cb1c5a3dec8dd86cd0dae371aa8fd1911126550444893ed2a3d395e7538ebeaf135524bc44d4d9112224c07683371a995e269e895a32f1254ea882c8950bc21c2c87856a9a322224c186821f07520d4c44188911e2e0b6c14793df282e3e14b54910521fd51c6b4a8d6528e152063ef9480a77b485444186632322224c41d877f277a4e048798e56a843220c331889325f3109c97c85bd24d95b663bf88830cc65b64a104d539d3254ea6edc30d27dd3c9e72c9727203144ce44191331e4d36a64418885266e27cc50495cb2b462eb496056539852223c74c919121625c4463f939523b23abc8d38fe51eba4f3c5ff8c06aa0f5074a83546b86263cfc1b195c89de3220c44788490e0250f444888930a6e198c8c8846f209a440ca1394171f023bc434e8f35261e51ac97092f8a9fb224ca7e81052ca5451644390c7151a220c99b8bad13e6570c74e9145159554eea8d93952a754e9e648971118fd59de53d9182a9bf29ec54688871106221499b8a0913e6548cad18b99231a4aec565531fab4653cea799512aca741dc9db88932ca646426f7d00d180e4a2c9e893cf2c7a51f67ae947caa773f948d4953aa8fb3a64a3e5253a4ce07229f8c89327e24642a3ed41d28f9))) (q (q (ReplayFast.packedGroup 6 0x16e473096b72efd5b3eb67930aad53220c33196491e3604fc4499191111e0eb429b88911e2e574caa096a9051e58c404e888522ea4ffc81e8eef2b0e5bec97c93bcac93221cb6791911e36221c44788911cb23c5a7fec883110a127c7fe56cf9122220c3318f1b2322224cb6783692e4e5924888950122da14dc8478e591e4e22143c2813f03922224a598ea710ba4ddc2409215262a109c8ff8fa320cd453e4419717270a16e4358914e9e373c6c58589f323562254a77877f2da25cc45048883110a4cdca858dcb10aa41cc9a795bb1d92464441d9409111e2244aa090ef0be62bdc57085f70bea17e42ef8c290e123a6463f90b514f6509c6f584f7221653443fb87f328364c8c5cc8c91175a5ddab68c8931e36464444888852da23a5416d8883266e2824614889529de20ec74c877f18fe2c2c5ff89f3235629ec29b93651b964654add935111063c6c442933714f627cc8d593651b9628248ca91b3161656ec8da94f729de14dc8c888932da255046148891112a21543bf883b220a3a6463f90b51dde431c7f792bb17324d6c8388eab0ada24449328fa10d624ebc8788ae11c5217cc8e09189294a49b47bd917520222eb49b79366a31327cc8d593651b964654add9639236646d49ad9191112642d4991911119220da4b818a8d231141c644a8fef29de14dc4418663110a5b4442a877f10764414449919120e252947b8919924363bec7609329209a11a423b85bb1f4239dca248e5f22ea39cc7c58e6b202141c629b88830cc641c444a8fef23222214b68954111221dfc42a93232d12505c8338df520221ac48ba938525321f7c99756899e36224444296d1232255049918c9129de220c585933714f627cc8d593651b9628248ca95bb236646d495d8b9926b6431ca7b8c29112a3a6463f90b52d12175c7148bad2eed5a26a7785371106198c8388f1b1616221499b8a7b13e646ac9b28dcb14124654add91b3236a4aec5cc935b112a3fbc86394f711224644b6882db185220ec3bf8c7f17fe2154449968921e22fac6ad8df5270e3e849dd94311c5210dc21091751aca5bccab89215297643649c58c91285643fa9a8c887151e04141b4949b223644448cc879d243648f482693510e02356c6fa8beb298e4684b7c942326de5b64ab79333205632445cc8f412b6e5ac472453519106198c8c882db112a20ec3bf885511264ebc87888890282177c2fc93512552509c0b2816725da440c7c08fe9225d4d9e64897769cd739ac9b35323a322224c9f69353264553be8c8889306a6225444188912ea2221ca779541110a3f9c9ef4f1ba3223c6ca7488911ab60b6c91c8fdcade7220c6ea96f29e374a3c44756d19106223c23788950e02215444994ef020a0da4b68889510aa1dfc78d56d1911204ccba896d1255254042fa85f30bee4bb4b3d939ea99b3f9460394cd23493686ad28da0aa9f2eb495f4dc3a39a370a6d0d09b1b42553a98dd1c3263657faa97ca8d2a5e221aa39d473256e42347284d91ac7a2ffc6034dc3a3a258f4a8d8dc31b2146968d291dea03f3f9480f8ca723bf477c7574d919fca39467288eaeaa4b2ffc63f8beb2a4a4adc6c8901f1d5e477c65391e927965af48cd5523ab4a548c6d095a29b3f367cade8fe8abdb45d444284812bd94bfe9a994c89ef73dec97f87a6aabf0764aaf4f3d82963cf2800d001110e412ca409594a09722448258895111a224c8008887110a3bbc8619747012e4534186974d2a66535494a8e671f1e07540f38e16a29b224c8258891110a22548a6946f1122025c82595f5112951be447946f11163ecc7824e67a00256544438eef1122224c8258895061a399c44797470cf2223404b8eab021a042cba58f3722ba3e5492291752c421ab48df514da09622544488893012e043408595f5111e51bc8a6504b910a412caca9001110e49a444880972e9221743bf95031cf6400444395951dde19e4ba5856b1d563b42825d001110e565433c88911126025c446974906c6568482591f11bfe222c755810d2e964334adf504b910e49a4449913d20964a147b294a51d56486cbb350cdab2a120444880971e6a4f8c8279175219a4052b09c8950296584a8a6cf39111552ee86894baa527571c9494f47912a43c493ec70d24f95656449888d111256544478f47111651bc8a6830d11225d34969814b2a66430c04b94e105360a649a98f8f06a25354bae54e1ab2a223c44988891e8e222ca37914d061a052c96995f2aebb4a54bae4f479122453404b8f472b2a223c8a6889329c222147d9c89105c6025c8008fb3205e50327d9c655110e15ac6ea8fb2a81b5034443856b0ce65d2c42485371e6a3f74829829b05324af47a8935308ee39ec79696790f764baaacac891229a025cafa4fb39bb25b548378fb30f0a3c3a969d001110e53848a692d31122224caca94e10caa4004443856b229a025c171974910aa3c5c4478d890efe14dc9708e0928325b1444291752a8e4fea969c88b25a65144447883f0e0221549a388851b33221c2b586731b31514644880972be93626086810b1b115656a7086552002221c2b5914d1122224c04b83132b2a22341b19451250a5724ad094a51b123b4c445927b1e755656444914d11265bec4484f3bac5640526c4c891012e3ce27a3c8931bb604340858f38a29b224444a94e1012e) (ReplayFast.packedGroup 6 0x523c53d8a8d279a443c8d591cf255a36748d991b51412221499b95cb28364d74aa79535216a13e475f842723da3fcc33c91bb22ea222457086cd175a380c5cc95232afa465c8f2960b2d5e58f4751945706c640c2a2bcc91238d3b6e76d914922ea561c7f9944f0d5a4134b838f0f20dd4d8e9d4888f216259245658893020a221c86389f3291e29ec54693cd221e46ac8e792ad1b3a46cc8da8a091106221499b95cb28362fa4446909926ba553ca9a810d013640f461481bf02164f84a0b9191216a3cdc09f93631db63a1475f84270cf246ec4448ae10d9a380c5d68b992a4655f48cb91e52c165abcb1e8ea328ae32448e35363a752223c85896491596224c0828887218e27cca478a7b151a4f3488791ab239e4ab46ce91b3236a28244418885266e572ca0d8be9111a4264aa79535021a026c81e8c290216505c79b8eab027e45248ba8bff2b0e4a2c9f58ea326c612042a691bf28d23fcc6f686ad205255d29b1cf091106221499b8a09232242d48638a7b1d5642c474c9649159627cc4448ae11c064634ad18c07279e50749b190b514122b848638885266e2224701918d2b46301c9e7842723761b345d68b99235a4d7c8118ca7211a46929b1d3630efe576a818c23121e9515e44483c928ae40c276dc8931106505c4428edb28ee42c4b248acb020a221c86389f3291e29ec54693cd221e46ac8e792ad1b3a46cc8da8a09266e572ca0d888d2132553ca9a813f0216043479b809b207a3c248c890b51d563a6491388931106505c4428edb28ee485416390b12c922b2c0828887218e27cca478a7b151a4f3488791ab239e4ab46ce91b3236a282499b95cb2836223484c935d2a9e54d409f810b021a3cdc04d903d1e124f848c8854d175a548cb05942f26d25ad4a08877f2d524072a17c1051d5650bcb5b8f0f18fe3f8c9959568a44f22245708e0326c646343bf913d2b465aa4648960b244d55a689e9652a6c7224c44193631bb243ccb399706a6c739ecb8b93632cf14ea64499649027e4644441828f2c620b6c1d692572752042c0868105110e22344429569282e026c9f081b5037e452481e93ed241608546ca8d7322ea1accac393852a321f7c90a904d1d0a4d347f98e790cf2403c6c194f4aad33c5c8c853a9a322224c9d4831d063e4f8478b548ba4ca167ca4553a9a322223409f93a9051e495c16d96311e2e452492388932d8a45d44419417247204fc8c88887111a561ca0c82f528763afc753946903a22224a0a81d72ad23b84b60543ba8763d94aa3543b9eca5c5a6fcc883110e3aacaba906f1d4e37e4a1d5459827e025c7ac924528b252b26c6cd8d1b5636b444f568d912a2164b46572586c65c92772c10b1a6234d47724d839b0635fca145465910a1204a3290d6a4d72214240926b25fa4a0421a913728cb4b8ca32523b9d1248ec443952b200201a40ed96bf21cf54ac91c866f0bce2164808974922ea221424093b90c9a439aa95d2390cde21648c890111bea54ac8ba8ffd1f0d3ede443974b1f6e5282a6fd40129bd57e68009648a477221474488590ce248ec4419191093e120491c90111bea45d49dc4e6fa4723c8291dc6711d12216444882df0902488491d8e6f200257e4b34877f00d248840cf914f22fe224c240889105be219c43486711d122164a09937d0e1a203c7d09093229245d40dc968121c23c440b9904120864cd46c2923f241a48cc74890a12b0a4b74a2a537da826224404a8e89277245d4852828f1e46592c828937ca4773e349b8917527725124a2952dd8fb64b72afcce6f22fe224c240889126760b7c1b4900100d219c42f38e8910b2596cafc9691035a0254a09923b28261c3440d880f0e1245248ba95ed244639ec0dc86ad217205cc93a85391caa39743cf523ba9564294147828d1e4659b406a923b2d9a05b2737c89311220b7c1b486710bce3a2442c8e6f20a20eb41dd83b3077205440ad877f2c9649047a3870d0e16504c84996f922923ad4b4c917528b6445c9b48185030644542d08f111ecd445e75d965b1d4a488c88b87e11cf64e043568e5524e939be8bf88930902224416f83690ce23a2442c8e6f033e04d40c18d7d11220b7c80080691d12216404a9413247e3c8c8a491752772206c407870122a648cc0dc96ee9afb3e349b8904f22ea3d4c023810927723604a4394529cdf120444880690ce2179c42c96911cde1e146be838d27b139be42c85e70ce245fc448889309025a44a0990012cb606b4afc933b05be0da40348e6f261a06e4741828d02d2452429c80db22ea52acaf69223101e4cc26bec09505be35f491f8f232e595a46afc889105be3e349b89690a2ff45fc44885e710b251ec983517f8f0a491a77fceff110e2a34863917eaba7223c10c91fca3ff04eca9b4ecb959659847658d9caf1f2b2c81391cf23724ab4546888714f6431cb0d978ea10f223c16f9086a29f01a40f183b902dd48be90a93850d6248bc4418659229d5b3e3b395649ddf37546eb9564a617223c8588be9175a3a64a91960b1b862ffc60356a991260c34af94f1bae4e2232b24c88d2c923c6c09f88932322220cb5494171e2e221498592a91ddd5aa678d96a92d9e5aa444291ff2c923bbc4488f1b027e224c8c88883075a14dc78b95d32a820a3cb189641013a45d481e93ff2b0e43949de93ef0a86)) (q (ReplayFast.packedGroup 6 0x223271fce3f24964d8c449888d05ee0d9c8b6831d063e4f8499c4e3f911a224c8c8834f26c60d7c88856e7910647d4b73967ea4974d8c44991912496223471f9349294e075c9f294352ccd529e09f81d503ce50d4b3394a6a6934d24444885d110a59d444392431c7e492c9b18893027e4644441878506263f74a1a8d8b093e3ff4afd85e30c523ca49175349acea38fc92588851fba4d8c44688872832222442e9243027e4644a1a8f652692362a71fca091106221499b89f32cea5924446924b159646ac8e7950b255a4d8c9d4888f21622fa409f91912472426491895bb2b3a506c6148db903a238fc17082d72a7252b456f8e0f175a544c95f95232a6a582cbc196a918fe3d94b294e3fa6c6224c91c9649027e46449259675111a027404d903d1b7207447538c29159627cc8d591cf1412220c44293372a164ab484c95bb2462221cace941b2d8a505c9d4888f21622fa48a4917505ea2ffcb4a94a703ce2224921885d090246fc2a68f1121c22eb43568e3f22ae3ed482692bf2d52597c9458c7f2ad1529e44f9049294d36e60eb93e51df350d477c5675a4964d8c9d4888f112604fc8c8967526c64ea44478893027e0c7418f93e11b72224c18e831f27c2492c8c881d727ca50d416982f5111936e60e59727111959d64468f732cea55bc824943505ea4522925d3632752223c925888915be36e47b59649159646ac8e78a092a164ab48d9907b21ee59848da93a9111e42c45f48893027e3a6453d8f152bd6506cac5888311264d8c9d4888f0e0220e4840830d063a0c7c9f095672c025bfc446558bad52562c63f8bff19225a544468bad1ee64afc585928b2a26548c6038dc29ed73dac923888c9b73592456589f32356473c5048883110a4cdca8592ad236641ec9258adf21ee59848da8889074236e46db8db326c64ea444790b117d204fc4438a8d111a383c2a686792bd62eb4aae92bf2a6a29ec86391872a46582c80c96dd1ebe378c9d4888f24962224b24907b159627cc5048883110a4cdca858adf21ee383caf590b12356473c9569661236646d4443955d17d22eb495f9535112650ec8638a8d14f6461c44695232c16406441c8679090221742a6915703664d8c186831d063e0e1c9f0956728ed378ea0c839b1f2e389c6f1976e9ed7224c09f831d063e4f840e5972711195bfe09f888529325054240885d1126220c88d905d2af64ce48ba92e32dfe14acbb95081a48e223280ccbad111a4ea45f49523111e42c4449813f1d325aa4ac58c7f17fe32446038dc2a8774ea444790b12c922b2c8d591cf1412542c956907b15be43dcb3091b3236a55745f48bad1c1e57ac95f9535112604fcbc196a92b1631fc5ff928b1852594abc1c8851112221c33c888d10ba4d8c9d4888f112604fc441877f0e0257640e5809d282e026c75f903d28325e0ca1d524bac920e849b193a9111e224c09f919111060f040d1924b10720e6c3bf8701061a0c7418f93e12ace580480c8887111a51dc0e581711ffa14e4a3394b3210151de09f88852246223c38088832c0250f4449941528ee21541d08db91b6e36cc44288831d7e4d0424d92651f4e1a743a58f6b270551deab294772e65406678d9018a49704fc1d083c120ad420690a8893027e220c7b2911121e64204925880b2e2d51deb62936b0f0a43ca925c88f210255948288f090d5a492c82b536391260414443810b021a3cdc75593a9111e220c44293632ace51dc38088392c0250f496895cb0a9a19e4a438e212e9637a43ff87fd21025c1c9c494cf0fe2425aae5cc2913e628244498105110e431c5469649159629ec4418885266e572ca4793cd221e46ac8e792ad1b3a4ea45f4888f1d562234085810d1e6e4d8cab3947710721c04b008bad257e2b844448f632a46582c8c88e99216246cc8da941b2a6a52a4a1e877f29ce4fac7518893020a2234858813f1d32464499c917517fe37e460396b7279e31fca0e8f5d1fca469465392b723d63244b9b91e706264b5482c8d5923dd52a65d6888f0e0220e4a1e95672c024b448638a7b266e572c85a90b117d2127ca548b0b18523f74aa8903526ba2ffc5cc95c30d3a548c94591e323c23ba483393cf23ce3a8ca4396dd283a408c5708e0326be407aa3bd3632c922b2c4498105110e431c4f9948f14f62a349e6910f2356473c9568d9d236646d45048883110a4cdcae5941b111a042c0868f371d564ea444790b117d204fcb548c7f18524ce48ba8bff2d2a4f44a3b849f16164d74aa7928b27d6541aa3bd6491596221c86389f3291e29ec54693cd221e46ac8e792ad1b3a46cc8da8a091106221499b95cb283642c45ff969527a2559ca3b8bad257e4a2c9f595db111219e48df86ad2aea1f1cb2955079d3231fc5ff8bad2a46301c9e78f5d2a0d539eb248acb1126041444390c713e629ec5468a091106221499b810b021a3cdc9d4813f10ba539c42a888915c231fc7019187111e42c4b248acb1126041444390c713e6523c53d8a8d279a443c8d591cf255a36748d991b51412220c44293372b96506c5f4954f2a6a0434085961319224c2c44653639126042c0868f37013640f49b1885f10aa400a9b1c893021a026c81e8c2902164f84b248105111a42644419417110a221c79b8eab27522fa44478acb232227cc9b1900f1db642c40828887218e) (q (ReplayFast.packedGroup 6 0x2a3453d9185283604fc3bf925517d23fac5d692bf2a6a1e0c8358f2b2c4a39dc8c1913d1922223474c929310ba56bc2a68b0b29465954b5b952318fe582c6148fd2a527461492a8be911122b847b18bff2a464a2c603963d1d464a4c61493ceab3f2234acf809b23223b6444797272b3e026c44991911db2223c14d933922ea3f741b4813f1a6e34d46978105110a4edc0e488891d4e46fcb7382492d4d567eacf8893020a04fc8c88883110a3ac4aa296a9111a3dccab7969f11263ac444683691ee655140829191110a02749fe804727ce41dc99c824b2e862222b4fd03d27fe5a7c78483a70742494ca0b8db9232207cc77c92669b730744a0a8db92af64f74794905ca4a75dc49295545911a59245658a09204e2214441933713e6542c6e592ad11263ac41b48f73161656ec9189191020a551463f8bff051e2fa414c8c292162567c74c8fdf1cb23904b53959d19223d3ca38825717313ac6acf8893027e4644447828f075a0b6c9fe93feab3f3fac8c8877f2b3e3ac4384962522a2223c91e82db24113ac6acf809b1d62222469b8d2f11264a948c88ed91e36223a758d59f013639fc69b8d2f10aa224c082813f110a1204a4c8eb120b62232758cfb51cee152c85392212549416eacf809b053604fc4428893020a5264441849d20b6378444981052b3e026c4418f9b0842446c8c89545110a127409f949909020a6c42a8feb1d623f147d788831072559c90f905c9f5f223c6fa8ef52771416e75a9338ab3f2234acf8e7d20b5567e44688851106567c7d7888f2aa63facb128f27090221544498105027e3ed473b854b214e3964a4c4faf911a464416d828f27fa416a77acef523214dfe9bf8e789e4f3c9c7d7888c9e4f2234793888eab3f2224446959f11123ebc446559f9e4e223a7d7c89323223a5416d828f2186041409f93fd1f5e424c81e956f2d3e567c44f4f279126041479354d98a563caa70dce1b111253fc23c94d8a2b714cc8ad53499d5615ac7825363959629ec78690c71e264d8c9e6910ea6c72b2c8868a7b1e1a431c78992ad279a36727f5cfeb175a224c9b196492692221c71f829b224640f456591ab239e523c9568a8d249632445ff829d2752223c8588be92366464453d90c7279a443c6ce91b52aba5a546aa8ddb18fe5b1c44196491596221c863948f151a29ec9e6910f2356473c9568d9d10ba2154ba2888915c241447018e45208a57ac5cc931728e55b1e4429239110e4014b634d55a752223c8588bff175a59245659349110e431c4f9948f151a29ec9e6910f2356473c9568d9d17d22c2c6aa92bf251646cc8da955d2d2a22349258c9126c63a648c888831bb631fc8e691d11852221450493eb266e4d74a8d9523299951ce74c8c291fa53fae5d6889326c659249a4888d110e38fc14d9123207a5064b628acb2356473ca4792ad232242d4546924b19222ffc9d4888f21622fa474c8883253e551c3bf8ddb18fe29ecb8693cd1616443c6ce92311fd65574a9a928b18523f4a891c8852692221c9d493631c7e431c441809d1f36592409f9123159646ac8e7948f255a464444690b5151a492c5ff829d111e42c45f491b3175a51cc85196b70ffe50643fe950114f61e141c593cd1b62443c6ce91b52aba5a54b23957b2ac25c5c7f19215109e210c83192f722d645f42bd857d2b0151ce9d493631c7e4d2409f8887013a448c14e94732bae221c2b5906f2d8d575e4419191275238fc14e9349110e4d8c04e8f9b28e6575c53d90c7266e2a345ff8be92c922b2c4f98b0b1f2e2824bb44f97a7522fa45ff888f2162592456589f32356473c9a4948f255a46cc44390c7151a29ec9e6910f1b3a46d4aae9695175a3e5c5858d6b257e4a2c4468883266e28249ae95231b223a8c603924b19223bf48e38c2923cd5da6bb491e0ad8f223c441849f2d8e55846cc55d7911e1b4436786cd0daa1b4caeb91bb1f0a14cc85e5473ac923e5c7018bad2692221c9d490c711262b2c8d591cf291e4ab44468a8d249632445ff888f21622fa48d98e9910ba3ddc42a8ae118fe43dcb3091b52aba5a5453d8e45279a57ac95f928b239a4744a3993a9111e42c471f8bff175a592456591ab239e4d24a4792ad1f2e380c42e8ae121ee59845f49191112604fc9b1809d110e448c7bb8e452bd64afc94591b3236a5574b4a8c7f10aa220c44690b52496324414e8e99093e5b1c2b5956120de573c3668b992582568c6038dc2a8e72c2cae28a092a4645146038d9123c2546c77e94729f2f04fc9b19349110e02748918889090221742a691571c7e0a749d4888f2e52490c73e924b11063e6c7cb9349110e431c441889326c63e6cb248acb291e2b7c87b88890a9a21745d6813f224646ac8e792ad2322223485a8a8d249638fc5ff829d2752223c8588be923661e14186838b2e5e428ca808a7b1c8a36c49e690ab236a5574b4a96472af6558485e4f97ad8a50647cb8e472e5e4da43c18e252232419c8be8e132e45591e63f849f161630a47f59646ae5f221c44795471f2e536c21a92151e6a5cbcab05349a49638fc5ff93a9111e42c45f488932c922b2c4f991ab239e46444418885266e4d24186838b18fe29ec9b292ad111a2eb485a8f73161648c4add8a09237a5674b4a92bf251630a4b2954a783963dcc4465349a48e2232925d3631eca) (ReplayFast.packedGroup 6 0x3ff4b248a092b3e5e3c5659027110a220c99b89f32a16372c95691b3236a29ec5468887218e4614a0d919111263674447888d1dea5aa41479257027e58c45f590b5233e3a6433986790cfe19b4585888915c257147018f5b231a56c464897172a3a426caa495a321e6551c29995e92cca166c7608bad18fe1fcc3f88e9d239a2e64b8991e323a2546ca924ffd910a220c8c888931b3a223c78b96492b3e223477a813f2c620b6c1d6828f110e3a1427c8ffd086a52dc9ac8ebf2ba23acc8078ea7111242ecad58f5b207a57bc9328d930b2a4ad2af7d341282a0744085935326ea0854af78d631a8a41f278bd4171e2d5aa6ac394171e2d36766ce809b1106505c91c96a90e0220e4949959f110e04fc4499191110a3fac75f957b25ce3a9c33f866d282a199491e81d126a6085410b926f2dc64e02973cd9d013a224c04d903d1106505c91c96a90e022154949959f111a221c09f88851d7e55ec753867f0cda505433281d102164d4c79b92e725064e14b718fbc9fd73fac6ce809d1126026c81e96a910aa4a4cacf888d110e464492a96251bb25c5ab12d2151cf643cc29996652ce6418a7f5d64915962824813888511064cdc4f9950b1b964ab4acf888d1b3a4264add9231151a467c443959d28360274449809b207a505cb548701107242c47f59625232242d46ea8dcf08d61d24ac391751dea30a45d68be92eca44e495f8b99229254d49608bff05323cdc8d895a326a63a049f58c071d464f3c863906b2d0e5714ae191e123ce5d7c64891c69b3b5aa4380883910aa220c4428d9d1baa373c23587492cd6560a6cecfeb2c4a567c443813f110622146ce97011d5615a4802977a9b3b59245658a09204e2214441933713e6542c6e592ad2366567c546919f110e431c8878d9d236a3fac83596a91072215494990b12c4a464444690b51126485492a8c912e2e496487995470a665994a599297175a557463f8a7b222237ec91b8b99230a043481e9639258239fc84d90a91cee5b746e4928d15c22c2c7b1914518523b646e693d117d22ffc603960b235a58f49e791c6ae03221cb80974aa4ab5aa4446889323220c4c78c9711265548069008886ad5304fc44991912d522fa492a831d063e4f8478b56a9a3225aa4767929321624644b24959f111a42d4546888715962824813888511064cdc4f9950b1b964ab4449809d01364264bb1903d246256ecace8a7b2836431c9ae95b12c2e54d4b058fbb21e659cc6d84fbb81365d8c63f9191013a224c81e8883282e4a4c858959f111a221c09f8e99110a3eec08593531e6e3c24b3c904d253e3cfc942836304624b9c4448247090219e481d90e0a53f32446e18bff180d3eee04d976318fe42c44468e991eca32446e18bff180d5aa678b88932d52042c7dd56a99d9e4a4c85889f31412221444193372b3e2a348cf9649111a221c813950b1b9646cc56592ad1d32224c8c896a921e64a7cb32910f1b3a29ec63f91b52ac636c48c28b99294a506c6b292852a6a582c6488c291fa55aa67dd8ecf252642c47f596252c92567c4468a8d110e04fc449919111062824442810d14f65e3c79b90c720d65aa4ab38c7f2c3a4144b3c904d278639dc29593391fee45d46488f3f250a2224a5987b1237d587609f96a918fe224c4419567110a3facacf888720d6431c7679293216258944468a8d20ae58749ff885f192239fc73b854927ae41347fb4fbb9f762e64acf8ecf2162221c863964915962824813888511064cdc4f9950b1b964ab48d991b72b3e2a348cf910f1b3a4d6c8c8888d1eca32446ed8c7f216a3a645ff8c072d2a370c9459617175a53c27fbd64915962824813888511064cdc4f9950b1b964ab48d991b5230a506c8c890b51d3230a45ff8c0728e25a546e18b9925163fdcb0b8b0b26ba56c2767d2931fd658948c896492b3e223485a8a8d110e04fc565888511064cdc44989f31412568c767810b021a3aac53d8da91e6e431c835918517325aa4ab19657027e224c8c883ad2a824ffab2bd25d1cee14acaa5865916164d74b2b4ecf827e224c8c88ecf24aa0c7418f93e11e2d3b3e44991912b3e223485a8a8d110e3b3c18e831f27c23eec5cc8da89d9f224c8c88ddb25263facb12959f111a42d45468887027e220c442916d2d8a43cc8358da917321a943b3925d24ca39dc2958ecf212243ecb2195649c7b38f4ab04fbb910a567c44391911bb64a4c7f59625110641ac7cd87f3085a558c7c2925d1f7538f6a7194fe9b5359248638a7b159636a292ec8830936119438186a50ece496c92e8e3ca5273facb1291912c92567c44690b5151a221c09f8acb110a220c99b89f314121e143bf878324aa2fa453d90c720d6461473b8465175a4a4c8c187bf0f6e3facb128783110a567c44388830f0a41ac73b8e7f1e5604fc3bf9255111a224c085810d1d564d4c79b906f1c424a0c78485bd247a501a949d2932b46548c960935d173242642168fd8a5271dfc7f596250f062214acf888711061e148358e771cfe5d8c63f90b12c922824bc78acb204e4cdc4f9950b1b964ab48d991b5218e2a3453d9185283604fc92a8be9175a4afca9a913d19223a64b058c291fa55d8e09f889323225aa4bb18ddaa30742c4b248a092b3e46443c2978f1596409c4428883266e27cca858dcb255a46cc8da8887218e))))) (q (q (q (ReplayFast.packedGroup 6 0x443cb3090b1236646d474c8c9118fe51c453d91849c9b36c4879936aab9f4854858959f20022b2c5049027239e4ab47018c7f175a22348d9813f012e39ecae794830d46396c726938320a2217c42e905715c23cdc87b8d572cc2579c8da955d2e325a54b194f39a8320c7cacf90b1012e422c5f48bff1852400475e940f110e431c5658a09204e473c8dc92ad151a5adc74c8c9118fe2eb46ce89f52366043453d978f1e7246d4aae888b172e5a54ab190bf29e251c4b2991852516588c8bd5419ab3e025c8458ebd281e221cb5b944d1c7a04fc44294190216043479b8f392c5655dc784888b2b0a1a943f995631cf64b2cb499651254d5066acf8ebd281e221c9a496b7289a04fc04b88851e0a50648378f352ada536c42f885512465d148af9051053a42dca1f9604a9b72214acf944d2d6e3af4a078f05110e5064ab68477269241bc79a96c5027e025ca6d87d92e2a0a7495e873b22ea1dd43b987af1f1a3ec4b825715910a5484abb8f0911164af482a86a52e29536eacf9419012e422cb5b944d027e2214a6d8e1d20c63a9429c913127ea3cd47d3829d1e6e4af473e91751cee3e342309440a7eb548478493f4ae0b5c1485b5715ad263caaab6c887242a55b4b8a968eabcf48546d895e720c555b6b62956d2e894fa64438785283241bc79a92bd27d21eec7fd92189d7b2234acf8ebd1ee64c4a75ec88910ba221424090b117fe3af43c28adf2d6e3a646488c7f111a2eb4a268e3d1412409cacf90011596473c8d9813f03b6025c44391b90a9a4ab487b915727ae4b14b1896612c2246d4aae8be92d2a46fc44388851cfa10dcb9c95771e2238346f292db1cf546fe8df91750eea1dccabb94ff1f1a38241c0930f11164f4c70d86a5273639ec99087fd263546fe81391cf23724ab456f90f72cc2221c92188890a9a21748588bff237e1ac48848fb516164a24a9792bf2a264a2ca918c071b854c6e30a97049d7b2b7c44496b71d32324463f888d175a513471e8a09204e567c8008acb239e46cc09f81db110a2ffc858848110ba493444391b90a9a490c95690f722ae3af4085810d1d565e3ca978f37236a5574abb91bf0d5a1ac496296312bd65844b1b931b17d24afc94592291616544ca918c071b861c047da92bd086e4b6a6e1d0b11b8548a64428889090241548844ebd9112221c2a6885d1e0a506475e922929454936923888cad6f223418696b7249a567c8008f05012e507ca2695f51e6a04fcbad8dad110e36941d581db110a3ddca0c93bf2abe07bc95e8fa71206535444f9485292e5b6ca9983c121723cc406c909f1d3e39f48fb8e76a77f221c44492431d7a3e9c9df56b7a89a57d4186959f027e5d6c1d588850216043479b909f2aee217c95e55f5ab3e22346d695f5110d36b67b99312abeb567cafa810b021a3cdcabb830d2b3e04fcbad8da50756223471e8097110a36b4acf8f771bb237546d2830d111a38f44428f730ad63cbc9b484372d1e567c800813f2eb6076c04b888521465adc3ff87fd1bf6572444595f3255643e4aec83c71c023a0c9ab92832cfe53b4b5153579f7a513c3a1874708fa4d5c76e4e019c02017cb4b8ffe9b5b3c149898f59021604347558f37213e3cbcaf98dad086e5d34b6e959f027e4b7ca2c56dd91125b747e89682abeb37646ea830d111a567c4428f0528323dccb474f2f8b723cba8b3d0b722e241448b356d59e1e5b52a26d59f289a4c4c04b888d2bea5cf2a26d59f110e4d24442974b1c7b567c09f81db012e22147538e3d289a221a6cec88d2b3e025c6ce8887262657d47b9888e9b3b22146ce959f012e38f475f84bb093e3c1475593409b3b36744439037111e567c9898f73111940deacf809721153676442959f012e367471ecea70ce63d626cecd9d1c7a40dc447959f269204fc0ed80972ace552c71e8d9d206e559c44292152b3e4d2404b84cf099613347cd84c70216043492f8f391e6e10dc44590a50fe645d4b838ec11fea3fccae8925b0b26163c39a963eaa97552c44582e32a42382414c829b22ea4d4ca5390d51d824d0ca529501233a3ab46d750d5ab3e025c14c829b26a6507c14e8885111e4b442dc85bf287a4af482888431082216cba292f72e724354ac755679b3a223c29c85330a5639ecae786a3111e3cd473d88852b3e400409f81db012e559c72990bd20a25d149c895f702d60c747c6903d1d3e02ac9a99175223244fca94941eaacf223c442829d1e56559c7ee84372722497c82884c320bd40de447959f2692025c44284b7097612d425e849f093a4d0c78292d1021604343a28f39206e222c80b8f2a9c7b3674447959f2692025c4428e3d097a127477a94d91ddd3bd6acf84bb097a552c777888b053a5482b18c1a5263222226ced59f051e4c1a957d21525a239ec2a192aeab3f22144419191027e567c443888d1b3a223c14796311dea495cb548f171ffa48546e591631d563d94b8b93852a8e1ac4a4551639b963ff444288832322224c6ce888f1e2e567c443888d1dea5aa409f9631051e458c189961f1e323d6cb838889248637644108f86a2c7372c44191911126567c4438d9d111e22144468ef52d523ff490a828f24ae04fcb1882db075a5c5c9c28dd91d1243cc2a185b90d665c1c8b194a52ce64dac74d8ee5063a043478e937527c239d46b38f1e9b97) (ReplayFast.packedGroup 6 0x415492750ed90aa1ffc87651af86aa46ba776ceed112951168f194449a8334ec6a08d431ad157e65d6888d2bf22b2c3808beb111e1c3493e8891185236747808e95110627cc8c88893235639bc85a82db1e4204141b491cf161655049fe809f110a2824a64933718fe542c95692312b7646f4b728a7b2b3a4e1cb1b8a8f2a4e5e22b72d6e52546489274ac8910e02223c04b93709e0322444448f01281e224a780d5f9159622247018ae11e0204cc4488d9d18522eb4446870117d6223c386927d110627cc8c88893235637d485a8e9505b604141b491cf013a026c84c922521265be4a648885141229eca5895bb18fe4cdc78191b52aba5e34ae296372b4a5e22912d2252dca4f829c3c891290e4e1a6a9cc7f1922354a9eed27d1e2629ec786527da4fa431c443527da4fa4f744488e69028219149d24e699cd24f1c4494e699122367444a927d012e39a4a57878503b648ac4448859253622446ce88950e0239a294dc83921e14f8e8ba93e29cd3221473488911b3a2254449927d281e223c16f8097020a076c903888910b249f498394630e1a45d496796112536393cb454e69912249f404b93dd0c8a5632a57d24711194f8e2408f3527c54f1e08290c7110d375e1b4888ca4fb2214448927d1126464444690c7110e375c3868701111e3a5416d93c69baf375cb45927d10aa223444990c7110e04149ee8e4b295e39a493c8e5aa95f375cb4586ad24fa21547de87530e9a431c54f8aa10b9e174ca5793dd2e3a3da445092cd1ce241b4af1543d911e20e4a1e4dd7a4fa21544499191111a431c44383691bae11dc735888d24fa224423b8dd710aa224c8c890c7110e0da4b8d870121955c6eb8d9191111a3a1c78e847724fa215444990c7110e0da474a82db1d723a1c963919105b6086cb8d888d1e3a220c27b927d10aa224c863888706d204149ee8a9f0eb638543ab94230e1a39b494c86b32cfe3dbc9b48111059238647fc4eb99d721c349e34e6b911e1c048654e6d9ed250fc7368e6aa4fb22546ce8890a7bb4f748638886a7bb4f744495475906222527b4caa11ed22a7a9eed3dd28ea224493e8785248e223293ecd9d112a503c444888f012e49f48754e5b8efe396aa3ac89127ba223ca3a8d5b23223a5416d93c7111951d6afc93dd232222446ce970b17fe2254418883510aa2b2ca3a910d1a964ab48a0971d2e3649c453d93cd17d6223c8638f5715422a7c4428a092b363b2c8da8c292a8222345d6955d2ea25a5463f95151b8a3da44428481110652bc5508a9f0b9a3d447a99067279219ec7c35515820a57e4565888915c2380c0f695152bd64afc94593eb2a76324497494de9ed31dcc3ba8f68acfb3a1cb3e9298a7bb4e5c6ce8890a78f223c5508a9f02564f1c9ee9093113e4dcc96390c11dd543ae44a885921d65a34ac6532d9d5615ac0e55341a682505472bce5703a15e2684d8c911d325e228a3c105228e4cb275ec7430ee63d428c0c2e3287d567eacf8892ac231204a1f873c9b3b224cacfd59f200204fc0ed80971b3a5844acf918111163af4a905611911e0a3c1d682df2c2201a4b9d94c5210e35bc8954ebd911a3af41b183132b91460644691812d76430c75e82f706260d8cacf809729fe572471c5181911a3af41898363027e57248c056bb911a3af41b183132b3e025cb5d8dbf2b9236eab5dc88d1d7a0c4c1b195c92d7636d4acf8dbd2d6e04fc75e83131e1222343f986a506c651346ce81db012e2214abb8f3d2b3e55dcb5b813f1d7a0c4c78487f30d4a076c04b87010e061bfc492909526e2457cb15885f20be493474f888724523d646c6933528d93cf671c940f07923cf4922888722ce4844930966f23e6564440f862d08fa574475690df246a4482b5dcebd06265134acf813f110a5aecb5b959f1d7a0c4c3f9944d07923cf438091671baa4caab5dc8892d762224b5b813f1d7a0c4c78487f30d4a38f4442940b0d4a49844448859103e456aa05d15f10be1204a0556bbad764d24380964322be389c75e944d2d6e567c09f83131e1222343f986a506c638f404b88852f02457c42f924d2aee1204443944f2c561acc9428da71d3644f49658fe29c4f0e9c7134e39ad6e567c09f8ebd06263c243f986a5289a38f44428889249a1204b5d8887269238e42a0879b1c623e42914c8851112120491490551f554d2624095771e6a1cf28b3c0971e6a459c7ee4ebdab3e3af4a078887289a38f404b8885269250648d987830f0a567c4439349110a3b5479790a30f6a1edc21b95c924323cacabb9684a36746cc5cb95211c120a6414e829b22ea4d4c9f48f04a367567c8008acb1412409c8e78ebd281e46e495691b3236e5064b5b877f2162025c8458be917fe30a463f8bad233e588ca4191bd2d2a594c94596172f1e53c28cfd59f20022b2c5049027239e3af4a0791b9255a46cc8db94192d6e1dfc858809721162fa45ff8c29110e431c5468e031d32324463f8d9d13ea467c887966128e229ec8c25419ab3e223404b908b17d22ffc6148a091d7a503c8dc88872d6e51344429419063e3ce47268f352b9e11dc834888b172e42fc9c15069ab3e025ca9090691c114e0eacf90011596282481391cf1d7a503c8dc92ad1c06221c8638d9d13ea2a34a26888d2d6e30a45ff809721162fa4a0c831f1e723934ae79623233e)) (q (ReplayFast.packedGroup 6 0x4bdc359854521e63aa4306827b1e3a06947cc8e351b3e019c9e286590fde063c0c585872e1a3aac7624e6f9b3a46449478e6f111d53ce4489191013e3c82853c1410266429a992ca09110a592456589f311064cdc9924d9d9b3a2242a78d2c129e22ffca798fecac734d6cb1c91c2a3ab223c5f48d652be1350e6a1888e9fdb2ffc7f650a9a1524eaaaf5cacb11122b8470195eaac3322345d69618a86f48e45855311ad964d0c29c9310ab8f5664ae34fed9fda50dc94555c7ab8e4754aef91d8a01b5a5480692711aca5094a68561991162e64b0c4ecd9d9a29ec78654f39596565c9608da129e6426aa4ecf5d293a50848ec544f8f8e1f14a27548995965224ace92c1263e548ab67cdd90a664aba6e7cdcf1baa5b3c447500995be222454688871fb64024ada8f129d5b3ab4216911cabe342c4af851c397fe470a98ed3db2e9641bc96c50a591223ad49bc8d61214954d685895349a872fa46a1565998fe4fac8e695ad992231fc74c95aca137426c7f651c3a3865964858931ca7572fac5ff900ca75b222457093acabd743dcaf551ff83b647faae9c88f051a574a9c6c3312719361e034819f1b0e4eac99a9090a1c704cc31690e32a7d57aeaf5927d2b51431e53d8f0d1d9a221c8638a8d279a443cbc25589a7a25622ad6d1d12b5956268e89588ab5b56b48ec5589ab1247629bfd37f111940068009648a34f469cacf91a8a3b3469cacf91d89e073c0cafe5341adae4d02b99d733112935366a688869ddf373c77751478266451ab92d7251125557e099955ea1bb4374442506fa0de221a92ed25d111d367e1618d9ea3ff5e348ff5761ac925d829ccd78d273136866d0888caa47548c4465387af1a2b2c8864ddda55a48c46ee5469912635844429469270e076c9038f73111a0a3444784810532365c7419249110e406c755974b1f9e3ed421b8f2f1e6a493a7e7cf73051a0a648499135111d406e0ed9433203605047e7524986d24922903c67924e6481a9c3c885051a223c14c8d971d0635847b98883112650f49f98141270e19e49399498a70f22149f9938720ce3ed4aa992daa8d30a344478299251d35866b08299051a223c6cb8e83013e3dcc04b8885110650f4aa993f3111a3ed496d9469248e221a96dc88d248e2214443843724ca4b6c8054d6198523584aad828f17fe025c44189f32322224cb2491ab15965cfc446948f21324ab491895bb27c222145048bad2aba4cdcace9637175a282493e8d31216a42645468a7b26ba3684ad296591fda4fac8e5936eae7f4f8404b8d612ab60a3c61482c91ee65cfca348d311126592456593fd23563a648c889f31106424c04f9239110a2824585888d175a4cdc85a83692a164bfc956923118fe56ec8de959d2b425a9c64895032eee3bcc80396e726d24e143ef900aae7f34c404b88931ac25924565955b051e46ac74c919113e6220c6148a8f1a964ab491c888514122c2c99b959d246256ec4468bad2aba58dc1b492ff18fe42d493e95a1192229ecb9f9702aab73674aad8c291ac24f84449888f21622ffc5f48d311d5e220c4f991912c9246ac9478acb161622145049337111a2eb4a8590b524624ab48de95bb2d2a28248588bff2b3a4afc94593eb23964dbe9a9950f26de354a757d28f278d3bfe53d8efea34f469c757555b9b3a05047b99093226a223c146955a9ee70a74a2f4f5390ba3d4a6add1751f1939d673a82e3051e0a446ad828d21264f1c7b68f730f0a4d14809923f0e3a58444424f7385220a349e38e751ee6221c2b58d5b051e0b8c8168291051a4f1c73a8f73110e356c1478e81012e4e92816cf23247e00f48168f8d274a22142a396d5215e4f8a73ac88f051e0a446ad828d278e39d417180951cd200f4849902d1f1a22148ba84812c223d8481f88870ad62214338917526d209a46a792db20c25a84a8092d11cf637cc2c14e759cea4c346988d7b1aee5d3cb2581db2a7d4c3698688872ce2223ca0290e70c5e5b529d2d30d21260b8c44291812c22221424090931ec23db4b38866f259e1acc9d288851baa3eda9d2d2d1274a4b6c9d185411dae3c3c30690ff1d3638c4126902d0b0d4e96442848121263d8496793b9274a514c3158e42adab221c33796d527454f1e9a99432a74b221c9688885090239ec94093429cd3011c8fc578da0025922781d0012c9146aeb248acb2356473a8d3d59f234d564eac98894a49f493c44a56f98e022252afcd5f9112948ee91d8894a87b50f444a52d9a5b222529f1d3e3112943b68768894a1cf439c44a509390b222526facdf51129596eb2d8894aaa3554444a4fcb9f9622527e0cfc11129371e6e38894aaa7554c44a538da71a2252ba4d74911294bd697a8894a997532c44a4dc99b922252912c701112954f6a9e8894aa7f54fc44a5275a4ea2252a43d48711295126a248894a6574cac44a5345a68a2252948d29111294b3e96788949d773aec44a5171a2e222527d0cfa111293ed67da8894aa4f204444a53878bd222529fec77f11293a5643388949e0321a444a4d69923622526a1d5a32b3159e6acf928eab271dfc41c87f32b2659e4b9955fd9116223485a8bad1732222470194d12582568c56595c52b8642c4afe559997fe42c4acc545d910a5174444559fab3e2242927c85922e25842810c8850ce6215423b90212892) (q (ReplayFast.packedGroup 6 0x48748da955d2322223485a90b1238a220c9ed943d24fa2b8499b89f3228a478ca228ea31b9e4b4494b8dd1296e4e9c6ce888f27e64f6c9fe919111061a94aa8925d0fe61b348a892651d8241ac70f53a797324e9c6ce8be9111e2eb4b248e6f1112380c992928f16165344a6e95132a462b8453d914523c646aca589661257e57a4a229637159648748da955d2322223485a90b1238a3a8c546927d11064cdc4f98b99232e3bf4781919123e22232781cc7f28f94e9e8cb8c911dfa4c0a94bcd9d151a29ec8c8888f111a42d444193db287a2eb49478b0b27f242c45f4927d2c9239bc4448e0315c24cdc56593fd13e6485473d8533252e2e648cb8efd274d373e6ce888f175a59248d58e6f29624c944448e032cc24a3c58594d12c6e2b2c90e91b52aba464444690b521622fa495f91c529ba544ca9195e91d4627cc9e6888327b650f493e8ae1266e3a646e78c2917323c0cabe941d2046469c8468bff26bd53767378ae111064cdcb2489f329b939be6ce8883266e4ff4b248893232227cc2408891111a39bc585927d1ac228247ca809f01360274a64867921ba542c69f8d9d2a1622447ca809f0902532433c888d1cde358444190dd0a9a282493e8b0b23224cdcb248acb27fa3d0c4f9943128c2538c75a93d727364b142d59513151a59da69fc88f27b64fe453d943d1a7e581c73d8a8d21e6041482e550b9b3a22447ca809f0902532433c8893111a39bc6b0888321ba153404e809b1616592456591ab1412542c95695bb1bba464485a8bad18524c949fe8f43215250c48ba94e328923c4490a8fb527e6490c5f58e0329a258dcad292bf23863fb49f591cb28c21f3cad686b32a1e087c862913aa15336744488f95013e1204a648679112639bc6b0888321ba153404e809b1616592456591ab1412542c95695bb1bba2eb48c88c29264a4ff44478be927b64fe4a1e92c529a258dcad292bf2a4642a469f92d1242a39ec29992972966570cb61940125de4bccb609154a8c33674a6484811e8646444468d6111262244a188f95013e4ff42a6867911064374a71921528c2027404d93ed28024d4c81256c39b3a3244b6154c99b3a224c8c888911cde221c0828f95013a026c4468369299231fc5d68b0b2c922b2c8d58883266e3584504950b255a56ecbb09637013e377485a8c291d3243d40a08133254606ec9f9888f17d60b6ca1893ed042a4afc5ff91c322ea3244a1193d123a2546c547964913e6545aa8dd5a52a463fb460393eb2a36469c84692b7279e30543aa8e4d2e8241346cd8d80a1eb39bc5478a0924fa2c2c44193372c922b2c4f990f514f64d7287acd9d1852224c8c888911cde221c0828f95013a026c4468369299231fc5d68b0b1ac2220c99b97612c922b2c8d58a092a164ab4add96371b423774ad290a927a2446c2408f431fda4fac87a9175058e4bec6ec8dd30d5a1f747b093e324ea5914afc8e55271a508a97dcd9d175a39bc5859649159646ac4419337112622346b08a092a164ab4add97612c6e221c1b4810511223e5404f8ddd1852464497d8ea703a23934826936d26d24e4c6c092cf27b657e44478d7502c6058416d96f127c14b3e6ce88911f2a027c449888d1ac2220c826936d26d250541b491911e864b3cb3e86b32cfe39eca7d8fe104f209dcabd82f7058e5bd287ac893020a22341b48d6121ea4522726cd9d11260414446911b2322027404d8369299231fc85a93fd1ba237547268ee32e66223c5f5923d20a20b6c8a9933f2dca5e2297dcd9d112622444438105111a446c8c88f95013a026c1b494c9013e358424093fd1e86220c97d92f12d02485473d932b2e663a242a28ee3111e414491e82db1ada3f8435992cf0f9e549ca3c92909f2b3674449888d1cde35848c8848127fa3d0c4418f951e4249cc8ba888f28924b8c9ed93f325725ca47da8ddf086e378421993b9110e1514879810526d614cca614d619ac23af46ce888328d212745ff8891112639bc5858bad111a46446149337264a592456593fd235627cc16d82c5111e2fa485893f31f6a1ac453d9365141253dc9568ddd2b3a3b2cb4a92bf25164fac8e590f521460d8c1b48fcb110d35866ce888328d212744488d6124e63dcc44984811e8650fc97194492ee63ed42a594871d76429c9548886a0bb532482e50f59b3a46448888dff22da09246a9833b21e951a66ce88911ac249cc7b988931cde22348c8848127fa3d0c441946905b64c3c4478eef287a4fe49f981411d7a072ca0a957b28ce55942a290f30a6639349b594b32612530c91b87d2a8d336744488f73112639bc8c88d61287e4b3c35984811e863d84a24888d2cc65dc4a3493fd1106438497890db25f64ee427f93691d12151487985331d52429c13c8f1d1ff236744498eab020a4d4c6e488871cfe4c9a7fccff926d6072c9f294c31bc23ed497a93f3031645944474ebd9b3a224c4488d6123220b6c44784811ee63af49fc8883287a4c3c77792731e863aac082974b2922221ca339565121e1ffca3f87fd2e0e1fc47e15273912639bc753867924e63fe2a61cd9d1e86429c44197071d82221c71a94c322ad39be6ce888d11264644448848127fa3d0c441928f093e3db4338888f05b648ec7378f731ac251ecb2590111ab64de4b088e951e0251d4bac94ab1e8a3d849b4945b2772) (ReplayFast.packedGroup 6 0x223c5f5927d020a451c0eb8a7b279a57aca0d888d06d2557491c9011112230a493c911117fe0bdc5048c7f26663d8caa79033175a548aaaed541110e224c4469191216a39bc4448133020a4fcc5f5928724f2498c63f8c292f1359248d58e6f29624c944448e032cc255045478d4b14f64f34af58acb24fa2c2cae295b1243a46d4a0d9789175a5692931ce6f1112550444381ed112604146a69262aa83550463f955d17d647147378889026649f4b248acb23564874a5893251c0659848da93fd112646444418a7b1b3a22343f990b525522a3486393cd283637d4a1b92392b8a56c4b0b9591296e14cc2dc90f321924444a0a8bad069e0d540e895231e1653caa5bd1911b3a223485a955d17d659248d58e6f29624c944448e032cc2550463f8acb2552431c53d8a8d279a49f46fa94372b8a56c4b0b8133296e48748da941b21a25772ac8d1911b3a223485a955d17d659248d58e6f29624c944448e032cc2550463f8acb2552431c53d8a8d279a49f46fa94372b8a56c4b0b8133296e48748da941b0fe6220c2168eab2b224344aeed191216a49f4b248e6f1112380c5708883266e2b2c4f994f3141257726fad1c5112646446fa810b021a3c926fad1c5232237d4a0b88831b3a10b4737888927fa3d0c7aa918d21da15ac809934328ea16fc2dd94cb253a450a8c6ce6f111204ccaae954118fe367495494b7110610b43f98f551f0a14cc86891912c922b2c8d5921d29624c947019661236a27cc863941b14f62a349e6888d216a2fac93e8ae1266e2c2cae295b11412585c8c695a329e730a45ff9032a82f39bc4448133238a5574aa08c7f1b3a4aa4a5b9649159646ac90e94b1264a380cb3091b513e6431ca0d8a7b151a4f348c8888d216a1fcc441842d17d649f457093371126505c24f94f31db22c2c4488c29051a2ffcae28a0926a656c48c68f552c2e568c7c290330a664342a5bc7f32322220ca5b86cd0dae371c835941709364994900506ba322220ca5b86cd0dae371c83586f90dea1b642de84f92dae1fcc21693fd1e8637dcb7090471cae3aacba58ec11d1a14ac70f94751f4243c272bd4151cae220a954ce6f111204cc4498883020a4aa475f91911b3a224c082888d06d244441278e6f110610b43f988892ab23e1429c813303da491c6e892a91e865c5c27b95872a5a47d470a95f91f7936764468d9d1cde222409991c52aba550463f8da903da220c4499559248e041488d8dd12552592456591ab243a52c49928e032cc246d45cc935b13e6580c53d8beb15c24cdc8c88a0929ee57ac6b28ebf21a25c5cac38891185245d416d8bff1f1a2eb46f7943729114c766ce931ca043367481088949e8736747a150339b3a37baac9cd9d2b25438e6ce90e2adf33674b7c55f99b3a57e291dcd9d24754b666ce92d8a7c736749f157899b3a5e22876cd9d21d9424e6ce9092ae073674b8157779b3a5dda6facd9d1be94f666ce93d8a51f3674947565b9b3a596ab25cd9d2c953f066ce8fc09b8f36746e3570b9b3a5c2aba4cd9d2e91532e6ce94caa027367480953979b3a4e5a912cd9d244954f66ce953ca96b3674a5a8894a7e736749f954499b3a5122a2fcd9d28bd44d66ce91349d77367475d51719b3a45c27d0cd9d1f413bb66ce8eec9edb36747b653db9b3a4f6aa3acd9d28e94ff66ce93fca7f336749fc50f19b3a43c274acd9d1d293c066ce8f009ad336746b457179b3a22249fe8f432e2e03b419d8337206641fc44991911cf63a2c9bf4ebf91063afc2ce93409ba3367444493fd1ba23754b6794430b46551c0768337220d36a66ce955d2c922b2c8d5921d1cde52c499288891c0659848da8b9926b62facaa08c7f13e6431c6b293ab2322223485a8a8d1b5257a48e68a7b15c2220c99b927d14123d8c7a595c32e26478ca3e8c292d6555064488d9d2a823d0c9fe9191111a5c44a8288831126471490296492aba35249a98f752a8e4134a8787f3085a39bc444809d1eaa4fbc1928dff06be0d9c75b83bb02665dc4a42816d1f0a3a7c3cb852b1e664e143589066a40b4644446889306a60c3c87f91c511224644146920504ce50c2aa0d191111a5c445cc888d238a224caa095112322087c7618bff192255745f58e6f110647b4b848d9d2c922b2c8d5921d29624c944448e032cc246d49ad9695232242d45d6961925165d4486392c12b46301cb1e8ea3260630a49e75541a38a464416d8890aabb471453d8d9d175a59248d58e6f29624c944448e032cc24a3c58594d12c6e464444690b511262b2c90e91b52aba04cc570889118525504a6e91c31412544cad28da11fda4fac7518d5306c64fb4b8895a118fe4d548a2947c9aa736748c8888d216a2eb4b2491ab1cde52c499288891c0659849478b0b29a258dc565921d236a55748e194dd2a263684ad28fed27d63a8c5708c911aa64c0cba89145ab324514ad951c5912236744478bad2c9246ac73794b1264a22247019661251e2c2ca689637159648748da955d2322223485a90b117d24afc8e2889311064f6ca1e93f902664ff474c94dd2a26548caf48dcf020a446ca7e9559255231fcb5c91cd2b86511461493952c1a3d748d3908d17fe54348f54dcf941236745468e6f111e4a3c58596491112380ca6e951314f646aca5893252cc22eb45f494d1257e548caf496371596)))) (q (q (ReplayFast.packedGroup 6 0x76c443932d0fe64a3c0e78ea727fa5d2c6d892d8a75b222c9d68893251e598e44892072aba025c171966329aa076c44791af00d24d849cc923f2abe4124a0153ada40e55744488c29275a2c2cbc68acb281e44345048e07255a56ec4458b992ad642d41718097026647fc63f8fdd112639d477f888f17d258e48ea93d127d64b0ca4e5433a40e2244aae8c2916165e34565940f221a381c95695bb11162e64ab590b5012e04cc8ff8893286634d40868eff1e4a58e48ea9658a75b28247038b0b2f1a2b2c57093ad240e55744488c292f1a04cca1991ff18fe2c2c565940f221a381c95695bb1732222cab590b52c724f447018097112634d4086952f1e4a544c8ea8f4b27d6350ca4e51ffa40e5574448940f110e224c8ff8d352f1a076c0998097110a50cc0e7924529aa4cb46d2810d1d4e07bcba5904f111e4894862974d1f4a43fc851906f263a3cd48b8943ea1ff0cbc87f50c5aaba0434862834100be4d2a8ffd1ff251e223a8ffc8912aba221444982df23fe0c3c146821925063d0c03483bb2ba60ad49ed91daa3ff4a3c44991ff247f5574448930705224d4a8ffc8912aba481c8ff923f1d165e340ed81332aba223c1dd966900d2224444995371ac6535c7919306a3ff557403491fe9d173a2caae806923fd3a2eaae8891043a3a2c16f940f110a48fc6ff90a32d1e11dc03483bb23fa5cd4a2f943f1ea1503e44892072aba503c44955d3aaba574c44850219e8611dc810905528923bb2aa7d54f185254d4af89588a78f2244aae920702664f1a849c8912aba224c44790931eda4ff444292cd0d66592ca3a953d20a212047a982df2c22404491d922128a657b485290e127724da4731854521e614cca678ea90c1a48b471a923d0f3244bcb658d9f1ae23ab48c54d87aaba481c09981db2f1a3a2c3508d87225239e2bbbcb972eed3506aae809329ad4d2eaae92070266076cbc6934b1a8243fa961d2c32b31481e448889317fe557444280971112076c90396f9212612048e58d2f1a66043469c8e2b2cb65ca489a888f05be5a44a1f888728ba4bf49408dd70c9218b4a808582acb7557444280971112076c90390930902472c6978d331a7238acb2d96ab2aba472c6978d33111234e4442809703b6481c75d927f2aba3a146e9978d23962c2c4448d2f1a6634e46148885012e076c9038ebb21261204715810d1596282481391cf2df249f456f9135111e2fac16f943f24d6519439b8a8f26d2375c9ee91f9175a43dc7ed8ddd172e29ecadd961b201a56a4acb94f11bfe1f24b2c527f8a9a221ab55d6ab05be55744448885012e076c9038d2f1a6634e484984811c565be4447927f1e6a45c4a1f5729aaba221404b888903b6481c84984811a5e34cc69c8e2b2cb65be4b5582df111e3cd48b856ab910a222424096f921265844a1f96aaad2355746e98885012e22240ed920705be50fc9355135911234bc6998d392df222248499134a397557444488850902025c0ed92072126472c7b69691251e223a8e5d55d1852025c69a904f111e2fa48e5955d2df22224442888d012e34d4827888f21625ca45f48b0b175a30a424081db240e5e345658a09204e473c8498adf22d2221c8dc90090a9a3774add90a722ae50cca978eff1d565d2cb1b954d258a4c64a899523206631fc1828d792a820cbc7df51cb9922472cac693f2a39755748588889110a5be4b948b0b175a2234240809703b6481cbc68acb1412409c8e7909315be221c8dc90090a9a3774add90a72d2a50cca978eff1d565d2cb1b954d258a57c4a8993eb2a46472cae35169aaba025c8b48edeaa830ca463f4d41aaba076cbc6832f065205aa69cd55d02823db49e34d35aaba34d469c813b278d46beaae8893111e076c8d756f991224dc4b7c888ea6e3557404b9370a6c355746998d3926c144a6aae8069034244a46a0555d910a2234aae939717d655044438e6f1112224c8c890b5250e4644449955d272e5504443949b021259241a9920f218a35244485649aa8255749cb9649159646ac90e8e6f29624c944448e032cc246d45478d4b14f64f34af5941b17d62eb495f93ab18fe5c7c50493372a4657a46149658a50f04cc082928724f2498c63f8c292f115c7eaa088871cde2224076888311265574a4d971f028246440f68101021259248d594b1264a380cb308a8f1a9629ec9e695eb272e2fac5d692bf159648748da941b111e22446148f251d2e4fb45048bff2cda4cdc6af8d5d2a460cdcaaa903326664162a4dd55d272e592456591ab243a39bca5893251112380cb3091b52a822a3c6a59191110e29ec9e695eb28362fac5d692bf2756224c1b4888f24f2526c8888c7f06aa30a45048bff266e5694a918fed206659646d19217241a45b299bca7b2a822a3cb248e6f11122b84441933713e649f47b1516da3225504443889306d245b4aae9397111e39bc444909d062a353476c969aaabb2234aae9649235639bca5893251112380cb30914729d653445658d6924fa55045478893110e050453d93cd2b8a56c490e91b528360414943927924c631fc6148c91232242d474c9702aabb451ca759649159639bc93e9541151e222453d93cd2b8a380c99294d1175a56928a3c9f32a822a3c6a588872c922b2c8d5921d1cde52c499288891c0659848da8ae111064cdc449919127e6) (ReplayFast.packedGroup 4 0x3504791945f151a0b7c5048e0720f257548008acb255a5e3c8da8a7b2c36449c69e8d3b1d0a47fc63f943f1cca4d4cb928c912cf2424c5d693d52cc657acbbb536191225574ba488932676027c9b0864d278d35064498d412e955d26ba49397111d5d2690388912aba025c44997492f1a5d2c6a0813303b6221474291ff281e221c16f930700d24d8499d904f287e452c91f93c7093e561c9fe8fa91e864854a5a90e90a7235dc95796c51c961e82ba5d3fd240e5574448974b1126223c04b813303b64d84a07946322ea221c99d93c7265a4eb43f9911f110a361c9b8864d0c5e3e14a69852b20414dc6448955d240e5d2c449888f012e04cc0ed9361281e4cec9e3937128c645d49d68d87223e221c996888525a25c2c7e090e320414b4690388912aba025c0ed911f26e204cca07888729a64b44314921326215d2e903955d112230a444993ad23fe1fccba593f92f1a4894a078a8d110e4d8c7048b97159649f453d8f0d1e26025c09981db265a56e49fe8f57281e431c9ec8b0b1b613d5e7ab910d255a46dc9ad90b10d4a49849c08be918fe2ffcb4a91d52a9e5964b4e97370f6222143d98fbd292638826d8ca091dfd431ea0790c6ae972244aae809726c24cec94793c69c13481caae8891281e025c7049175110a48948ff93ad0266)) (q (ReplayFast.packedGroup 2 0x449e6149307111e2fa4ba59127251e2824a0790012f1e2c2c5658eff151a29ecb0d971d2b8a56c4b0b95f127d647fc63f90b117fe3b349c3923128365a549e8949d1a862eb4ad2528fa60e4a3c4475307aaba4c1c448955d012e2244aae8c29281e221cba5888526c25d24449933b051a4f1c7808e950ce6) (q (ReplayFast.packedGroup 1 0x25c893920727fa564cab193e322e5481e90388912aba22148938481260e223c9478a09281e04cc04b81db039e3a9c443932d111650cc8c0944f2639) (ReplayFast.packedGroup 0 0x88d2aba22448ff974b1d0a2214983888f27b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a004804000000020000000000004000000004004000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a004804000000020000000000004000000004004000820100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a004804000000020000000000004000000004004000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 74, 86, 122, 173, 206, 215, 218, 229, 231, 234] 0x4a004804000000020000000000004000000004004000820100040000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

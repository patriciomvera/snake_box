import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120890)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x12222408809)) (.fork (leaf 0x1a228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x1458da))) (.fork (.fork (leaf 0x105145) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba354668c5)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10716d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63cc758db)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf3de0258)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126645274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12a8a4)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11ee36270)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a2544681d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcd593242)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212423809) (leaf 0x129822)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1de1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdc5b1360)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1762744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x134838)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf7de825a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d80a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a64d276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12b8a6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb5563234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de39c578a7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x114621440)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfedf625e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcb58f240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e42c839) (leaf 0x14c691520))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe6dc638a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdb5af24a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf5de4258)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128649276)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x123816)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x108e0a264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee5d5254)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe05b9370)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf225c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13065927a)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x140850))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcf597242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x138840)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12681c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x110619430)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12e82c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x124818)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf1ddc256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x11b806)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x124e42274)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758730c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15222414809)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe65c5388)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xde19c27847)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf4de2258)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd259d338)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x10760740c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021f43d875) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xed5d3254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdfdb836e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744a81d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x15a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf03de)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc357f23c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d61bc35863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xce595242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x131832)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11be3026e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb2362)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10fe18268)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf8dea25a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x10d197) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10a60d418)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe2dbe37a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622bc568ab)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x114e22442)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x121812)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x107147) (leaf 0xe7dc8250)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdbdb035e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d8aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbd5732e4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12964b276)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10960b414)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe0dba372)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x113e2043e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f82e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13165b27a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x122894)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11de34270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12d653278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd7da8248)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1338b6)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12c828)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x125643484)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x106a0b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x128820)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x14620c11803)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc8589310)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1322240c809)) (.fork (leaf 0x1a22c448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe65c5250)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd95ab248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf45e1258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x126e46274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd1d9c244)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x101153) (leaf 0x107607262)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x104a07) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xecdd2254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f637270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf21d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2744a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13d8ca)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcdd94242)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdcdb224a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x102159) (leaf 0x1348b8)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5)) (.fork (leaf 0x13623c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf85e925a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c848)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd5da4246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb5d64234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x148689510))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x13625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe75c738c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12d82a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128e4a276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10960b264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748b1)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe0dba24c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x113e2026a)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x15a2744680d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x130e5a27a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x122814)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1388c0)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x108a0f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12689c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110e1a268)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12e8ac)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x124898)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf25dd256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb7d68236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125643274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x101177) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c124e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xcad8e240)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe6dc6250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac668cb)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12581a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10d613424)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd2d9e33a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1941a825)) (.fork (leaf 0x10e195) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1328b4)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeddd4254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfc5f13e0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xced96242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xba1540e815)) (.fork (leaf 0x13a2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x104151) (leaf 0x1318b2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10615d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x110619268)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf95eb25a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12be50278)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf15db256)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x121892)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe7dc838e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdc5b124a)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10e615428)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf75e725a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xbdd742e6)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x129e4c276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x141852))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd4da2246)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x109e0c264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12b826)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4d62234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1942a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12789e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc578a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfe5f525e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e84c)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd0d9a244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x151872))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a824)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e635270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021c428831) (leaf 0x145683286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdf5b724c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfb5ef25c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12de54278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x142854))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd85a9248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10c611266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12c8a8)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x125e44274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b869) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102145) (leaf 0x1288a0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x108121) (leaf 0x18620c21803)) (.fork (leaf 0x16228448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x120810)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 3 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2225fc5bd107512f63a182c88977237c332897d0cb912e630189750c090a2e17684ad075a0a2a25bc89d114623da259c3cd12860f3a14ac29511c912c63a586430a9e1452257c749059112b647182ed128a0ba2254c49910be127c47587dd106d0bb617688e2894f18fc47544a58742238a04cc09911be14c447344a3848e087a153c2a705420b12250c8e907920f4405683f305c1127646f88a90cb5126e0d1821e8927239c371876c891b23ac43f899310f5122e46d808d044e0322244c7e50fce0b22243c8a511d512163e387c911ed120e3bd8482852b0a543b184838efe0b8a240c0e501ce0b8223fc72f0e660b2223ec8df03b224a40ea447b812e237c45488e6852b23943af82950ec511e618e831b058911de15583b288eb0bcc17c82e088db356c6b543ab87562eca231c3ab1761117e1d58bae88bb0eac5d6432386462b22228c323158d113e1918ac4889b0c8c561444986462b021a9c3531575110e1a98ab888830d4c55b443f86a62ad2218c35315650d761ae8a9c885f0d7454d442b86ba2a6220cc35d152d10161ae8a948807002c54643998732290a1fec39914810fb61cc8a3e87bf0e6451e435986b2288a1bac37514250f0e1ba8a1086fb0df4502435186fa280a195c9f506560d444f343c18656278a145c8d70515026e46b809a84f309e436e88e8877f1cc447343b386f60da21d8c5990c15028e05182c4875f2f145e383ad8dca239a1d5cba700022ea21d3c8e3009a0bb403080dc8747237c12585a30cb900fe06c803f01bd0e7e3f487eb05910e5647082d300ba0b6a1b8ca1b143a0246291809111c90d7654882fd15250d4e55785a515610cd654f8925154105365658acd02990c8e55e8305157d0c8653f8a7d14b2247c52d400b801629bc53d400b873e0e8c1cc8a45072e28dc1ca8a2706ea28641b88323066a0d4c1ae8321001635a46b389a88017002c4db4321864227121aec35d139d0d4e1a989dc866b0cd44f64323864627f21b8c37114150e8e5238a56873f0e641cb835914d629b452c8a5b148e294c5218a351446286c48c8a1c86570cac4e882e713a50cae19589d4873328e417f8a3a872f0d641ca8a2486b30e5c1cc835906a20cac4fb89f913e227944f389e113aa07fc4e9439986fa281a1cbc37514290e561ca837d06e228221cac375142d0df64ff800314010dd650682eb141d0dc6191835913f50c8e19a832313d50cd61a9833513b50d4e1ae835313990d761ae83711ace35944d34371801626d21aec32113850d66191835113d10c8e19a832313b10cd61a9833513950d4e1a983591aca358c4d24359801626ca1a9c32113810d46191832b13ad0c8e19a832313910cd619a83511ac635844d14351801626c219ac321137d0cae19189c706560cd46af8d5d133d0cd600589ac86570c844dd432386460cac6b08d5f13410cae00589ae864726f4190c8d71371002e46989aa801300244ae800a863300244ad800a862f00244ac800a862b00244ab800a861300244a7800a800f002449e800a800b00144838006860b0014482800685ff001448180068007001448080068003000447f800285fb000447e800285d7000447d800285cf000447c800285c7236446a88f285c3235c46988f08593235446c88ee858b234c46b88ec8587233400542b39166002a157c86b00150a7e434800a853b219c005429b8f96002a14cc6f9000d0a5e37a8006852b1bc400342938dda001a148c6c500050a3e361800285131b0400142818b66001a13fc5b1000d09f62d7800684c716a400342618b4e001a12fc583000509762a4800684b7151400342598a86001a12ac541000d094e29d800684a314dc003424f8a1e000a11fc50b000508ee2848002847313f4003422f89ee001a107c4d500050836269800283ff133c00141fd800e133400241e7800e132c00241e5800e132400241cd800e131c00241c9800e131400241bb800e130c00241b98006130400041b3800612fc0004199800612ec0004197800612e40004185800612dc0004183896600220b8c4b10011056e257800882b312b40044155895200220a9c4a70011050e2528008827312240044137890e002209ac485001104ce2418008826311fc004412f88ba0022096c3af001104ae1d5800882530a7c002411b853a001208cc29b0009041614c800482070a5c0024101852a001207fc293000903f6148800481db098c00040d384c20002068c25f0001030612e8000817b096c00040b984b2000205bc253001102d609c8004816304dc00240af826a0012056c133000902ae0988004815304bc00240a7825a0012052c12b0009028e082800081430404000409f81620012041c0af000901ee056800480f302ac00240778152001203ac0a7000901ce052800480e3028c002406d81420012035c09f000901a603b800080cf01d4000406580e20002031c06d00090186035800480bf01a4002405d80ce001202dc0650009012e0318004808b0184002404380be001201fc05d000900ae02d8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x712295c14b06b9041e17e83b90216041a293c1dd021e14ac293450391d20fd428142658a6a23aa0eac8df023a07520a8c00104d60edc132412585fa0544092810689630bac25843a3848a0e8a315c22709350f3610b892d04350406474810102360f3226fc4df01c112ce25988e881670bfc05946298cc6237a30fc65f11bd185e33088de8c2b197446f433d867a2392308c0010d8d12ae3fb88e886330c6425540c98192236a2b4c56911b5181e3b288e48c0b1ddc47346018ec223922ffc00104c917f63b188e48bf71c7c47045f98e3a23821e4c3c911d117de17e810686770cec472433f867e23921a1c34311c90d061a088e480fb0bac03e40cd819a236a062c0c511b5031e06388da8197032c46d42d385a623822c4c2e700590b4616888e087a30f4447443c7878e23a2230c3cd11d10f2e1e588e8879f0f3c474413b860a04ea18ac31508c101be001806e84af0bf42c441d383a6237a003c00704ad075e0eb88de85b70b6c47042d985b223822f7c2d511c117b638a88e08bd71c5c47042ef85de238a2f4c2e511c5179e3b988e68bcb21ec47545e390fe23aa004c00911a1177e43b88ea8bbb1fcc4744515910223aa25ac87d11d510ae43c88ea87f70bac28a43f9801212d21f6c3f907f623d21bec42b07da2a1c1908a8914de29cc52f8a4706f90fb653783ec8bb3068c2ebc245044113f663584fd18d9174e47588a70c7e15222e4caff0c2e2c022e2c3bd05890ec630783b08b871e343c988f68b83217c2dfc837130e20ba2c1c58313e50fb61f68a7688e311c469745bb88e234b21b8c371143d15e62bc8a2c8b6f238401c806305a916d615188e28b671c6447045b1835615d2229c1c3124e071a222c453088a23d22d7c6d70ecd16b668588611a1916ae08980b503890bee60c82fb183515d6175831d0ae916a65a8867116a5169e635878118d9168647082d302020b522cfc47906fe0dba2cdc625033e0b8c00282e08b2b2e341258b8a8b272d7c5b08b5116a62d1449d8b3c8b23196c46f42d785ae23822c7c8e105b6242c16b458d911a221c47b458b86da25241b3454191c60a8c1d085408b0f23a413a846f079116163be877911ed1366474827107e60f32201c8db019a242c064439790fa1cc4472421d8296089410e435d8456085a1acc5a30c050d2e1a5878111c90d4e2e985d505910cd617384d88647173c2e582c8861730641858c1a80170cd42c2832306a60dd4556835d0016291c1ac8a4f08060c84531400b88060c841cb8a6714f2002c5474585829a2b5a19acaeb15d2161419a8ada8b0b0dd4554844308a210be0a68ad486eb10bc2c283ed14f20dd41cb8a688b0b2a2c1f68a6f14ed0fb61ba8a65148e0df61958a4a86eb0cac1ac8a5086570fb42c2858706ea0df42c1832a8b0f0dc451045858af228ba2c1c9ef00b227c22c0cb99000e2e6a2bfcbd3000a2f522bdc8e317c20ae45f143a5993e0e9465045398af614e44748d0310ae34022bdc8e11a0210f468145399a0210e4681447188e234ac29c8d2888e323a423888ea87fb352c18c8d4c8733354c0048d54872f0d6452a83990af20e5c519435987fa15ec1b883588af715e4518437194360dc446d808f143907460e888de83ef2d440fb8b528af328a404c8a2a8aef29f453f857d0aee0b8a2bac08500f915ce475887f11021d24260457185fe0b822b7c8eb112218d443f456b91d61cdc29a45678f761ed447b440199ca10046734563908620d22afc8e50aba26343b2455d8eba23922adc1a111e9152e0cf81728a9323ac43b898d10fd07660ec88de8a8f01ac03881c08a8b20c44bc88388a8714e4474454191c611d4170853f809a12b229ec8eb114a1f7443b453b8faa1f5c1644539912623aa29bc3a106d5069e0d281a7058914d644787cf110114ce44788e88a6315bc46d452b92360712293c1dd021e071a292c1a700f9148e474842907760f2228fc8e9076e0f2c28dc3f307ea0b8228bc7250e560b8a289c75f11c914463fa88e883ab07740eb40a583a20754052850f83be0b82286cce51016339a285c7910f2a0b8a284c7e3105d141e30f88f68a0b070448a81c4887310e442688e08a070444259450191d20fd408883cc89ff23a41fa8111079d016602c88e2895f1d2c25744719a5234ac238889711c913f63c4878505c513ee37f87e9106113c6237833c804f12f443b40258096009401384f101c113e63b888e689ef1f843ef82c885d30ba447144f5960a2c6a279cb5103c62d4a278c3a111c5097e3b388e4847708ec12f82c889df145c25844e79a2a0c5468b44e59272085a268cce519ce204440982e2804f009c012804b09a2137a271c6b701b9137e48e80dc89bb21ec4bf888081370dac4a6836680bb16f441a40278132134402e801d0032009c0128011001a026a26bcc3d18a1116e65583091959027669a84d68137027404d428d848e0372145c66511bd0276145809d08b60a3226dc73f0e8e0d9a18bc3171a7d135e18b8d3c899f133c47244d5843224dc10a427b84f61b6c47444d38b8e230c41b44c5898a237a268c3a111c5130e45684c2899f0cfc4a18340899b20d44ce883287ef33941fb8ce688e334a42388d2a862f34e418b8d3a8997168c3fd44c98c8e191416444c7891221da262c8a70987168c32d44bd8e8a12f2260c6430c82)) (q (ReplayFast.packedGroup 6 0x13523b2c8570ec916ce470884d0b651d9621c88e88ec309b43b0476389da16240a44761850e17fa1c6c7610f8a0e3447047618f8223923afc0330b110a4e14987fa8ebb02c417047598f9e17923abc30105c1183e30782e28ea7337c34c86df0ea333b467783f719aa336237ec6fd0dba238a38bc46b06310dc6046871686572d4433c8b5286430cac19083708e9f0ab415486fa8e9b0ff401e83508e97308c3a4cbf918191b0e09f86c2832b2bfc0ca8b008d870b8435580350d850976473825d11bd1c9e17382c48e3f1664400827f0c151bf638f86fd044e091410d47259992336238fc8eb11be238c38f82270dfa0f3410d85b90de6237c47388a907420d9c39382b506fe2394239888f11d20e1c1bc87dd10be20d438387248e4f1f7442f84c50b461fec38c852d0e4d1cae33d82e28e53021c28d47278dc20b8a392c8e908721c4a117c3590b4608ba390caff0c4a2c0238fc8eb0dea237c45488e68e3b2c9c597471b91be165c305827d05151c6646f85970c5209f43054717822a06fa387c7e90e1d1c565a8867b16a5142e635850b18d91c4e08a83ce84c3185c13085908e23212c418425984be0964289470f8d961842383c24104920fba37ec8e3035206ac0d883a106cd06c615b82b1058906be0d781b105891bee0d481ab05891be657f861d16011bde5da827b176d0e46649839119290fc65da8279176d097629685e704ba185a1f7c3f107dd1bd625a899d0bc91bce2d1885f06b208be117860a8de3091c06c46ef98c631e2376cbb504ee2eda35cc0550d711bae1bf83688dd320fc42488f68dcf14bc2c846e590be0d621a5c34b05c11b7e231845f062e1654217809d08a10fbe1f788f48cdb19b417146dd86da252c1b446db965e2d1236cc37f06d91b4e10a892b04351b3e46f85970cd618a2140c28104c618a211cc5eb047217ea364c8e50dae226428945b98ba20d722a1c69d0b7111ce23985428d8f091406c427784f209dc47246c591c210b401d82d28b7316e434946c382ee248c0be433589c20cd20a3c14705891b061dc83b705891afe084813d0bed1af62f7894105b11aee403880905c5024604888da8b8b0eec2e2458791d2045421b82750b0e25441e346b9805e05042c446b791c200cc35346b384da17fa355c19103260b82354c08d06791a9e4708275086e0b4a352c8eb111e1f4c215439187221efc47242bf857a0afc162429185120a443fd427984f21b6447046a383ea06f234fc8db019a245c0634631988a31822cdcc4518b5160e60f8c348b032fd4604443f97ea303a1e1c3c3087d15fe5ab8b6a8af72d5c5b8457996562d0229ccb2b168d10c62188b1a8a532b7c57b414d829a2bc2277cadf15e1139e224858316d91126224858116b11126224857f16851126224857b165911262188579163910c62028449160d10160a6843115e50536202814d15c100b6007800d05ce014c153802c88db18740cd859a85d70bac29484ee86570cac3184371865629cc1b8853915091016195840508da29d2238c4e708e118b6273862c88c7118c316469999c633ca348cce119e51a1e6718cf08cff3384678467d9982334a33bccc119a119d6647845a8ce731a463f467198ce31fa337cc6918f919a66338c7c8ccb30f46294663982a30aa330cc171855197e60b8c2c8cbb0ebc60043ab96ee0eaa32dcb79075519665a78b628caf2d3c5b2465396462cda326cb251671002e0058b128c93002c588463194e61012195c63106562932318ca4914c10e666a1839888a335041cc44439a86351a217cd411a8d0dd61ba8afa87830dd457c400b86ea002c57e437d87822b8a1bac631085e1144221837d06ea2aaa318c3c115cd18be1e08ae4873335141cc43179a6e0c5a238cd2708e118b669284708b77348c2dd45959a4216ea273ccff09cd118e67e84e688bf33e4231445d99ee117a22dcc9d08b9113e64d844e874b326422d83a51949116e22d8cb0875f2f0c1d7444d97821132220cbbf088110fe5dd843e87572e241d54419970e10621efcb8507bd0f0e5c083c28b072d542c0cb3f0aff2ca42bdcb190af32c0c224caef0863053456e440595060dc20a6c539029a11242188aa3150210120a6c14d159d14e6538846d949229721a8c9e106a10ff64ef8350873311b41cc83fd1aa10e661cc8d5888db11b429c83fd1a9d14e61cc8d5689cf139c68985391a11139e2738d1c88c7118c68885391a0d118e2738d1a88bf117c68785391a09117e2738d1888bb11741d28ca888bb116c65a444f889e0e94653444f88b632ca1d7c44f08ba0ebc5e8445d8afe2f7a227c57b17d91136226844f075e2f3a227c57f17b911362bd8bea8883110422683af179911362bf8bda888315ec5f4443f887e11041d78bca888315fc5ec443f8af62f9a1d5c3ab087e16545cb443f8b022e9220cc463083216545ca44198b022e8a1efc45f07be16545c943df8b022e821e1c45d078616545c843c38b022e7a1e0c3c1089e0df4553844087830534569437186e2113421f841915490dc60a68ad086a30f7c2bc837107860d441e0858289d713ac01e88da8adb32541c28c9287530ea447142d580962384073806101ee236c16a83850ad9141e3be87790a0e120a1cbc47308de0e5a252c7010e0e12941b340a5814a237a292c2eb012e149229ac225022a) (q (ReplayFast.packedGroup 6 0xdb22f5c70b0e120b222f3c8a50a290db6471886111be07ec42d43318dae210c2f543258142239c1988325035a0ea41b6872d11d6230429e454383f6237a299c895096913ae45484b48917223c475443b8d6218fc2a1434f91d61cc445287588143020c0508073091508fe645844e845310ec18c42238452088c47a40a1847e239c1a780a10e5a1c2c38488eb1152179c260852f06bd0286192808300e6027c03c834f06660cc411f80a111ce21fc47140a191ce06b447587311152179c297835f057202841b4435f91d62624385839f0bbd08fe11f81ad09d6239c1998079013e0d7c47581fb0e6206f43b881150a650d7e49b823e83f721f447540a1835a239c24f81fb040a21ec475887d037a23a439888a90bce02842ef86050a5e16c43f1839f075a037c173835f0d660b1211fc8e309d60c940418073013e01e41a78333066208fc43f88e691031f4c447851490ff01cc04183a10dba037c0fc88eb10a621f639888950c6a1dc22f3c8e70e6222a42f344eb810601cc24544e989d213ac169487b893e1a9443cc73111d521de37688758fba23aa3e1c29305c51bd617a82da8917237c43088e284f31bd4475423f8f8608fc46f886111c508fe47588e70e5a22a42f3823f10ea06b431a807d0382122c2a984c10002238c1d08279021a21ac162487591d622a44608549073e154c245486b80a6038229dc6e10de60b8a13cc8e90a761cb4460885b112a09e2434c227038509e631a82788f8721a43d587ad0f862382434c8e70e5a1e9c46088ea90cf0e841b94861848a0e8406f485b844a070a42cc3910ced10c626181d2880b101421884f5032a2bb2428c85111ce169c47240e381be2444071406b80d601c40e1440391b6021c201485798ea21563fb8c8707490a3602b828c90a701e404f81c280eb01d403d81c28c27008400c88df048a0292307c6130c1d1c36470870d05b60bd4471485198d60d3c63640f194fe03c453e484980ea2122427c50d19b221366628cc8909301ec0e0484782fa24340bd483f86f62392415c8df0a5a19ec30fc61712de187a3a0c14502920b12065c0cb11b51cf642f8323105d0ae615c88e2823304641704077837e01dc0e2450f91be2cec2d48b4516b505fe0c9817e89870774287449d8986237a1f6c8df0a5e190c24e40eb8e7a1d0416440e981d203ac1f684808b272d842c98b3b1689209e4528264904b0cac38a82e28bdf238416b893f0bdd205e20482e11022205a2dbc5a10b6e0b8240fc27b1999030e06180bf037d156628e82e28aaf15642ab82c88bbb045c2ee481d8c7e09e6454888284ef09dc13c88e08123013426f408f811e024240dc637112a220a40cc0370f31205e00182e283af1b8c30841d391be075c48e81d2901f0424406c233037d0c1e18388f490171c0425f4807806e0b82003c0e9000d17ee045833e80db037403680d8852f0dfc18f86dc847317ec11c829705c5067e45385de818f031403a80c683372bfc580819b033e0b82054c175015205da2b9c8eb114e15ca055c1bf0156070a3fcc8e104de0b6a3d1c271078d1dbe03d807503791d4e08a86df806619f60a48174898f23ac45384c68ceb11e4375465d91ca1dbc30045ad8cba16b43a9465d91d216b466f86990f461b7a317c5ad0dbd0e461c8867488bb16b422e43a587220e921fec3fd0c5d0f0e1f883c288830fc4220444d87e211321e0c3f10cb90df61fe83c086eb0ff41be435187fa0dd20a6c35107fa0532273c3fd06a2139a224c35107fa11245b5443187fa0d44218440587fa0d44202432187fa0d4419046538016194a326c00b0c99118e2d6846288e316b4238445f8b5a117a2b6c56d0cf919de2b68676889f0e44227445b8722324422d47f78ada32f213dc56d197d09e613c827b11c91fd62a68551073d1fce09385f68c5709143154413882610e426647e591d20b8428d827307951f860ba805b02f51f6e209876509991f660ae815f05891f5e2798b5e8fab014c16240cb8196242406447cb8c0226042fe47398e721cec16447c7914e1d6644787588f8b2d440fa8b528f87236c1138402879b127c46183cc8f830aa415682c486772394046846f06751ee6475863f1152177a3d9c22707991ebe0a2835c8f4b237c45385a30c51133e472837f099d11de24c84768f47143467647a1848a086a17bc7d31182145217ac2f505ee23d23cfc475050a0bba3cdc08d011e144a3ccc8db018e24540654797810e077c0e3437188de0dc23cacc0511c6309c614879185f630343a6cbef17f11bde6118c2505f62fbc2c0462d8b5a337c3a886990c5a117c18b8595013a1e42376c49f0a910abe26a849f0a910a7614e82af10011926421883880170ff4324800b15da0652005c3c1001515b665b87e319710ff654f811715410d462b683510e9a236c27683fc8adb23841fe804106a10fc61f888e50dda1bdc4704391992a324c3c9856d072223823c9c38d11b51e466a48398889705243b944218296112c21047898a2e12b23c2c5c915b51e060178429022a05d23bfc8a70fba220a149c29310011b9e46f86f30b461b9c191477380a61dca3bbc8c10fa6220a3bac8eb0e7e1dc23b9c02f0b111dc647588a90de91dbe4b2825e80930094024858882ab23a41e583c902aa0fba25fc84b097d1db641688270bbd1dae0ab8767848e) (ReplayFast.packedGroup 6 0x23ac4cd83bf09610486090813a896306b40d184b111bd266e08a89609293252420d8417044a085a4ccc73111cd25fe31a88a704f112c63b888e6808f1cc437184b0804b00940234965848223d22cac59501392586239888f07912526475897f0e62239a481c96112911cd64b28902880b258452384048b5b25942d6462d92ca18b2317c9650c5d160e39a85828ccb1cd433244d78e6a135a0a6ca470299139e523896109cd1126523896108910c86523832089eb258427a465392c2194a005c96100162c8c59c431792ca0c5a04ec9650139264e39a8c38931f2584590498d92c22c7a4c2c7351875260e2d2860a92ff25fc473411b85b60e5408d84c292ff23ac4618115082a10343ee88a50a2a099423983c8929f25fc470894f05b525fe3de84ed0ad11b263de86c8808f011c2c4494f871a253a37ac3a106cd19b634f86f48cd719ac336402d806600b2230c8ad10b501460198050826b0f2409a84608d8b23841c186c48bbb045c25589950bb925f65ae8b270af125e63f68977911e0234472497583da23d24b9c7dd0b8115ee2bd83de821700ec08545d38fba174a4b8c94705a1042e085896f886e05d24b6c10d11f125ae470843705a125a608a88f892cb239c69888af1a651cd66178965185e239c39a8c3092cb239418f8c308c9b2584590864c8b272d2c2c9496383ea07c41704961962a06b458b47d791be2cf45a487d692bf0e0c1b4492787a2249c230495d8986114a4adc08708a517be01c82f90bdd256624f851492af207c66e405d909601720a7c5cd0b81051e0a78146929b149c4a649538afe0f0a4a7c0410ad1253626182e10116071a4a4ca47033603c42024945835a25fc24f8943848a1b4a49ec115127924fe24c88ce927b08cc3cb493b87420daa308c3a106dd03ae16480eb0c2120fe3a3873f0e6220fc1b7493989860762496ca47125924de3968c108abb23943de85210ab91c4e47484290e2524d637f8705059124ce23a81eb05e924b653783209257023c0468600924b217c3e6883482f300e402181788fff1ffc4c28800923f045c08a85108ffb23a413884d9124e0f4234fc3770ff919f6017867c8aa7236c073869e866b154c19a491d87be2d6c5b7449b844a126a485c90b0bbd246e2d188049233091448bc1a3043d113611288e9022a14d43f0817b00ee02bc28d87a305c1049e093810687bf11341ef43c3889a0f0a20cc44d0831196e226865a875711341d5491591d211bc08a83c712a20f22488c6bd043d243e453885a921725ec28a44b391d20b1408584b2921311cc28a49078eca10f447044b391d21b0428d84b2920b0e2c472490399aa0fc466e85ad0d3233243178cc50a1a33b2028c0510b111a7e46d80350d3d240647588950e62179247fcc130f291bc602b86f091fb045411286fb010a06fa47dc8eb118e1cfc2ef471d91d2044c1fa83ce8b532d7c2c985a90e3923e623781be8fdb11cc44881be8e6f10e43f687e307911c6e39b88e48e33237c38d89670e310cce6728ce710260cca3abcc1918360c2c3ab48f38f42086c46f824b0b46182a14ac29511c923c600282e291df021c067481783ba07122acc08f0ad10a562ac82948ef723943bd881691db1aec37088028c27025430948dd83c2076c47a463b8ba2085c11241d391be077409081d28c7318e431d82c88a2f306428b8c1a91b3236c07284028eff18d43bf48d790be103441b48d591d61d1c2ef476191d61f4c460876091a71b443c58606889b2df411b8b7a86a311341a888d115e90d461a88b0c91a32bfc580893315d90cce672833319cd15462a883349013202447286bb0a3a0a52467c22502961762466c473111e0cfa465c499013523160468233037e22f649a81bc91731f4c47448b591b6089c06348b386f223d2458c8eb0f9e15b2451c8e300ae0e842f448a18a320fea059c2e10986022c035c07510a601ac0594221907225dc41741578932055c110489791c20dec13a839491272b6c04f8b091616065457684ee911308ac272c4e5043121fe2fe8325070b0e14470487d874206c404d487b844a1bec10b48658646180a249c8e70e86124a430c227042d216e2d1885f0ff51d1e3a388e6902f1b5432e47fd870223d23fbc227042d1f2e08983c68f8f071448d81c68ec31cdc32c434391ca0d0448d83428e1b1c2438584c08cb3223c2b646578cb2195c5a88b5316922cf449d8b3a8cef1c2c418456d91d610ac4be8514824b043409243918e021c3202dc8e908c205ec0ba805b0a3509ee1c8827a88b7116c13d444188b619da1efc3df08810df61be8b0c889b0d44587427b84f615b21f8c27b199d0e961d28c7119110ebe22683f1075e300a3acc44d17fd1cb62268bfc874b0e943fb444f991a113a22bc45711c50b9647188010ffa21941d682e48e1f06640c2870b0e7912fe42f87dd097d1af647581ad033d1ace11386fb04351aa6158831b0ec11816472846f0d510bde17b88ea8b731d6447545298f8e23aa258c6ff0e1d0db62e685b88667102c40b43258f962392050c6bd11c1027e1fe85288107146429784b080f3025406f4073810601cc05083a9064a01e410280de80f30c9405088e7066601e404f807301060ea4302836d11d61cc444a88a5118a1452302c1c303f2037a1b6c7dd11d50c96473833300f2027c0398083064a)))) (q (q (ReplayFast.packedGroup 6 0x1ffc11586d311e6092c14e827f0a0e0a244a4899f13c214b443988e90c2a0dc41ef44e1810e01c40de43df84aa0c9216fc49f13dd083608d88eb11ce2294470803b0706083447087dd11ce229442f88e307420a8c16f8907086e23a4447895906d623044418838841b237c122871703461b4a0bcc8e10b6a22e408c411b91d61f7447388a518aa2bb45b38cd50b4e2b6c1ba8351131e193442f8cf511b62964496889309de263459a86570756347c08d804710ca2c9c1128b2f0b262dcc20c83af04b629bc46f8b3b1206168c4f789ed0a1e1ffc14988e3180a127c6408b6f0a720f7c3ac8c110cbe1e544c286650cd205e40d681ab03520d3c43e88e9198a30fc42c8c4d18c631e411f8735103e215466e8c750d32317c3178c4919da264c672861d0b321024270417991be168c3ee88a5041a1b4c296824b0e3d046e56d837506a2263c4968893131a2cd44758c5516ce239c42f8bf10a622c9c597859316e61064396817911c21f74452885f02b6127c4ac82650dee11cc4748535086e04541e3812f0b6a046c46f85a30ffe1af4471417990522d9c56d837506a219344c7892d1126263459a865707562fc41e088e11a3e2bb427785a719ea237c53788e3180a240c1d082fb054630442878179013619846138b6f190230fc4c283df09ae31343a5866918c6264c29d471f8e3e2522432c7dd114a22544bf89010a2a251446f48298346250a29dcc79189208fc62f845b105114e611285d11232086446f824b0b46279c1f683228a6323ac47388a50fba22544bf89010a2a251446f44f5926a1b2c16444e1878625f42bb8448893713d429c43a3854614da12dc24504b6068c4a1425b8fba127c2e085d10935083646f88a50fba1fec46d87bd008e1b4c10b824b0746174426283ed10ca1c7c4d5853b09c2083428e825b0a6127be2e085cf138127b602387dd11821c04041873c93d722dc4458514936f18e4480471791c2127c13288e9086e16d408c46bd91c20a8c112849f12b2099435e847311d210dc08a89b70e2d26ae4f384c08fdf1fbc4d549e9920e10dc46b87cd11d1279e45686e30fbe216a4f2c2b90bd60dba4f1cc25132518963a085d6821708ac0a2810a828717343124137828604dc47a49b386f60dba3afc7c10ebd248e53f80f714f9192638088c10fa619221e8c8e907a2248c1e5457f81f226ca2b8c57f078513466728ce709a2102c204857093c3210c49249df8e82085a4eec24d01b1271e1f88cdc8aff174c2bf490394b22b6c4e384f5000a240a4edcbf111c2238c60282fb0b05276660689c293af091424d49d591d2045421a846b0791274e461885f0fa617342df496f807625ba4e8c2b70895273e18282e0935b1f8c4d683d481d3236c1fa80e90e511b7e21b86de939b2dcc20c411991c200ec49f406380c604624e5cb0913190b7e16f82d2932b20cc4ca882e9173241c21b88b9106d27261ea899a938f296446d8adb09ea101437c85768ff30bcc3fc44158df610521eac7e307aa15b423983c68cb323ac3e98658938b11b458049c39846264a4e0c8eb114e13042a442df85be0b424dfcb5b137d0c3618688dc937f30345b783df17f124864d38ce6905331d44144911838224840e1484789ea2cc239bc5bf0e6e20ca414c8550e691bb60d185348ba713d42bc45bb8ba623aa04ec5bb0139060609f822510be127c47587dd114e244437682650302190432188e9022a211c0bd88e1120e24d441c47c38af2254a167cc23132631220bac437059e05d2180cc190602306a289c88f0a250abe10f81ad055d0a2646f88eb0fba243c14488a70b4626fc2a486290b2220a4129822f0f8526fe2608643041e2192423c225027e211a4dec4b1000a20924becaff1602066c17f85f68a1f2cc42874753844a1d4a287cb3b0a1e2d144be49bb98be215a441c8a70e1a223c44149b996de0f7a03fc07f00f926de470803905f20b5a4dac8eb0fba2304453870d0a9126ce07d88f4921b24344704717878e01dc4d34589834611940f085348a132384336869f0e2d05e647588c10fba08943b0856d0d7a229c2c485a3121e23a423985490a6a20041d68115086e0f1c1e4870d016a102403b850908ea0b842e8817905d926c63e686488cdb2384151866c935f1d2c4c9490d85b6243416c49ad920e20e2273c4e707851f0e38f87c293571fc412f49a99002269e204840b05c11ca63cc88db006a1ca4065477f8532097a2c4c8950efd00c60188588934b089c2ec47ab8f561c043d349a38e0a13224d0c2fb17dd206e3ee88c3114a206a2c1c5810b051b2e36581d6933f237c24e852d129322b429d885a927f23841c182d2924f266c474489b812a0b823d6c89b0a291bde0d186bd11bd085612282148b3b221413c411b83c2076c470869f0235095e320859d04ad13a627485688dd3249c474463d8c7a1bda2ccc59910261ffa312c8c90d621a4a20dc6af0d6a1ba220bcaed0c491036475840d0e62239a206c40d11d223ac3d6841708362284447877111cd22860d6863f044a085a1cec39d06ee0daa3d6c93f11bd1d2e60288e311c22fc417d874a8def14bc4504625829a1892364c38d0f5a0daa290c5210d91189627a87850809187660288e317f6303437b45138dae144a2fbc61d0c4a0b8a258cb5112c62d4a20ac1090bed10364a4840d082a) (q (ReplayFast.packedGroup 6 0x103422b815b11b605c447388df081a04d4454827908e60f6c1e8405b91be239c08d88e1086e23a432c88c3111e1dc40d6840d19ea016c13d88e282e306b43218641126a1334332849f06d9056e47388df1152046c483840d08ae056c31f85cd11860f4c2ef88330e0a0e7a0adc8e711be103408d890708ae05c424f815b11be22a443b41718236237c2068225120e115c0b881ad0c86190449a84cd0ba2085a0b8c8e711be103409a88a904f211cc1ed83d082b7190c32089350cc904d646f822508ae1f4c32c888f13a6127c3b881ad0c86190407485d1042d046e1f0811a825f1b1414a411b91d604bc46f88e705261dc431f840d0236237c45487710c7e1f4c4ac82250c82190c0d6845701d2174410b411b8236238a097c3db0dd1041e4718c0505f62762074c9350ac5020e23c861c80ff120c311858480131f2445586b50011016e46f86bd0ec223a447388eb1182089408a80e906ca0d6c1b1808311c210dc3a983d50dd21aa41ca83d707b21dd428d85ff035a01fc02d40e991be1d8447488e7022a115c4758699118203a446f86bd0ec223a4473811511d6230422b8701020e237c35e88e713da23aa083c9ad08ae23ac34c8701118222a447489d5020e241c26686650ba2190c26a839702e21c0c1e8410793aa23a408a822511d6230437486a90eea06b410d81710e0503a6470843707aa1ba409a86a9025e1dd40d688e1086e089410d824102e21424471405b8e82016a041c76111d2045447588c108ae1c04074870106c60d841b2876111d2045422b88eb044a230445480830cca10e41ea86e90d520f5c1ec877512b217fc0d6839f102a0b9c19a805900b608241d3806d0a3503a64d6870108ae23ac248835b02b6230445488e9020e241c3328643072e03a41e8410789220d6c0ad88e901d21ba202dc8e9022a016c083807f05891c0e46d870706f203a2362c6d10cb91af647388df12aa23ac24c814b11421af43b088de8d7b23a4214899b0ee91aa64e488e88d33231c31f88a90f7212d43f18473111e23a44cd8115085210dc47085cd0e021cda332c839099a173c1cf4293911e249a140c80105260a0417146618df6218232dc2250df6085a07bca6f01ed0e66412800309610c5e18b83988c9b1c0446488328473096411c825e889f31d4227424384860a0a30dc7591821186663b844e8517259c14540f79676237c5938aed15b6296449684ef11b6240c2bc80f6862330144718bfb062230345f782fb1385114605482e08557238415586c4885f168c149432b885e11420a0c6190c3623da07bc95306561f140a08a7f14fa15dc07b8005096118f661385928c5f31542cd461d86f60da22fbc09700f916e601d8383018916b65f783108a9b319463c419d95fe06745804311887e278c6028580861b2374188830c814b24cc0f482f4812b0254052450f83ca06ec14a43d38a9a18f2190cb5116a607dc4ba414195b6254c0a0871504ff271457f426591521dda0c0caff0bee2c0208dc04711ce0f841ed88eb114a1f740c081ad11d6011c1f088e7114a238408d8cf50b7209944a1827b87c20f6c47588a511c216e41328d1f0546320456d837508aa2bb457a85a705f62fc45b383510016237c59d81fb164e2ccc32b8b4908861b4c53783a3073a0904190838306f60e0462a844509de30fc0fb857b12062d7c2878579139a26e44a9872d17f210fc33088ff1386135c2c98c4904fe19a462f8c7918ea08fc42a827b07e216b46648cc3086e119408a83d284cb23ac3ee849f12b227a413289268b730f6c1f085b9093e208447588a50c3a06b40c0461d8ba2089410b45b987b60f8447588a50fba18720c0c5b90302179230ec265030214522f7c015001a23f22f6c8e50f6a234a092c3b9035204921d7c65b075d0eae1d583ae8783196c1e0444387560f0218bc317088510be18b842e8bbb261433245ab930a313a2c9c98518990df61be898e86a30d444c7441996ea10622bdcb0b131915d64db88ea8a27144c472456b92fe23aa29dc5ef11c114e624c88ce8a43148447245258bba23a219ac703066913de48388d682f30edc354411b91ce011c1f083db11d622943ee88c10a2a15ac0c0402d829200b2023c8e710be046c023817889eb13dc27a404791d61f74023409181ce0242270c081037d0f0e456871e808f23ac4618047078614f2224c4e110f90f0e32383530b7d0146156805081270214292407f812601fa0a0c449078501460a080508a63248467245118d6218cc34941798236217c2e6851111d6230c0bc45118236173447088e710be23ac45288c30fba206c45c82650a92145441788e908e60ae408a83c711c61a2c08a81ad11b6238434082250b5606fc03b8475011e253c16b450796b615ea270c0970ae90c3618684c287bf315462f42df91d2210c36b8510853b17e44c385ec830311cc1e8411b823604fc0c082430507089448b418191be046c09f81810ecd09fe62a8c6284b703fc176420d91c611d4170828305d9046e473885f11d6046c106825b04fd0a261bf84790db909fe023822b0fba229446f85a3121e1ffc1d688e313a20e8416f81fb13de230429c827f035a06ac0d486fb069e17940d888e908e60d9c08a80ed079616642058409133e120412580df074e1384170427f8fba237c02389ef117607ec45289eb0b46) (ReplayFast.packedGroup 6 0x195430148f7811a24240e1465d8e8e1cfc3c1425f91ca097c1c2865c91e706c430848f1856a0a8c47088ed9186235e3ee814e91a7052c450853911bd056e1c3815a918f23ac46186a890ab2d245af4845924626f240dc70109411176421845c8f87105c3e14795808e17a2356caff1602188431388f68d271ab434944e7964e13cc273467388e625dc19e466b90be246a238c84509a5103e207890706310a9615c82a5132911763bb8907118e2382083c81b11d5027660287591822197c3ca84d70b26318c33988590cfe31e411f881f19ba33b422f84710656027422e8ce919b2332442a8c75020e317a309c61311bd199e46188ea87b7230c1ed42e385c619ac2968666918f25c446348cf86f61fe420646bf82461afa054c2f30151231e483877705a522f649a80a29173238c60287570cc51a6647586450d3122be47586470d45041e5fc8106915709bc48647198e3223aa083c10718910c4e1898c6c913b0bcc17c80b2902f044c40b481d91c60a8c40e4893822a25ba443c887113a09e23f9c5cd0c53217c4174591920e109c41b455991c20e2c01d86a6897f24d425f42d98ab206fa0bfc03902fd05de47587dd0bcd043608687f2815309bc16c403391c200cc05485b702ed094e31482530b21220e37d87f691030b9c37d47df8e620a5c472462d8fbe18b243fc2b90e0214dc47148778496091c37948678b7a0c663ee885f106d08b611683188f7f052444447198fa61efa27ec4fd00060d2a10cc24b0d620862117c8df093a14b445685a30e3208bc17186bb0dc22012432c8df115a09ea430c097007d1efe448842a81130dfc04445038a061efa32ec6010cba023c062479f8f3e0b821d8c85f076121463a0835c909b06b42ef481b914a179c4bd85de8fc3089c37d821e8c5f21543178c768fa317fc497862a8adf23ac3e9856e8f7f23a4170851b0fc1022646d848101120b82020c04111c10dc611983708093012416247978346089c3cb45fb88de17ea38ec8e90e3a250418841438c7e050a399c8af11cd1cbe43f827705a502a601980a883cb23940dd81e509061cc430046cb89e61c5446f4397872e23aa206c6cd0f7d0df61be8aff06a20dd456d8931160104be47287bd025d0c0618088e2836706cc20642658e7e09922a8c1850aa1075e3e881d686230c4447445b98b72236a287c1e70a1d1ae621688b88c5b1cbc36545e38e62206a215c8eb0bc62644215461f8c3e237a26ec4dd11d50a8615c862c82a30a840a8428b91be0a2c314467b856e1ae21cac67b07290f4e39983d286970d2c63546b791c20dec35b45e78bce23aa013c199037223ac45280269067007400c819a8f53008c00f819a8b1b1e9c3d4858c8ebb11cc4488977101d05ee1e7875d02f5034e42585bd0999028e3e984a08053034c01480a2904b0bbc02285e883a7238401c8824812b074c2c288df012a1502263c8eb0982131a3c3c78711c9209e3e785e68d531aa4475482585f20282410c30509f9207623a881591c60bb448982ee901b23a423788e904da148a405c2b50c211ffe472808d0c0a0cf447487d30e6d1f8613983d08faf07740c8813a8f93045423788bd12d10d2e6368851069507360f381cd10be23b23dfc2250a7602ca3aec7e10eb91e4e47282750c091e1e134833c8f0712643c144218742015c03643b5876a126415a84208f070ad437a45fb811607021a6c8e508ce0d342fd45518e0a0d4c2a84157844e055a3c0c26d079518461bf86108eef210c01d88e08ec324e446f44eb91d6231c39f84eb132e1ee2316c3ad0bd10a1e68f83f10aba21343164151850e05423a9c475014a1d2e04589108e23171c388473788e6178a366c1a3044a149a250c8430a890c4e3c1878711ed075e36681d6861f217c3ee880a861b23a417082710941032e0ee81df061a0c3c18982e081130224065423184620712291c8e9022a148a2d4cb2f0fae2d2c2d4473585721c0404d434584ea0d121c2c7bf0709048628d82e10986048221cc439109605ea38fc37f10cd1bc61d086f08e2f025c4ee47038102063a362c8e9076a146c38944bf918612fa1c4c3890f251af608a823502e5067e475863f033d1aa631f85de8d4723ac460873f0a791a6647588a511f5199611987808c47124424b88f48c3b09140d786d28bff089c0d187a0884310a421045858032006c00e854089eb1f644d2431182260fd41e5430b87de01aa0c7c115101902c623f84f4814f02c4053818e81fb0ba407e85e8860f021c351430389ae19a2052c2f305f202920f6cb5116a607dc25881ed06060c1a052c1ef01490c064e1831106020c2c25889528ac70eb4451406b898601ac17044eb91d618fc275453391d618dc299455d91d61cc44134509910223aa0f9c0ad037907be0f981ef05c104ce09881330275047e08f818e88af021c066406b810e01aa206c48903ad0fbe0ee81130a090f6e3e9881c87b31cc447343d7918623aa1eacb5b08310e5633c88f112c5055e37d815686cb0ae426643619316157219acc270bb90a563ee828084f7237c2d1822f0b2209ec3144047808e23ac39888e68503237c45385a3098a1e94117827b84a60a02104c7150f8a09fa0b8c75705fe145a0adc37907dd04d649684ee8237092c369405b914e21da023c05b081a011a02dc8eb00b60f8446f811b120e))) (q (ReplayFast.packedGroup 6 0x100c40345178b0618c222fccf508bd0d1628b859a80e701cc1a2430d91d210dc186435391ce0d4c47586370d4525fe27e897e823f1aac08f82e093171f8c3dc49778cde1534220897692eb118c4ba46878d0e0c5a4b3c66f0a9a25ba4aac69112cd19c666483f10ce21d442318954930f0fec19549858d22207c1fb8cd492ff215c22f8cc90ea125ee664867092ef19fc11f846312ae25d618b8ced0d0d25be42c823f0cfe255c4b3c46319da2556195868788be0fea1d2cc7507490fc61f88686908f0fc466f481f903e1a1a338c81f19bd195e6328c7a8b2b318c33845798af2195a005c00b0cad118e68f846287f7347c2ca42c9811e0fea075c0eb05910a1614288de882b003c20a475f801a1d7a03fc77900fd04de09b88ea90172554475451392ce23aa132c63504c9123e28988e4871f123c1c743cb879623a2086c3b9021919e642388e286a723ac461863711ce178c45287dd0a7a009c47288d50e8a0dfc1a988e30742202c33c885f105d24fe139819a9157217c2e6883685bb10dc16e4469854626ca212c8e106f622aa06cc2b1056e03621c7c42508d20e3c11645ab97f20f9a217c85f085d0f9e1f385aa8113008400f80190112236a2beca7f0afa29f2497c2a9125d240e23a890305c124be01d843704d624fa024c1b1009114462e685108a2f06ec2c141c9804600842ee41bb8376072428b41fd83ce07f428b492d8032006c2ee490597de16b421f85aa8ab3238401d838b04ea15644a3896a8e2f1aec335449391d62294480423d847a312206cc717058901a61d080690361020e00b80150f82020a034c06901b10a6e47386e30536124a44bc8e109be225a132c89104c9211e30d859288632fe4218449b908e126a182c3050bb913fe15a84fe8e231fd4388479189da23aa218c931086117862f084d289bf0a8c471441d8fc6174420e882e8087010c02f84de805700ac02584de828f0b140a386648ecb1d9421485448ae3237c59e84f30ae1164e31e87910b25115e279891c85bb09d416e40e591b6039422b4331926a0cc2481c193009e01ba44dcbf91259180e02c86028c0b181447244cb8a5a187a14dc29b09f107ce45384ca815302a447040b5816a07ca2dcc5b911b51d8620285d301e209fa3abc21f125e086a3a5c8df11361d82289c7bd0a25145e28b88e105f6238a2eec75711c5163e1f385dc806f23841708475006d027e04f890315b500de1c180368af7077c3a544318b260f9e6028c0c81230e8404843e391c20bcc2c742d791c20bcc13882d6850b0a141f383e3086108de11b82330ad113fe15c82a3120913b646185ba808313b4020409f813e272c2bd88d109dd0c3627f830c806f00dc05049678e8e179c47348678932219a09bc8a7026d258e24d891d121613cc44c460586fe18124aac4bd020d253e15c870106dd219e425849f10cd251609f8242918b11bc462460380ae180a03fc77d028201fa4a0c9cd0cc5226659d85d28ca70e8447143cb879e25041e5452191be2cf42798b4507a90d8647286d711320d8429043ab8ca60eaa2c9cc290b2516ae61485aa8bbb30a42ee4759984e16aa32fc7590cbd24c63ac8c128e5b1cb432f492d8e5a304a20ccb5d0831242e5ae89b886fb0df4599400b86fa002a1a8c351166515e61a8800a880b10142bc409f925a027a1fec92d07f91e7e3cf88e2867b0cf447541278e82049a1f5c00d07d523e638088f891a70ad4498459d8b3a23aa413c49911a519ce41388ea8167007c05941a5911e19ca086c1a502191fe63fc88e088e31f4c23847df8e7e1f7a0d9c94511d506660cc81b29213242c47546bf834a1afa426c7e3109918b637f862c8aa306642a843ab8cae0eaa47fc22b12110eae47f83aa89b31f8c3e984d89293237c59e84f310a9163e138858e928b230c3ee819e92731204067493388e61372490c7dd0e1d16e611585b881270c74049471787421c5a482c71111c11c5e02b871691f30ae430888e2853b0a74470480f811a203a12ac0b50a09094612882550c2d1e06349817a8d2b1e044744693820a0f22228c0210032089c26180870346114a0d9c1b9097a06ca216c26f085a1142319c6330d2a1a4a3c9c1ad03461dc446f4581811a23e2022c04500c2137a1d9c74711d50e4e009800d08f20eca11ec9e3180a1602114c393047a08a23c3c8e507161e4a14ac85f052913c64828786835f09ac1e4408591ca02142784127835e049c162434189321fda19ec8a9026f13042ef412d867a0d0409681368cf30ae43ce836e8bef19e40f188de861f230418743eb835e17da0e8c3eb03a10f861f089208cc73014471865f0cc62684396493185720a8c25088e0924f07740ef81d304e20b82490c3e90bd11f860c587e0923704fc3b343318662238230ec7bf0c39055e1238156922f11cc055489f87060a8c49d45fd91ca157c2fe82770525128e09f84a28b3b227c2ce491389321daa488c7dd0ded23be07288ee9213052c272490395da172432a48ff8b5227320ebc6ff03ad23f611289de9077223c44988e88167006401080b2882f105c2bc48218fc61ccc26e432f8b9a217c41d432d865e0cb40df44118572241c208854481d71b8c075434b90420d2a189c31318d5197e32f8c05182113be49684ee91f703c449189cf0aed232646487f28cab2bd44e546518ca2) (q (ReplayFast.packedGroup 6 0x33d4104861b0e2a073c1778bef17f2303453780f701e224140e988e7013a00fc4718cf50fba217c1c9819f16ce082460283fd164e0d4404f85a9139a186c1d586630e2a073c23083ad05de2fbc11288e9022a320445485a31002169c0b88c3f08de17bc43e866903520cb20b8ccc511c60ff45938351013e0eac2d489cd0cc63014104861b0e2a19e4337885917f2303442f8cd51676239c67a88e914de03dc0788c4912ce1534672823f0b32102c4ab81710a2e25520e9cc4103a50bbe1d083a305520a8c16582c711ca011c17741cf9902335466288e911c22fc44d782a917f20f9c4728c3f0b4e3124337854d12ce216411f8ce512ae16644aa8c5518bd02ce27b879e807f239c04e83890726236c47182450e7e23040d188e9022a089401f88e9022a1cfc46088a9086e0f4c26c85851052130c31f83970dd900fe47083a1071a239423786cd01661f1c0e78829131600fc3f243d3918e20a21e6c58711ca23043ee89210ae50e4e39f88c113ce1f74490833c871302741c488e2871b1cc40d188a91052230c31f88c707a60e5c1cf85350aa2073c02c86c683a731240e94389833e20a216cc8c308761fd4463409d964e2cf446f84f3013e2cbc5a2809d123a068c4718b6711ce23a41c688df164e027c5978b3d168a13cc04e891d16ce239c3b08b27013e2cbc59e8b4511be13cc04e891d16ce230c2e6897311ce1cc446f8b27013e2cbc59e8b4509e6027448e81a311c62d9c28388e911c20a8c1c98537044a0e2408a88db0d3a230c3ee88a510be14f42f089330d160b621c9c8e311c20a8c39888df03462cf45938aed15b60454112843709de1e142e98aff10661c8437c84830a6e17641c4816305ae066c4ae80770c26023c23988210bf90e36472846f0bde189400b876108910c165768adb09de0fc20e9cc81198a23a466a87dd10be0f346728ce70b32102c27e866f10b2074c62a8c5e85bb00e416e43018cde215c42c839283a7195c11f8cc511d233540e983cc813b027446f882883fb236c13a837b0eb613a20e9cce512ae16644aa409d91be23a447181d303fa239c3b081d3013a230c2de8b27013e2cbc1fe83510b5214842bc83af0cbe25cc1c641fd91ca05e404986c281e32c9c52c88db13860c040fe84170aee03c4182438d91c22fc42c38c3f09ae10c44708587187e320447483f719ea26bc3a641d391d2230c04e85bd11be238c3ee885f12e60c64110890705721f244718b27013e2cbc1fe83510b5214842bc83af0cbe02742de88c312e62fc45fc89310e2a217c3ee822105720c6448388e70ec232042f088a519aa23a408a88db0d3a237c67a8cc50b4e1cc42a48933035a1a2c4d783e7044a1d7c0df8077187e023c62485690d560e340e985308f931d7c47247c591be09140d1801f0042184c494874a8ec323043ee88af0fe61a642f5409d813a20a446f409d813a230449088e70fba1fcc38484c90d45027646f8829164e027c59783fd06a216a42908579075e197c2e688c3013a1f1447483f71902161c4728c3f09ae1d823e2c97311c11e1608a87c9065a0cdc36e47619186173467a897317e210c44d7874d9892156204ec8c30b9a23a41fe8b2706a2027c2d48579165e14841d788df11ce238c66a88f112e60c644838c550ebe239411281a317e2238445287dd190223a408a8cf5198a169c398874d126630fc03b809d0a6200e41d0804302e51d7e0d188e108de233a0d7c8e903561bec36081ae8e9b068c23782250f92103419b87f8895f230449089730e9a172c257474d844a230433889730ba2085a2b9c85f11d210dc2b989b508e620bc2e8844c8b0f23a423785868c9b173441e885d0c990826593809f165e2bb456d84ef04111c5619a858f05f61d32361c1a30c49067e46187dd11e2067c3a386f48cd311bc2f786f510fa0ac40d488fc87e3174c3c283f08afb2c9c52c809f165e2cec5a28aed0cd2236a20ccb2714b2027c5978b4507fa0d442d488db07aa10642be84168c4b089431246ab87ae25da33dc49902be13521c9ccc9072519a633482088ce323044884669829a24742bec57d108904be241812e8197238423782750dda032c486458b89821dc22acccc511d2239c62a85a70cd21bbc62f8859047e215c3384439873e0cf21f8ca5911b60fc42e9440587aa1f141ea84190e2a09fc2e943f18df210143b081e70aed0e4e42383f112e90d2e1bd839306d20c6c47e42a986961d3c15486d311fa16c418e80d50b150d2e1bd836b07260da418d88fd0df61d040d4875f01ae13521a2c34506950216472831d01091086461853c84f7237c45387dd0432177c262827b049e0c8a1e6cc550b2a317c32b896e84132cec5a288df123a08244b1409f87fa027a1a9c8eb11522402121c32312e504461a98111027e090a088c8e311d6237c31a88e70842238c1f288df11d6239c0fd88e5114e1f741e6863511aa0dfc08882730ffd044609f822b11d6238c46f88e703f623942ac88a70fba0f3448487df10ce126431a88d50d861aac088843911f2217c41c442191d2224438c856b093e1f7a1e6c8e311ce201c33d88df03f62394475822b093e0f340d4828887cb091c21041d187ca07424bfc41105a12556348895508c63394673832b081625fc1fd480791d61cfc46087dd020d1a1e23186868f330fec18b44038f32) (ReplayFast.packedGroup 6 0x229467a88e302e2238417d8bf107fa2c9c1a8809f0b522cbc01288e916ce127c4e682a3092e12441d0883f0a2a1bdc239806f11be2cf42798245168a24745fc89310196169c06f8535086e1d7c2c4828303b630fc20e863d013a32041ad8927072102765f883fd03f20d4404f85a9078227343968b2f168a24745fc89310b1e29bc04e416984e2130a06fc8e302e21f74012849f092e12441d088e1054620fc37b88a50a2a11cc03788df019609144748535022a10dc0168283079e25840a2810504d60b1443084c28197238415188e911ca0dec065406f91c60e840b888e1054620fc45280530fba009424f851508e61bdc2ef8bf107fa2c9c0fc8351013e16a41e08b67139a1cb442f8cf514de0bec47486430b460e4c42d89e7064605a439e8801190230141d688370b22083c49b829f05860d6432883350496192c35786b5167601bc1d38b530626027461f8275022a037a04eccc50cde216452c809f165e2d1448e89af19aa236c6248977039e339467389db0b32204404e41f986a215e20b4c48902d2131a029c499004901161d083b90d8206c40298045050a17a2022c0450a7d07ce62f86ef03e507de17c82dc839f3314474854d0c6208fc42b895719921a443a88686833311bc0bc819882e305c447541998bde1d020b8c8e70fba00940b88245039e127c0cc41f58ba217344eb419992e6053c2e8828282e300940e7849f11be05c439889730a7a18b42e784c082e300940e7849f02e21d143a1824282e3237c0d9817111be00940e7849f11d225cc29e87dd0b9e172c32189350eca06620f9c44f06010666012849f11d2239423785ef122a09dc136874113ae237c0cc8438812b22a416c406f91be29bc59d8419180a24dc04a806e83db1514382833c839f1264012417191d600940b8849f12e608943ee814f0ba2246446f80f111cd05c624c802481e325cc2e585cf097a279c29e86430485037e47483c7134e151c424807703f2037a037c0f10b550096471802500de23a41da40f7856a03ba04ac57d11bd01be475806f012a009446f88a70296089442f87dd1142230442d85df051e09ea037c8e3004a0ad403780ef8742026a04ac0250a7101e60d180930fb20852037c0f711d5010e46f80950b0a1ccc49489330e3a1d2a015c8e119ca339c2008407081601e41998475134e1474026802b00860b540374079848a01e4077822300e903c65fc80f082d31b8c0f94143924615dc002874a81e3301460680f081ef009447488e3076a239c45288e50e6200940a184ed0296089407b8217035a1db410c82948287009446f814b044a176207bc1a3048a0872069c8850f59009601288ea813b15dc3e14025813a239c07b802511821f7442f86a30e1a088201fc8c10fba217c4da882e804b239c07b80d3007e236c04e88e302d2009404e80f711ce236c0b484af0e7e230431f8555028619342ce81710f55009647288e908de17bc2c388c10e020e843d88225022a1cfc45481790e82228410c87750bbe1f8c0e782b303da21ec17382b700a61d8c1cf80250a9e0bac29782c904c206f43c481f50b66140a0f6c7010f621cfc4608555028619340b887a6839f1f8c3a088a90516185c2d2852f082a1c9c1cf41718d2e1a842424169813a03dc06988e111ce23a408a873f086e238c0168175079903de07b88e30742236c04e80d311d2073c53780f711c6239c04e88db164e027c01f8b3b01a622a439882d911d205c461f83fd06a22d9c1d585a9139a30140b48bef0cc6135c64083f719ea15f433c8bf9181a03c46248558839f23942c3809b039e238415c81d391861c4421d41af8c7a164c0e4892d096224720b4c8e311d2236c04e80d302e230fc1fe8b2706a2027c47388a901ee1cc416c8b67075616a44e68b2f007e2cec5a28169044a04542de83a107460a8c16682c7005a12b40ba80590436092c372416996ce1cc411288e9022a32041fb88e117e20e8c151839d086e00b4396838109ae05d410d8217048209240b38169035e1c1c16b891d03ee0c840f6819e835f2fc467a84310ab226bc624419f888a0c520bac79308e606ba0b8c225022a0e84237809b0bde05e415b81b10df625b419683370db903de04e88e30742034c474819f039e239404e85a311c6067c61f8b2707fa0d4404f85a9165e00fc59d8b4515da2b6c277840516ce082447380d302e205d45f784310af20ebc32f84d717f2320447483f719ea03dc2d68c490ab1073e237809b0bde05e415b86fb11f905d6398885f044a23a408a83a305460e7416582cd058e00b40ba8381008e17440e983a1076e0fa437d82f1039e086a0e9c2930dd21e4c383821a839f092c3014171964e0ff41a8809f0b522cbc01f8b3b168a02745768adb09de10142bc83af11c6067c5b382090cbe320447480d307ee33d44708bf105f60aa45fc88e5187e24c42c784310ab231244e180f7087d034e04e88e70fba217c4f3803f11c60e4c0cf83a102e216f40e780d305721c1425284db0982162c43284730496135447481150da605240b586fb017a03b41e441cf91c6238417d83fd164e0d4404f809d11ce0e4c0cf8b6707561f742d489cd0cc630145f88937066a217c01f8cf5039e29bc2be417187fa2c9c1a8809f11c602744738393033e2d9c1d587dd0b5227343318461075a301442f803f1676))))) (q (q (q (ReplayFast.packedGroup 6 0x237c47388a900e6127c2b7407391d623a43e988e311d6239c46f8635115223a444885e50e8a1d0c46d88e106c203dc07782b910860c8c492406f8f9a22aa036c5d50e0a20c2034c6310c5d01961ef865680c3043c3eb405f889e0d1430c40538bee1caa027c2250bad012609788e480870dec23c836e804723a421983c9079e04141ff82e0800723ac01180030092010c4748115027e10dc112817f11c6091c01688e70e6205d4032821e809711e4234404991d6008c4718049009e23a4001812511c2236c12383a1051a018402f804b095a0ae415a80d900d2237c08a805303a60072024c8eb004604fc473802311d201240018065844a045447188c3024a115437883e500ae0e84123811f01fa03640d8806911be11ec032863f072e06fa024c02311d2000c092824711c60e8402b806d08aa007408f806901f9010e01188e3008623a4472800302f211bc09281990bde0122033c2b50932026a029c225027e05f2021c023048e2394011800311c60e8402b88e907ca049423788e308aa06642f7811f036203f2020c70d06bd00fe32089348073076c1184003800623aa00ec2250945000e47388e30742010c151806700e6230c3ee8023007e237c126805711d2229403788e50e6224cc0458115086e01040428003003600740c982f9007220741748903075a217c22c844701e603d440187fb0b4a098c24184f9013207640f088dd0d3e1af402980a0810b23a421b811511c60e8415188df049a015c042819103ba04740ea8817027604cc118885f046a269c40183ad0ac60bb422c82f4810b23a417080850f45022e0d6853c80df00fc46f804306f623a447183a10546008c02b81f700dd0216471847505c203fc40a4073804600fc46f894480df08944748437022a068c471827508de1b344a683c7113a096a033c03f11be14e2021c043118600fc47088df0a72235a029c7dd1096217c2694043807e237c0118944807f238c1d0803f0086238c46188e709da239431f87dd114e23543518468808b0e84234404391c200fc46188d70366238c32e88e68083151c42480da807f229c4718023048e089409f80450fba010c474802311c601143ee8115086e04fc112817f005a091c45380571182128c02083a1035606a437d806d054e09ac106803f078d010e1d0891b043e0abc24f81ad0085011601188e11236244c24f80f111cd010e46a846911c90106239846f0e3615b201fc40b0b460b92011c02311d500ae39885e6804b1fe40d1840c8047239c01f802b02e22384011858711ca1cc40b888e1004a0f5c020847302ed010647484370422084c2264023805605c44718025007e010439883d711d2236c10582110426025446f810d0fba238446f85850f8a0e8415185cd11d2008c1db802d058a025c0e8402391d2161428d8043004602cc3fe4041807e00ac0b888e1004a238c47488db11ca09d423782a3074216141bd8179010a08041088213107e025446f87c5102e043423a809c807f1f7401f8c8111c605c447082fb17e20ff459381f906a2027c2d483c116ce27343968c05126e0cd4029802b004a127c06585a711d20fdc67a8b2f198a0104022803f005605c44708585004a127c47183a1054620fc0658491092e23a4454856d0a9211cc0d68115044a00b429a81bf00ee029428d830d078e1b0413880670a8207bc1b780af03d20ddc0cf869e8083237c59e84f3168a3154020891d187e26bc31e8c4903e501160b888e1086e23a201fc02b02e223842c28053004a127c47183a1054620fc06588e906c60544037802506c60d6c471817111c20bec5f88a5907fa2c9c0fc8351013e16a41e08b67139a1cb46028937066a00ac2c28053093e0e84151883f0196169c248849719ea29bc5978aed198a23a42e485bd008a30fc31e866f007e05c447088e9086d00fe03980530056032c2de803e80e7237c59e87c509e62d1462a851b123a1bbc4d784411892317c2278287074a166c4ed8571029a29fc53e858913ae03e407d857f088a059c039406f822a10dc016817500de23844748437115215b42a484730e1a11342e8885f105d01be46f87c5048a049c04b851b07d611f40db806e80e70bd418a404591c20a8c474827508de01cc474846f04ea16141d082a3120e13dc2a286770e120cf446f87c50346024c3cf8045062101ce3fc80df011601ca06fc58511d2146c3e58540819705c447088e50b0d02763ea84ac80df05a41e3404191c2161a015c05319ea29bc471817111c20bec5f883fd164e07e41a8809f0b520f045978025198a23a446d8cd5114a217c3ee806f07ae17343f988ab0b220ae41d0809d019613cc39885a7126615243b085bb09ba06b43458c81167a14845a2872d180a24dc19a804102e223841eb885f11d217342c88cd511b61a7406f8c3f11c605c447082fb164e296404f8b2f07fa0d442d4802507ae16ec2908bf1180a24dc31e85cd11b61a7412281f907821cb419a8b3d168a06b42d384f30742217c5378cc511d2080424b86830056205c1d88977189226bc28384170bb6260c0a14041860a045428389af0eb2010461f8c490d56125c340802a8083238413a87550eb60dec44b87f905a62534020823681bf1d540fe40cb90be1f7403785cd013a238c0b88025092e1244065409d91be18fc46f86b1050101be02987dd10be) (ReplayFast.packedGroup 6 0x74112837b0032000c3e688e3074211a4016804b107e0c6c28986fb02120284239810f01f21fb2021c0ef11c500e600c88a70056000c3e6801d11b61cc444783db044a25643c9891b1052085c1a586d311c61744125887710be168c1d085370c061b242878809078604343354025839224b4258401991ce00940998019128a237a012c01d0032237c01580030f9a2514012884311c60a8c47588c300da0e844738085099220fc065402591be068c47183a10032015c00e82a30056237c4a288eb11860144126802506f6000c3e6804506d6010c289813d02461afc0848473007215ec02f80650a4e07740ea806102a607040988159014e17342078329088e19b2032c2a302fa1d2a02fc019003a0a8c01588df128a230c01280030a76241c037402591ca00ac001802501b2239a012c8df128a0066012801911da23aa00cc025003204cc4734019804a239c47588c30056000c3e688a501b231044718105003a173442f82a51156241c1bd87f9190211c429d8adb11be13cc52c83fd164e0d444a48b3d013e1b6c1ea81f9075e2fc439682fb15da236c53783050a0e226c08e8c550276017c01580250b9a000c3e6885f11d60074471810511860a94455890706f61fe429d88df00321b34170405f839a23ec4be8c0509ce1d242c182cf0c6201a4032805f08b600ac261801d06f6050c0a88cd501b605e407e81a681b704540bf85fb01b504160158003004a239406c88e6804b217c01588e311be000c00e810511ce00940c988eb0c9206420c9c02b000627842e785cb11b6239423f80b10a32123c475402591ce23ac45281930056237c00187cd020a238c00e81990e7e230417b854508e6241c012419991be064c00e819111c50096151837b0049064e473802b0006237c472855d093e20a2082c8df0056066436681931312239c0d188e300061f3400e879d1052125c24888eb0bce04142398752833300ac0c988e511ce000c4c4855c8327237c0c9849f1051064e46f801d11c60644473802b000615744724191805a025c1d08017009500ae4738807005505fe13a843712e21a9a015c8e70056007447585e3118618dc3ee88a511ca235402288e282fb11d421240eb8f9a22b4387873d0a8a03ac37187f10cd505d600e837b0746238a0b4c85902d100ae015880711cd05464748cc30a1a207c4bd8174805700ac00e88e711d61f7447182a301de011424f831f020d053647588a50fba18b42ba4143938e1a440a1831707f60534427815082df23a4661850d02dd00ae47588e5112a1f740be849f0056239a0bec8950fba26642b588df128606b424988e682eb050c0a6879882e31bbc11f8c3f11ca05c44ab82cf130a317c0a1885706561c940a883fa82e324b40dd817082cf25ec4c281430656059c1fd41718a1613440b4c6ef0cfe08fc0a1895702d105be40f897b028605a60a6898682cf05340a883f719aa1c920a8ccef08bd0536676845e828733d4231413b866a1652027c1a3009d03fe19280fe81e31f3407841378b1623aa08dc6b1023500ae01588ea81a7034c47541338ec223aa004c8bf001104be49788e081070044041400990c60022093c2d108222432087c0a50ea6043c0e241258d361fd4288412195fe2c040ce855a823f221c475401980321f1208ecc050cf1043625683ad05821e52082c9d7028a00b41d082a306f6025c0258269012a243207fc72f0c0103f615686b681f30ca448640f58e8e1cfc23b40cb884223aa00ec8e3003a068c46f80f5019607ec47340f581f203d406588e1093e239c04ec8eb0fba027207dc1b101dd03e6472801d11ce03e407782b705621bea07cc807019503d624c80f5056a03bc47240f591ce201c06540958fa60252065c0cb11cd02be47580af0485032e001801d035a068c47588df1152032c39f80f2816723ac05985de8197238c00e88eb0346237c4548003035a23843e980cb093e12642ef87430e8a090a065c3a1035206ac0d888eb01de136c06588e481e723ac46087d30bbd032e4478792803b032c475801d1186235c47040cb91ce007406588eb01e6000c31b86a281e7032c00e80f309d6239a079c53911bd032e471801d0196000c07988eb11ce1cc445288c30a6503ce15a83a111ca126404d40f190860cba06fc33111c1018608e806081b704840b7894c8197126406540d991d622943e7888f0e621372065c8e311ce007447587dd01ee23944478731114a1372059c997096901ce472888f0b5d00fe1cc89be803b089400e814b0932085a00ec07300062384421801d128607d4254401d91c223ac039800311ce021446f801d093e090c3a280a0803b237c00e85a310be210c3e7863b0236249411783ed007d02be47588df098204dc12784c48143210c47587d301461bfc0f6407380e6201c473407380e61f74475407380e6126424f88e111ce027647589730b96173c4054097848a0a0c049874080e7238c4a1811b11ce23ac04b88eb11be18d4473835311ca01cc08d849d013205e404e85b10e81027607782b702f2196a04bc8df115218d436789e7085e12742d182e301321bc437340858e86075a039c8eb11d21f4c475807311c223a404a84991286021204ac8c110350216475807311ce23a413288de80e723ac47488e100e6127c24c80a30e0a1bfc31c871911cd01ce4a188e911d6)) (q (ReplayFast.packedGroup 6 0x23ac01383d900ca009c47587d30222223c00786f90e422c0457f86590d4a237c01986ff0dae210c382891f0f2e11b412c837111ce0b7c241823b0ed100ce013865911be019415c88eb0fa60444447800f11c200ec1c1803311c22c0457f802105e6048c236805f121900ce0cd893d004e196446f8065057223ac3e98111111e003c11287a910662bfc0cd897d00d61e5c08b816d00660ce408c4065804e011447587d30222223c00782250f5220cc57f80a30a8a238421e87770706238c22e88d3014201d44758045014623841c187d30a8a21043bb843d004e08945808aff0c42189c3d488d30142019428487b7096e239a03ac2770b4216dc32c879b12fa237c4ae80cf00d6018c19c82990fdd015e02b88de80c701ec03a81c708e61492022c027008a04443ee88ea808b01140a584990682018c4d288de80c723ac3ee809a808b009c1ec88ea806723a436a877f0955009e47580270066209c00c40338006239c45288e300321974059402791ce011447581ab035200cc47285c9004e025439f88f311c5009e0d688eb11ca23a4042878711c21f7448888f9004e1d1439e404591d600cc472808d001e08941b888e911ce0114031847306fe233404b812080c723ac3e788270855011647588e7114a003c472837111d21f3c019808d044a1c84580837f10be047c031802105fe25f435d86e1008a201446f85f103be25cc47b811d11c1025e4668103034900ce01988e4812b043c4754085811a003c11288e9101a11bc06d85ef028d00ce18f808d001e089447380f111ce217c18f8b010f9a021401989b103ae16fc0a787050be60c6c04b80ae80672bfc2e48225011a0c7c47387cd0dee0dfc00788e100760c7418d8513019e23ac04a874108e625e423c87c100ea00ca078c8e912d206b429e403382da00ca042c5c9044a023418f88e70f9a1bdc1bf800f1066052c04287cd0dee075c1a088eb0196268c078408591c200ec0a5808505560c9c03a80ce82472384054826f05e625fa090c8530335018e472819d16022bfc0d087d306fe018c051881b0572253c37588e30736188a031c19b11ca1ea457f88e1007609bc1a18063024d043e0d681a3021e02ca08fc8e508ce070c09c833e823b239439f837f063e0234112819d16022bfc0d0803b0b6a033c4af883f092e1244095812d024209bc1a6819a82272444475411191d606b40d18549021f03e446f410d8e621d1c472808d08de133c3028853127d042e39f88ea8213003400a8660820f003c381874080a7078c02988de820b0e1c11640fd91c2003c113810b11261c0c0a4812f0589029e47480a702260f2a01ec03d0ac20332072c03d0ac2039207dc2b90ee6238a05ac5610539026e47580f90d5102261138088812b23ac3ae867280c3003c113808d01f2018404d80611182003c11380f9012a1f4c47080b5035a06a40d5873701fa0a9c22540b580c21f4c460800f044e023407c80ab08e6145439f88e6813723a4089846f0b0206f405a81ad034607c430f80fb013614bc47340fb9182177c39f88e6813723a423787e3073e1a544404061801e089c04680f9074201843e9810507420dfc36e809b113e0c6c15c82b711c21bec421836d10be1332030c8e901b6044c2378581037a06b40d181ab03e203ec0d888f30c3e127c2cf88d511ce0b9c0304105801e089c046849f11a618443a388d512b206b448b40fd811a02ac37d88d50a9213c207cc8a911cd03d645488e681df003c472860506e209b437d40eb801e06a440740db835225b2056c78b0f1a0602053c0ad04a9000e00e8002813b126407740458f9a1c5a007c00f11c60114473400f801e23ac3ee8747093e041c4734045801e126424f809d11c2201c47587dd020e1cc402288e4800f090400340a18e62239a044c907109619f2007c8eb11c6239c3ef800f0c6e032a007c8e311ce003c1d080890e0a1cd40a688e4811323ac47188e1070600ec44f870b11821c2431c871911d205fc09788e50c3a150a007c8e70222029c46f88eb0c6a0284471822b0fbe07ec3b8811f11ca22441bf88e901d6173446187b90d62049414a87e90fd60ed40bc80db0dba0c74063800f0112154c259890710be1332075c0a711be07ec47288e306fe201c36e831b063a21440d480c681b7230c2e6888d0c9a00242ab8633090a1632063c37f0dba0c7443e40a791ce23ac47187df0bfe18dc06540a191c6238444f880711cd021647082ab007610b2041cc5500f30c0c0b4406f91d6179424687470dd501a623c871e80cb031c2db40618a5e0e7a02fc27704b1015e296861480a323a421481150f021c4a021c49f035a1a34295401d91ce201c00c849902ea007447381fb11c90076021801c809f00640a5804e8087201c473401d91be239c00c801d0932010c475808300f203d431b80ca808723ac472889511ca00ae47388eb114a0064413802a80731f74217402d91d61ce42944025804a254a015c8eb077e1f742f2400b86fa002a00cc019003a0a8c4714019803200ac00188eb005a230447386a30e1a190c32080ea805b239c01c88eb005900e647580190056000c46d88e50f22223c473855d0e6200e424f88e307421b24021891a8097126c22b88991215010e46d850f0056000c3bd87930032217c2de85a30c1e182c08d402d8056010c2488497093e) (q (ReplayFast.packedGroup 6 0x189c113849f005222240d688df01ea00c44748115007a23ac39888e6807b09e42ce84730d5a159c3b787230bda00f414e403191d6223c03d85e4801723ac004802711c2001424f800b08e600c447488c30086239436b804f16022bfc31088eb000a22dc45d8627008623942e1802711c200c447486d7001611cc004822702c601ec12f404f805222240d68074808700c4474802711c2010c421800b08e601ac0a28064808714e446f80050296002424f804f06ba1a1402188eb01ea168c129404f806623ac0048005093e068c0d481ab057e013c0d180050012010c0a5803111d2002c239802711c2239436b8074809f1bac3a3806e806300c44738aff11d600144618009093e0d740b1822704362c0431088b7001611bc47286271176170c235846508e606740d086f90e42009c470800f021a0124192808f018a0de412488f4806323ac005846f11ca11cc0d681a311be03d4027827880170bfc0f388eb0e420024113800f006223a408a800b11d217240048227001e052c33280510776171437d87028017002c0468371118a06f40d688df00a6239c07a84ca80171c8437c88e50a1630fc41982ff006223a42988115198a1b2c01988eb0012009c5f788d1001e2c9c1be800b000a127c3d488c316ce110c041808116022bfc31088eb000a22dc47286271176170c461803111d2045417f819b0012009c4708227001e127c13b826700fe0214439886d110a05243df856709aa181c12582508107020c58088eb000a267446181150012009c470849f001a00440a487bf011223f426a88df035a092c07a82530be217d407d88348107021428f80830346250a041ccd50bba320459d8855180a22e44e689370c7a020a042c009000a127c43d86fb020d020647588e50e62239a027c8eb0e62239a018c8eb16022bfc3108627000a013c01888e5116e22ec2e188eb000a009c47088e50dae0024113849f15fe02044758005133a009c47086d71086247c0048227001e068c0df83d91255020646f80f500f609e412f8163114101fe472825904be24ac2b38163037e22240d6859d11bd01ee39888e680eb23ac0048227000a127c46f80f5043209440f288e68063013c00480eb00d600140048043029623ac24f8823118600c2037c14b0012089c0198005093e237c10c88eb01ea010c46583a904b900c647f803111be0afc07a806e80d700cc004802711c2001424f884300ca052414488e280cb23ac002899d1186002424f8b010052222426a81ad11be092c07a825300de17c42fa8364809f00cc4758009000a127c44788e501d6031c47140458f1e1ab2019c8eb11820012013c02711cd00c60048005093e0422014c49f11861fda013c009000a127c47588c3004e06a43d740278052001401388eb118600241c1849f00661d3c33a836b0292135406b80308067001401388eb11860024113849f0fee086c1a581490f8211e42d880d50db100a601482a311c500a64728029004e23ac3988005118622ec45b80090706089c007849f16022bfc4af836b008a05243988aff0f261bec07680bd0065011610d81830e421be4310807f007605840b2804516022bfc0d0849f08e621cc4368885045201dc0e286ad08da0c2446e882a808b097c07f8277011e046402485b880670594149402991d61cc400288c30012089c24f82170f26172441d4027800a23044754009803200144118005093e013c0044021918223aa004c005093e065400c885f0296089400188e711be23ac41688a1043208ba002c02700120014473400991ce157400140058b920084474811511d6003c01382250e6200241c28029001223ac01387310e421be4241802111d2045400782251302019400480270f7a0e141128005010e01ec06440058012009c3dd8b0115fe189c31088eb0f6a12dc39880450e42066c236800500a600cc3ee88ea80671454442856710c600cc2df406580be24ac23989110a6900a6470803b112600a402f806500f6033a032c8e911c210dc3d48aff033616dc138896b128e238a014c8e911c210dc01d81150f522bfc0438081033616dc1388029020225aa02fc453037a015e2398792806717c42f981f500ad002647580270e6205dc2e4802111d211cc03185c911d601140138225001220ec2e88972801311cc01088e9022a23ac022800f004e08944198b0100be01942e4802111d20454112805f0cfa23ac013888b110a11cc01987310e421be4241800f106609dc2af808f031e06f40d681a302221bec46f87e30fd621bc13380bd072a066c4be861f0ede01c4297893501ca17e4471872301c61ab41258205040e002437e406587920f1c3f18951022201dc42f8973114a269c2f8880080c7045411288e10dbe03f409786fa80bf2bfc0b288eb004e1cc4022822500be1c1437f853d0fba23b445284c1055e091446f405f920e1f742a2403391d6009c398802111d2003c48883708043017c01988eb004e2c0457f86210c4e142401087bb0f6a12dc4734021808a009c019838500ca0ae447587a915fe238401d8021004e196446f81f4804301d4470803b004e196446f8033070a019415c88eb0fa60444447800f044a1ea44198aff0042021c45a8797127a25f403580cf0aca05b436a806302320a6419c80fe80eb16dc21e8318806700cc471405f91d6009c39888e68067) (ReplayFast.packedGroup 6 0x641d98107016609e4079849f08e603ac06388e280c323a400c88e5001e0dc40d48061093e008406388e280c30064472800f11d20dc41d98112809b238c026801904662394470803b011a23841c582a3015224e2026c8e511c6005600a804d11bd00fe4738875115e00fc2f580331191017e0ef81bc80b7016c4754057814e000a020c1070081014e0b3816e809b006403088ea80931244082403f80fe1a6201ec1ab00f900e600785348057003c2284015801e1b32003c00f164e0ff41a8400191c6001c24f831b11ca041c1d98509000623a447380010932044c0bb802b08e6005407e402b8a7a0224080401d8b520eac4a040158b7a001c248849706362394473849f020e0ecc284800311d20d5c05e80d101da238442f8875022605dc2c8847300ee0b6a003c0c101a2001c00a83b3036500563b381891145001e4718007076606ca003c02b000623a408380bd01da089c02480070b46217c43a8801002a0e0c46c803d00ae269c3744015820e001c42f85a310ea200400a803911d5005666a831b11ce2d9c0078b2715da0df404f85a9139a0eac3318c050056000c2ff80bd00020ecc00e8c55187e239c47285a7060633140078b271676027c36d8b6715da0df42d489cd17de24dc0d786ef088223842d18003044e23a403980cd0042320403c8ce51026102401f8170800f0c6c47388e5009200ac00185ff044e23a405e80ed002a0ecc02f83f307ea120402988e113aa013439483c506f21c1c10d84d5035a0594089800711d5017e01588e7000617fc05e80ed00020ecc374805711c2007447386e9120e000c11385a310be0f440398473015e1c1409b405791d210da026c00311d2032c28086e90f260fcc3698481048209240ad8728809300ac00185ff044e003c1d088e90636239447380bd01a203b400083b30b4604bc08a885f01ea007403980570b82008449d80bf0176017c02480f50b46000c11383a111d2041c125811b0432138c07181b5009a01c41e880231351012630186f301c201d405d800f01ba038410180990186026c239827d009101d604c807480e70c8c2e882190171015e42f85a3044e182430580590496138c10d80bb01fe24ea015c31b11ca122c015831b11ca122c47383b300ae041c06d8279035a1eca02bc31b11ca041c1d985090042015c44f88e280af239c1d9831b11ca122c06d8227020e09e40d6821b0496000409b85090042034402b83851276238a02bc8e10e0a210c47286d70b9e122c08382790112023c28480830102037c039823903fe1de43be85970282183200ec01d00ae148a03bc8e9001e238405382f3014a00dc043886880eb089c3fb84e5035a1272035c7d9068100760a5835c801f003c00e4047801e0072004c00911d500d603a88ea804f0024475402391d6127c001823311d204540078047029604fc3a087dd1186174442f812f0046000c461849f0bfd008e46f80270b4606b4321864100ee008c08d8935006a182c02e84130a95009e4748003008e1d04460812f02921b04013849f11be001c07c816500d609e2028c05111d5043601388ea808301044754029805223aa083c0f911d5028605088ea820723b4475407380e623aa080c24311d503fe33888ea81f70a6c47540f58fba23aa078c29511d5039e41388ea81cb20ec47540db87b623aa06bc8bd11d5033e12b88ea819b25cc47540cb852623aa064c6b911d5031648788ea81730fb447540b78e7223aa05ac7a511d502be26688ea815b13ec47540a3898a23aa04dc4bb11d5025e26088ea81231cec475408f8c8223aa044c64311d502163e988ea810722dc4754081917623aa03fc7e711d5019603288e680eb1e4446f88c30fba01bc4528731011624cc1f74009801223b4037879111be238c46187dd0222171c007822709fe0244050807511d201ec185847302ee239a03dc8e111c60f8c42f859080eb0364473400980fe002418788e0801301ec04088e311ce01bc213800f034601d400488c3044e0244041830f00fd020e1f1830b08e605da040c79111bd01fe004807f0196239a03fc8e300de01fc1c18499074501fe3228647097e238203dc8e901b2239a03ac2b511c501be47380d90005011e001800f11d206ac381400791d2045401388df01f209e442f81490ba2000c460849f04661d04360806b02d610d43ed82b910fe12941bc80c1017a0d541e8804707ba1c1c1fc882502aa146c0f5800680d70a4c05c80bd0dea238a011c8e9022a000c00785050466146c24f88c10052041c1db851f017a086c1e7802304ce02e41b380b7086a07bc1b481831165019662a85a71375014e1c1840280a31f74314404f803217442de8892808b000c119805080871324475403d81ce2062019c8e711d6209c351403191d210a408a86930e25009e39888e680172bb409a40098e62239a002c00b04fe23ac0048227000a127c461802706fe00c418d831d0e82220c01788ee8063001424f80090066009c1bf86dd11c5009e0138009001e23ac00288bb116e002c13f8087030223841138aff11ca1b44018816302c200f447088e50da222ec45b8b0115fe1884313847310e222143b786ad0ace033439180b50bd900f601e80ad008900f612f873111cd00c60058181004e238447286d10012003c47580051186267445d88b704fe021c5808aff0c42)))) (q (q (ReplayFast.packedGroup 5 0x23a4015800f10ea005447388790f42127c2f38473102e002c00380510572238c03d80368017001446f8007019a127c3d04007800a237c00c85d10c55001600a8019044e010c00288e1000e002c2de85d10b9e013c01480e5016e22c4474400b8016022400c800511c20e0c00a87910086194c007822710ea168c42f801d09be013402888370cb215b4020890711d211cc1b580630092125c01280150f22006400288e10706194c43a801d09be001c026800b01120144020836b092e217c41b89070ada11cc02489e50002238c32c8043001e089c08385a30522008c0168055030e1f82016c019002a003c11380430ca600144708875003a137c00580890706013432c856d08e6217c41b890700920144020836b092e168c083829100460164474806301a612e432780fb0835009604b802d004a008c06282a10312063410f402d841e18242ed40258316061c10f402391d2238c1f084ad00ae11d4052895a803b006400288e10706194c24f802106d60a8c471400b803200144708383002a194c08388750a92016c010836b0546238a003c019000a23841c180150ca6010c0078227020e21d40cb81b905fa023c2e580cf1382016c08b8021021a0dac13c87c108e61382002c019002a1e440218227020e018424f836d04360014047810d04f214a4239800a800b00543c8804300c2006424f836d044e086c0838005000e0614048802d04f211cc0054007800a010c00a87910032089c030849f0436092c1b6802f0052041c43a885f01d223a4086827908e6001a005c8e9049600543c8802f003200a4003c0390046072c0784005802a1e440218061005e006424f836d15da00846408007001e2c9c0028b6710ea217c044893501d201744748cc515b60dc41ba8c3f0caa16a44e688e718aa169c00588e3180a00740258303113e250c33c885917de2cec37787490ba608fc029802500c9018600a810710ea217c2a485bf011e02242e780b111cd013605080148087238c1d08875002a04440108019035606a40d8849f06ce000437d844a804b0b3c012823c805f006424f87b2802b005424f80430032239401086eb0db2252c4714015809a0054474801911ca010c04288f90941005600a8019008603ba00ac019046623940468043005e0184474837f0c0a09cc49c801511c50186042801911ca010c02688f90941010e02688e500c201c40d680730086237c044808f01ad010e472806100e206b4039804d010a210c03a806d00861a24056407591ca00643158145029211e2039c019093e199c01487af029211e2038c8e500c2239c18d831d00e20ecc46f801903461d04014853c80e3) (q (ReplayFast.packedGroup 4 0x4c24c802311be00d4006802f0006126446f822702be086447183a1006100d6001837f011a0b1423c86b3007a03541b9403181460264435402f800606b4253806a805b00544728023013a238a011c023002900ae001849f0cce107c08482be80470ad44714017802e000c4728015003a237c083837f093200ac0d481ab012a2134474838f04e60cec3028347069204a400084790dd21f642118023007e03dc471402b8006005424c82270056005424c88e5007e03dc471402b8026085c0af802511c5008e33d802312c900a600a849911ca0064001808d08f20b1436c80d500790096001801511ca0ad40344017893e239400a802101ee238a009c0030026005c0d4806a8047125412484d4803b007408688e4803b238c00e810b11cd007600182970932043400a40198006004400b82bd0ce9002e0a580448007238c1d080030032239c0738033069e019c472400781b223a4002842910f2121c299811500de08cc0038031029605ea003c08700bd001600288df0016068c003400b844e0062003c0070206238400c83830016005400380d911cd002e4748015000e002408188e1003200ec33385cd10be0324023811502e621d43f982b9000a237c49e85b7006a239a003c00511be001c24f87a0800f001c00a855d11cd001e00288df0032) (ReplayFast.packedGroup 3 0x2e46f801d036500060028003002e237c24c800b02ae1dac000803f0f06238a005c011002e002c24c80330296008c013887a8047237c24c8001057a1bd4471400b8006126400e800f044e237c083814b01ce086400580e7003a237c0838023091609e2011c8e911ce238c00188df0932089c0a5821901ce00cc1da82b501ea1bd442f800110ca1a3c43d400b816612d42a488e908e61f8c08a800b060e02d200bc00311c60aec225400d8006005447284990032089c46f81ad094e00bc3ab800d0051004e00182270352057410b4011805a00fc00a84990026005c008802511c5005e00180170902239400a802d007e))) (q (ReplayFast.packedGroup 2 0x2e0028001000600fc3e840018006003c00588e5011a0054000801d044e003423980ab0352044c07f802b013a238a006c8df003a06cc43a800b002a041c13c856d093e0084009800c80170014001800b0002007c00d801d044e237c08384990296039c10c82790eda11cc24586c501e1002e00589130009) (q (ReplayFast.packedGroup 1 0x2c0078003002221e4243800910ea022c49980070e060eec1de81468017002c0008003002a239424c8019012613d2008c667001b000c00087d10009) (ReplayFast.packedGroup 0 0x11ce003400580d911ce0014474800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000040000084000000820200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000040000084000000820200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000040000084000000820200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 53, 59, 86, 91, 114, 158, 175, 206, 231, 235] 0x88000004000000080004000000000040000084000000820200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

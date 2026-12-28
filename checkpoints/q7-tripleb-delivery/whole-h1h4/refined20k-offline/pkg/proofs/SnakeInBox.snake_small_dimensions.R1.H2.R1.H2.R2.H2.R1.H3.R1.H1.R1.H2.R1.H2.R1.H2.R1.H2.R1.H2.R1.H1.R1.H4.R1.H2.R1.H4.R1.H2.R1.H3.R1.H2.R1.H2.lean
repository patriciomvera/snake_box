import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x145683286)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10e615266)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12d8aa)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14e8ec)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x128e4a276)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1822844e899) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe75c738c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x156ea6290)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13783e)) (leaf 0x1ea3544a855)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x102dfe3fa)) (leaf 0x1a233c6584f)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15587a)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13766727e)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d22c454889) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x113e2026a)) (leaf 0x1e635c69853)) (.fork (leaf 0x1b22644a889) (leaf 0x1f636c5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12f82e)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x176ee62a2)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xee5d53a8)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x161ebc296)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x12163b272)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x14224446889) (leaf 0x2bb)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1418d2)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e22c456891) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(start h 5 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x148e8a288)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x110e1a432)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xfadee25c)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1706d929e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14e29451883) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xeadce252)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14a864)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1388c0)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x105e04262)) (leaf 0x1be33c6584f)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1578fe)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x13a66d280)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 54 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x128820)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x150e9a28c)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13683c)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x15226444809) (leaf 0x153876)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x13466127c)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15229c52889) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf25dd256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4298)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x125643274)) (leaf 0x1f23646b859)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1338b6)) (leaf 0x1e2344678cd)) (.fork (leaf 0x16625449883) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14167b284)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762dc59833) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x146685286)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf8dea25a)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14f86e)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13c848)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1c22844e891) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1298a2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1498e2)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x103e003fe)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1568fc)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13866927e)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762b45588b) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xe3dc024e)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14685c)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x114e2226a)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13e2744d893) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xfedf63ea)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x152874)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13365f27c)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14c868)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x12363f272)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1a228448889) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13f677282)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xe0dba372)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x149e8c288)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x111e1c436)) (leaf 0x1b635c69893)) (.fork (leaf 0x1422644b889) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xfbdf03de)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1736df2a0)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13d8ca)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15eeb6294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x107607262)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x2b3)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13b66f4dc)) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822c4568a9) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x153ea028e)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11762744c)) (leaf 0x1ea3646a895)) (.fork (leaf 0x1762744d81b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x101dfc260)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x13623445883) (leaf 0x154878)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13f84e)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1622a452889) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf45e1258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x168eca29a)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x126e46274)) (leaf 0x1be3746d85b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10d613266)) (leaf 0x1e2344678c9)) (.fork (leaf 0x13a2644a893) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x142e7e284)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e62ec59893) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x145e84286)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x134838)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x16c6d129c)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x129e4c276)) (leaf 0x1f636c6985b)) (.fork (leaf 0x1422744c821) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x157ea8290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11a62d26e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1035ff3fc)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1857032aa)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x137e6827e)) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xe35bf24e)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14d69328a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11462126a)) (leaf 0x1e636c69893)) (.fork (leaf 0x1b22844c889) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xfe5f525e)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e84c)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12b826)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1626bd296)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x12263d272)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x2bf)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13e675282)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e2d4598a3) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(start h 7 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14968b288)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11161b434)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xfb5ef3dc)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x102a03) (leaf 0x1508f0)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12de54278)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15629c51883) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12a824)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15e6b5294)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x106605262)) (leaf 0x1de33c6584f)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x18c7112ae)) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x13ae6e280)) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe5dc4250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1478de)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x116e2626c)) (leaf 0x1b235462895)) (.fork (leaf 0x1762744d88b) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x130830)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x17def42a6)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134e6227c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722a453889) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12c8a8)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14d8ea)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x125e44274)) (leaf 0x1b235464859)) (.fork (leaf 0x14227c4e891) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10ce12266)) (leaf 0x1a233c66851)) (.fork (leaf 0x1a626c49883) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x14267d284)) (leaf 0x1de39c71867)) (.fork (leaf 0x1e62dc59893) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x144858)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110619430)) (leaf 0x1ae35469853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12e82c)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x16f6d729e)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12be50278)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1822844e821) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x15aeae292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ba2744d81d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1318b2)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x188f0a2ac)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x140850)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 54 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xe45c124e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x14fe9828c)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11562326a)) (leaf 0x1ea35469895)) (.fork (leaf 0x17627c4e89b) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xff5f73ec)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x17a6ed2a4)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x133e6027c)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf15db256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x164ec2298)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a8c4)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10ae0e41a)) (leaf 0x1a233c668c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x142854)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762dc59893) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 57 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12789e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x10615d) (leaf 0x1458da)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1358ba)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1422644a889) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xfcdf225c)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x151872)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12fe5827a)) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2b4528a3) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x14b866)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14227c4b88f) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x108e0a264)) (leaf 0x1de37c6784f)) (.fork (.fork (leaf 0x14224447889) (leaf 0x2b7)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13be704de)) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1622b454831) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe6dc638a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x148860)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11862926c)) (leaf 0x1b23544a855)) (.fork (leaf 0x1b627c4d893) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1816fb2a8)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x136e6627e)) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d22a452889) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1696cb594)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x13b8c6)) (leaf 0x1f63746d85b)) (.fork (leaf 0x1822844f891) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10de14266)) (leaf 0x1c234467891)) (.fork (leaf 0x1aa2744a893) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x143856)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 38 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 52 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x145683504)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10e615428)) (leaf 0x1e234466891)) (.fork (leaf 0x1ae2644b893) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf75e725a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x16bed029c)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x12964b276)) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1c22844e899) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1576a7290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1378be)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x17627c4d81b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1035ff260)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x184f022aa)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x1376674cc)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d22e454889) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 53 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe2dbe37a)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14ce92522)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x113e2043e)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1722844c889) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12f8ae)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x176ee65ca)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13165b27a)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xeedd63aa)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x161ebc576)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x121e3c272)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x16224446889) (leaf 0x2bd)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13de74282)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1622b448831) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(start h 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe05b924c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x148e8a512)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11161b268)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xfb5ef25c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x150870)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12d653278)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16629451883) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xeb5cf252)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15deb4294)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11de34270)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x105e04406)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x18bf102ae)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a66d4d8)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1288a0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14785e)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1368bc)) (leaf 0x1ba3646a855)) (.fork (leaf 0x1762744d893) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1005f93f0)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1538f6)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x1346614c0)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1622a453889) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12c828)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x165ec4586)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x125643484)) (leaf 0x1b235c4c859)) (.fork (leaf 0x14227c4e899) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10c611266)) (leaf 0x1a233c66891)) (.fork (leaf 0x1a625449883) (leaf 0x1722d41c835))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x141e7c284)) (leaf 0x1d239c63867)) (.fork (leaf 0x1e62dc598a3) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x146685508)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110619268)) (leaf 0x1ae35469893)) (.fork (leaf 0x16e27c4b893) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xf95eb25a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14f8ee)) (leaf 0x2023fc7d8f7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x13c8c8)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14227448821) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xe95cb252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1422744d895) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x131832)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1887092ac)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x1386694d0)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762b45582b) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1468dc)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114e22442)) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2744d88b) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xff5f725e)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1528f4)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x13365f4bc)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c8e8)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a844)) (leaf 0x1c23646b859)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1a22c448889) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13f6774ec)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762dc598a3) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12781e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x149e8c516)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x13583a)) (leaf 0x1b635c69853)) (.fork (leaf 0x1b22644b889) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x173ee02a0)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f65727a)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x15eeb656a)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11fe38270)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14227c4d897) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1328b4)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x2b5)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13be70280)) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(start h 2 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1546a128e)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x117e2826c)) (leaf 0x1ea3646a855)) (.fork (leaf 0x17627c4d893) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1548f8)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13666527e)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722a452889) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1696cb29a)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13b846)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x14227c4e821) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10d613424)) (leaf 0x1a233c64851)) (.fork (leaf 0x16a2744a893) (leaf 0xbe16c2784b))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x142e7e4fa)) (leaf 0x1ce38c53867)) (.fork (leaf 0x16a2944a835) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12681c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x145e84506)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1348b8)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xf85e925a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x16ced229c)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x12a64d276)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1822844e891) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x129822)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x149862)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11ae2e26e)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x103e00260)) (leaf 0x1be3446784f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15687c)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x137e684ce)) (leaf 0x1ce39471863)) (.fork (leaf 0x1762b4558a3) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 53 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe35bf37c)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14d693524)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114621440)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xfedf625e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1776e75cc)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x132e5e27c)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ca2b452825) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12b8a6)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1626bd578)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122e3e272)) (leaf 0x1b235c6a899)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x16228448889) (leaf 0x63e)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13ee76282)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e2d459893) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(finish h)⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xe0dba24c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14968b514)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x111e1c268)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13225c4a889) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xfbdf025c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x104a07) (leaf 0x172ede2a0)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13d84a)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15e6b5568)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11ee36270)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x106e06262)) (leaf 0x19e32c4784f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13b66f280)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 55 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe65c5250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15369f28e)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11762726c)) (leaf 0x1b235462855)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1308b0)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x134e624c2)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d22a453889) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf3de0258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1686c929a)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x126645274)) (leaf 0x1b23544c859)) (.fork (leaf 0x1822844f89d) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10ce12422)) (leaf 0x1c2344678c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x104159) (leaf 0x14267d4f8)) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e62ec598a3) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 43 0 1 (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1448d8)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110e1a268)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x12e8ac)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x104177) (leaf 0x16fed829e)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1c22844e821) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea5cd252)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x10616d) (leaf 0x15b6af292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x138840)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x105603262)) (leaf 0x19e32c6384f)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15787e)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1408d0)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xe45c1380)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x15069928c)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x115623444)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xffdf825e)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x17aeee2a4)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x133e604be)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce2dc53827) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf1ddc256)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1656c3298)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x124e42274)) (leaf 0x1b235c64859)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x133836)) (leaf 0x1c2344678cd)) (.fork (leaf 0x12e25449883) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1428d4)) (leaf 0x1de3a473867)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe25bd24e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14c69128a)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11361f26a)) (leaf 0x1e635c69893)) (.fork (leaf 0x1722644a889) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xfcdf23e2)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x20220438861) (leaf 0x1518f2)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee5d5254)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1616bb296)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17e2844f897) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x10960b264)) (leaf 0x1de33c4784f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x2b9)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x141852)) (leaf 0x1ea394628a5)) (.fork (leaf 0x1822c456891) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(start h 4 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xe75c7250)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1488e0)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x118e2a26c)) (leaf 0x1aa3144a855)) (.fork (leaf 0x17627c4d88b) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x102dfe260)) (leaf 0x1be344678cb)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x136e664ca)) (leaf 0x2023846c8a1)) (.fork (leaf 0x1722c454889) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14e86c)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x128649276)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1c22844f891) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10de14426)) (leaf 0x1a233c48851)) (.fork (leaf 0x1aa2744c895) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x144e82286)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2dc53897) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 38 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd42637c19b18dd325e2a98ba70ab1325634f866b0811324e34f80b7024d32462428552991f156c39b8558991b041c34f4c8b8cce14242a94c8997ca19f431686650d19321e272873509d132162e685cf1789320e27984ed179132060e681c90aa631fe33386a498fb0b3427984b698f708c463cc28504cd31de14386730d3d31c62b18c7098eb083c0fe8c7383a607545e14c6598ca1524638c567179131be0ca8bc298db02840518bc698d71bcc1fe4c698a0e142c5e24c678d3e049c371812298cb1a8c2a28bab0a91318e0e581c7178531860cb8c1e98bf07440e78bc298bb2b5c5734c17982e25a262dcc1712cd316660b896498af305c4b14c55982e25825f5cbeb10fd314e5f5887c98a32fac43d4c4f97d621e2626cbeb10ed2f9e5f3887098972f9c4374c4997ce21b2623cbe710d531165f3886897db2fb44294c4397da2142620cbed109d30fe5f6884c987b2fb44254c3b981a210a61ccbf50fd930de5fa87ea986b2fd43f44c3397ea1f9a618cc010f952fee5fd87ba985f2fec3dc4bfd97fa1eb25f8cbfd0f55301e3ce8c0717e21e3a616cc070f1530ae34a818298531a440b94c278d2205c2612c69500ad308e34a802a9843199c24385fc983f082c0fe4c1d86fa0dfc3584c1b88e2183c2f34c1981321a6260bc95d17a2257a60ac0430079304e34d83d50e1a0f4a608c7c30f8a303e180804d0d452fb64238bcf10912f9e432886717d31a7405d83af0d3d2fde42a86df10ad2fce4408bef81b21a725f5c87317ae21d25fcc33901021a82605c83310621b644034c059036023440e4c0d981a20b440d881d17fe30346018bf5105a30143ee87ed0ffe30345fa8c01105a30144178813102a201c3fd87eb18161f6a5ffc7f10dae1fca602c81d10361f4c36787d4981b30346028bf50fde300c3f08bff0fa22fec3e08bf917d62fbc5f98bf717d22f9c5728ae30ea12f9e5f3875e97d32fa43b64bf797ee1dda5f9cbf30f092fbe5f7879497d72fac3d24bf997f21eca602cbf5180630045fd8bfd100620143f887f30fda1f743ef87d30faa1f343dd87ad180a2fc45f6878d0f1e1e243be8b550ef530163ce87970f32024c6024c0d97ea300c60088171032201c60487ff0fda1f7c605c7cb0f861b243e24c09900e1fc436987f2980f301c3bc8bcb0ef5301e5f6877c980b0d8c34c4bf58fc62f543f24c0398022ffc3e74c019802300c5fa8bf117da1e7c3d087990f1a1e3c3c4877d16a61dea601cbfd0f5d30065fd87bc97ff2ffc5fe8bf90f612ffe5fd87be97fb1e9c5e987a897f71ed45e687b697f32fac5fa87a297d72fbc5f5879297df2fcc5f7878297e72fdc5f9877497ef2fdc5fc8ae315c21d3a5fccbe70eb92fde5f4876a97eb2fac5f8879097d72fbc5f5878097df2fcc5f7877297e72fcc5fa8ae115be1d325facbe70eb52fce5f4876897e32fac5f6877e97d72fbc5f5877097df2fbc5f88adf15ba1d2a5f8cbe70eb12fbe5f4876697db2fac3b78bed17de2b6c56c874697df2f9c3aa4bed97d21d8a5f5cbeb17da2b7456d874897db2f9c3ab4beb8eca2fa634a876097cf1a443a94be580121c2c0054be380121c240054be180121c1c0054bdf80121c140054bdd80121c040054bdb80121bdc0054bd9800a1b040034bd7800a1afc0034bd5800a1af40034bd3800a1aec0034bd180021ae40014bcf80021adc0014bcd80021ad40014bcb80021acc0014bc98d2e1a4c3564bc78d2a1a443554bc58d261a5c3544bc38d221a543534bc180161a3c0044bbf8d16002a5dec68700152eee342800a977319d40054bb78c66002a5dac63100152ece2df800a976316f40054baf8932001a5d6c497000d2eae24a80069753124c0034ba78922001a5d2c48f000d2e8e2468006974311940014b9f88c2002a5cec3c3000d2e6e1e0800697330efc0034b97877a001a5cac3bb000d2e4e1dc800697230edc0034b8f876a001a5c6c3b3000d2e2e1d8800697130e540014b878726000a5c2c39100052e0e193800697030c940034b7f8646001a5bec321000d2dee18f800696f30c740034b778636001a5bac319000d2dce18b800696e30bd40014b6f85e6000a5b6c2f100052dae177800296d30bac0034b6785d2001a5b2c2e7000d2d8e172800696c30b8c0034b5f85c2001a5aec2df000d2d6e16e800696b30af40014b578576000a5aac2b900052d4e15b800296a3001c15a8004969f001c1598004969b001c15880049697001c15780049693001c1568004968f000c1558000968b000c15480009687000c15380009683000c1528000967f000c1518000967b000c15080009677002414f800a96730a740044b378532002259ac29300112cce1168008966306340024b2f83160012596c18900092cae0b280009653058c0004b2782c20002592c15f00012c8e0ad8008964303140024b1f8186001258ec0c100092c6e05f8004963302f40024b1780ce001258ac06500092c4e0318004962301840024b0f80be0012586c05d00092c2e02d8004961300ec0004b0780720002582c03700012c0e01a8004960300cc0024aff8062001257ec02f00092bee002801f000d2be6002801d000d2bde002801b000d2bd60028019000d2bce000801700052bc6000801500052bbe000801300052bb6000801100052bae000800f00052ba6000800d0005) (ReplayFast.packedGroup 6 0x192c3524dc98c861a926e3c64d0d49371632486a49b8719143524dc1812e1a626dfc0950d3136f613486a49b7704f43504db986d61a626dbcbcd05ed36d61b786989b670d9434c4db186da1a626d7c3670d3136b621e86a097ff0da434c4bfb88721a826c4c4350d41366e3108d550bc531066208d9b1076302c4188833107a0dec34c881d1042202c6c487f117f21fca6cdcd9b17f6207440d8bff17f6206c6cd8dad1b1220343fa8c331ae230446178bf11b0a30b43c386c30f112ffe403880b17fe36226d6c7f100e61fca6d5ca0d1a2e283a6d4c6a1088a347a6d3c07d00f62f0a6d2c4871915368e06a869c99b70b3c66d4da18d0607ea6cfc09b0d3136166c2879a97f72fec4124d799af22aba6cecd791559366e5fd8826982330443e34d719ae21f5a6ccc6a308ea168c2a24d978d46084c6cac4750a99364e4e681c1139d35a65e681cb1ad136464828417120d363e5068569141d363602985af0d31362e4a18c371281301e4898915120a241c47c86f511e130ee4e684f5139d3016204869e981307ec36882049a83350416d869897eb15942b086b098f331e43524c038412087c1024c018d3e0c4464a4c0d858e12ca61bcc37181a056434e4c0d88b61a6261bc6a102a2054c34f845f0d3130e611282270d322fb6188836499bb33743524d2797ee349a5afcb5f16ce12c25f3c1f10ad21a8a5f5cbcb057d2fde05a83a70d35361e6c38bf717d62f9c621886317da30e461b8c0d1802300c5fa8843106221143f88c09180a1fcc419834b0f8930163e587df180a1fcc3f8883310621f4c3ea808b06b61a62602c7ed0fb61fac4008813180a20a261bcc370ff630ec605880e987330ec6058c39102620ac606884497ef35dc4454d87913e22746c3888d17ee223a6c3cc4310be312c6298bfd9aee2222621cc4317fa2fec4158d87187220525fec84117f6209440d881d107e20cc36d883097f7361c408880f1812362661a87f69b0f30d461b87fc986b30d46c38d8917f62ff46c28c069b1330443e44d879ae21f626c2cd850d321e5c16d87989b0b1e5c6a087989b07253c5ed89509b0326245ec898a9aff265c25189989afb35f434c8a33045628d26beca330b7228d26bdca810c4629fa6bccaab1aaa2aa2618cac717c62b225f9cacf17ca2b4261ccc37100230e46b88c030fb930de61b8bf3182230c25f9cd710fb535de6bb8bf30d420f2c4404d778d36034c4404d7592f612244be4d73823a1a7a6b8c7d319361f526b7c83110660e2c1c28bc89adb271c4eb89d9139a273c4e086fd137135ae26584c30c0d35a6022803c9acf0b0c1a84d6589ee3592687c2110416343c1aa4d6589fa2f226b1c35f06a935865f48c9b080e04726afc5e70e6217a26aec5430d45356e093869e9ab309ac3524d5787a21a6a5f7cbef07961a826aac65b04f61a926a9c69906d234e46a8c3751791353e32b85c10c99353612382490d5d352e243855c9a9304ac05981149a8f022422280230d35351607b803c9a8701c434c4d4180521a7269fc23d04762f0a69ec5b90d3134ee35185490e62152a69cc69906d22dd41b24d378a8a1a8a5d7c55d175e154a69ac11d02462c6c699c12d178d34c609f8149086d34be1c383890d6134b6308860d0c16183c5e4838107061ac2695ca690c2629aa694c5750aee2f225d9cb9f17661ac2693c10f0d8e044a692c38d071e1ac2691c2fd06a134861f083df0d61327e2928c9e9a3f1a841e383f7086d34761f683eb1a3712945e24d19888a10da68bc5730ade2f2268ac3a30bd9344e21086b09a23185430b86b09a1f0bfc3514d0d990612d2685c8bb11a134264828131120d328634f83ab194133f61d68cfc9a0f157438c85569a0b027434c4ccb96d6332a681c54d0d452e1e5b68b87178934062ae871b0ab533fe34f866907561024208830b173a33f63348c8519f7180439a8604972b2e5434d4cb9971232e267cc3c719ef0e7c1cb4cf586ba0d8c1a94bdf95262f7c54a4cf38cfe1a325d7cb77175d333e2438667199d33c604f869899df16bc6474ced8d321b3404c4ceb8c8e1cac3264ce983fe1bfc0fd4c9b99360c4c34c4ce793d227e2672ca3d17ba28fa670cab519c1338e209869e995712d42768cb51955330e6618abe99c3330c55e4cdf8c1a182c3584cdd84de1bbc1334cdb888a0cb41a94ba397462e942584cd989a6132425a4cd78cfe199422c868c99ab1a6c1e88b93079d2eae5be8baa972b2e645ca83cc97572eac5e44b8b97161a6a663c667198d334e19482f699a30e8c5e44ccf996e154a666c27901f209aa5d5cbab175a12c2665c2f916de2f2423d855a999309e41354bab96fa2eaa663c4870aa5331625987390961330e55c8be115752e2e5c58b8d079933061fc83f7178932de28f8cb6997f10e4395843c997b0fd41f98bc499771114196835096e32dc45e24caf8b2e32ba65ccb85079d32de28e8bc4996b2dfc5ca8bc8996713bc27886b09857122c6154cb197022f22657c5a10b521a8c0e481fc97572eac5e44cad8ab61cfc2aa4baf975e2f2264cc445193132ae34d83cd096a2e646414ca988ea195c2f14b3b84362cec1264ca78e46329a632cc650d45329e1cf8bc5093a11ac2594ca5990a3082651cba1178932863348408993f148c5e24c9d87de1a9264dc055062a1a7a64cc597066e)) (q (ReplayFast.packedGroup 6 0x1bec0fe4ecd91c623e2765c4b50e5a12da658c6990622156464b8cb11b713b266388bc908f61572763c2fb1b6d2e5e2f18b970bd53b1623a8b6389662d8c25d4ec38d320dcc1838db89d831a9407e8ebf84f236f275ec2cf0c4212ca75dc30d1b6d3ae65b38b6306a53ade35186631b31343e10783731a1d3ad603a807717853ace2378e1e9bbf2d946ea4de19bc21b846ef4eb1820e041473c4e759906107473a4eaf8cae1a946aa80f91ab13ab66c487271bf53aae08181011cf13aa61628bea9d4f03345e14ea59a5e3a441648e189d471ac466f861b0bcd3a86228845919bd34e669c8bff16ce3a4274fc3c9078e2f1274ec2c717d533de1e38cf69d370bfc1b983549d330d042ca82ff06e611141aa4e978b8617145e24e9588d637fa746c5c31d193a4e06a8bc29d23183c3088bc89d1f035c065869b17de3462746c46d1c3d3a2e37482449d13052c0ab86ae9d0f114421f8cbe9d0b05ac6fa4e838d4a09e40818d589d031a8c13c80451c01333666686a49cff115434f4e7d847208dc5e14e7b842e168c3514e79834a069c5e14e778b92172c5e24e75996610646414e738b9239c62408dfe9cdf1a8c2c88d369cdb27c45014e6b93e227fa734c9d113c5399e6bf89bc9ccb26a44de4d819352270a6c1cd831b01398e48589209cc3242c4934e5f9b0a23d2711c8df11e938ae46f88fa987b30f44684d779aee22b262ac893115931466bb88a698af224c4534d8b9aea362c4e94d759afe35d44df4d7f9afe315c6288c5512e535fe6bf89aa98af38a462b8e2b127138a67138e291245389e7128e27121938966c28e2511ed36166c28e2311c1361661e8d8511a530f66228c3d117931166bb8c45115130565e68aef18be30526bbcc4d1aee225267ecb43167e33f267ccbcf0b960fdc67c4e5d84b200b272dc29102f135e614b828e98630a5c0fb4d7b852e061a61ac29502e9312e6258c349ae3312c4108d711af620e2626cc4b189a30c44114bdf97be35e26becd7d1af138be6be8e2e9cb329945394e5794ce29c272aca6514e1394e5278a5a9ca3293c52c4e4f944a30ba726ca091435392e5058a189c93282450c4e4793d227ea722c9eb13f1390e4e489da9c83272c4ed4e3f9396277271ecc3f1369305e4968c169c7724bc60b4e399206245a71bc901122d38d64818918988723644754d879b0e2322620cd87118d30d64108c4c9897312c61a87f898971fd44064c5d95823172629cac1158938ce71988b097fb38cc4574d879c66361c4594c4f989e225a719ce3317fa314c6258c4118862182719cc4f113538c6627889898bb2b0c62e4cc3956e330a6bccaa71af138be5528d789b3b2a8c6ce4e2d954236725efca7d17bd35f653d8bde985b29e46164bf194ee2fc2617ca31185d30465178c1099cb28b46728d7d146d33966728a409b1726ec6bacd7f134d30fe4bc8c3e988f25dc6234c4992ea31226c0c97118a135fe62a8d7f1b0225bc6ba897e9b0336044c64d7f9afe266a60bc93f182d316e49e8c5a98b324ec62c4d83926e315a62ace2b18aa360c49a8d8b1289360e6c189529c57247c714c9091c4f23cc712c8dd1c47233c6c2c8b9187b2294622cd771121313641b8d709aef35ec6bb8c4d188a216441a8c3c9aef35dc4414d7b903e30c63fa880898671e246194bf38f0e30ca62ecc5d17e630c45664bf397e62b5262ecc5d1af630c45654d7b97e62b4a5efcbdf152235ec5434bdf97be2a6a616cc2d151e35ec5424c2d97be2a625f8cbf1151a35ec5414bf197be2a5a617cc2f1afa28ea617cce5148930466088d7d147130466728a42987f30fc6088d75130d30466c08994987f35fc4d14c47988e30fc6ba8984987f36044c94c479afe2682624cc49188e35d44c14c479b022642624cd7f133d31466288c491aea2602624cd81131d31466bf899c982f305c6288d8b129931466c1895a98b7316c6288d8b129531466c1895898b331646288d8b129131466c1895698af315c6288d8b128d31466c18954989f313c6288c4110ba3122627cd77110d35c66b88c4f188e30fc42d4d719aee2212619cc331ae230446178bf1185a3612655ca890c5e2a2a5bfcb7f195538861438d4a9a6b34d434f4d45979a014c6a24e1f97a212a424184669c3b033c3504d97841a365a69ecbcd008200f270dce1b045634f270dc579040133ce5e6806b00a600f267bcbcf19ed34b65e68d449a9f353c3524d2f8c1618346978d2c97cb2f946794d238666348a669cbcd19a5335e5f28cd6991b199c352866f0cda32341334c7b98f61a9270cc3530e2a0d6270bc6a10dce04f270ac26d0d4932e665c869a99db33b46824cbf997e1a82709cbd500d1384613686a49c1f099c3524e0d84de1a92705c4110d3d3826206869e9c0f103c34f4e0588161a7a5edcbdb08c5380e1eb869a9c03078c3514dff97a2119a5f0cbe10ced37f65ec849a97c72f8c14d4dfb88761a826fcc4370d4137de2a386a2991316c46444c25993630926facbd102cd37ce5e982ec9be307943514def83ce1a8a6f6c1eb0d452f765ee822e9bd707a43514de997ae0f126f3cbcd00793796072869c9bc72f3c1cb4de182421a7a6efc1230d3d377608f869e9bb72f6c0ae4dd9824a1a7a6ebc3d30d3537561e6869a9ba70f5434d4dd1879e1a6a6e7cbe30d11373632386a49b97) (q (ReplayFast.packedGroup 6 0x3c067c38a56988f311c7808c3f136d401e62389b2a00b311c4d84c1194463042801cbf906621a62800c67305161a7a7ffcbf9068a1a627a0c145089a1a6a7a1cbf906861a6273ecaf11cf93b4e5a28ed29e1712747854f339e661a9277ccef90d3d3ace2e18eb29ce714747394e879d0e1a8260acae918293fbe0cf8fee9ef73dec34e4ba997521a8c5d68f431e813ab675686a09d1b143c7464c2788f2309a7fec4790d2205ba62acbf318a9371e3338dc69ff719ac6e24ff98d4a34fc6de4f4597c23d127fbc2cb09713fd669f8df49fe7195c3524ff18d4a14243338f329fdf08cc79b4fed944230427f5c50b061a323a73ece7d1e6d3fa6284866b0ab13f9e28486a49fcb0e846f14b0d844a081a682c4751d79367e34c8d9f0d8a34127a6cf4d1ca13f6e7ed8d8f0d452c2e5858b0d022130a623c8c2899cb28447c4cf89143e33927f1c4451fad2c56052837b0d3137866f0869e96272c4c58b811096232c4458a81109fc30d5438683569fbf0fb41f58bc49fbb2e6c5e44fdb941a07cc5074fd9906620c40528f710d313f5e5fd87291bf13f564e686fd139d346e2538d1a9fa70f9c1878ec69fa31a7c4778d911f9f23e44874f618d360b3c7b04edb9f0e3b6a699c12b1a653f360e4827904e13f2e1d185e29c2b1a9414280f91c293f2634f8f471e1e32c27e3c5150a322f12603c915180e23bc47c4d4f8cce353a7e2c16b03713f0e1618bea9ae335c47898bc89f83165c16783529f7f01ac0368bc29f7b10fc34d4fbb9f0e29527dcc6f91bdd3ede17f8bc89f6b0d241a38bc49f67326c2a94fb197ee17827d7c5ad0aa534663508e9f1a313eb622a8c049f57195c2e08fa69a633a7c6984fa987d219743274fa78bca1c8c2f54fa587de19a43274fa3890a37fa7d0c6590c9d3e7e0588f9d828604327cdc4a51d293e660a4810c9a9716b46a54f978b3216447004c99859e32627cac5c10cce193a5b8cdef1bda01140b58bc296b32d645d08b709f2730ec4ea4f91841a07347674f8f89762d8c5d68bc89aa30dcc6a84e838d322ffc38b8db0963f043458f81109f1b1a947c6823d1d0634fa7c6c6a504f23844706810118bd3a0e62f8e829f17318c7704d7f867e0f2416c8e9c9c6309e47004e4f80fe2fe46d64ed39cee3a526fbc6a31e8637da655ccab1da535f66558d7c9e9b3d347274bf199562fc2672cf4d19c92fce5f98e309b073c046c14c3397e63c046198d7f138531267808c489c4f2fcc6198e27124d311e7808c469c7b3c0471e4bfd97e62ff2627cbf3189d35de6198bf31aed38ce5f98e329aeb2fcc7808c331ae9399e6198bf31e02399a72fcbf31866397a712cbf3186638926c5cc3317e63c046c589e298a330cc5f98c509c532fcc6198e289ca730cc5f98e27124130f65f98c33187931165f98c33188931365f98c331899312e5f98c33189536165f98c331b0a23ea621cc41188538be6558e2e97bf32ac5ef4c2d995630b27a7cf4f1ca539467a78e5098233d346084c2f9e9a289c6174f899e9e292a7c3cf4f14993e16199833517893e0e2d38dce9f03037c0708bc29eff34244894f0b89063c2a799c6571e653df634d8e030e46355a7bdc6e91bc93de64828135120d3dde0c9819917853dd635283ef0cd637227b9c3090aad385e350813f1c2d3dc6419837b10613dbe3f883310fe53db674885c119f53dae5fb83a502293da605580a91a993d9e2e08e910bd13d9606b86a09ec711cc5e44f61889637426ddc6a1029e01bc6dd4f5f98662fcc4518c3c9ebb12ac7adc5ad0b1d3d66024804b1a6d3d5e16982c117d53d566c989c1134a26b26c3c49d09422f127a5c079027e385a7a9c5b70b5a33a2620cbf318823d4c4508f511e96361a7a9cbfd1b0d3d46790888c9e9f291c2e38a4897e721545fb8856986730cc1688bf29e9b28ac2d48a289e97313c7194f49841a081a5d2cbad174a1552784c5911e112d565aa8b531b653d1e6dc8b5b1b653d161bb83790d613d0e38a8d029e832eb45d48df69aa71a645e482d71aa53cfe34c8373060a36e2669c30b19a53cf624386089e77035c3504f39896a2ea42594f3782fe37d276fcc831dbe2f2279acc83179211c425d4f338b82373277bcef709753cc63338f1e9d9713cc7654f2f850a09c25bbc0d70d413b962a98ee50aba2ddc5e44f2d8cd63cae18885529e53297c5364f27916a03c445b4d71920a107c4834c0b9146315a625cc4b181635c2792c9ad13813c8e45a83dd116d3c8645a80e7116d3c7e6388d07191e11fc1838bc89e3b0c345e24f1b8ace0c1c2ac4f1994a6297a78bcc5318b93c5646d88e29e27241421189069a5328346948a0e9e2302b45e34f0f9c0e2e3c6024f0d9a062df469b4f0b88d237fa784c47716c53c1e77385529e0b068c0ce8bc29d970b343148eca9e0727bc4f94f0192d611e44b64eff8aba2ddc2a94efd88ea17b277dc3991bc53be6335831118022e3c7034ef78e2212e277ac2d9190d3bce23d855e9de32fbc34d4eef940a2852776c30f17893bae11286989dd3094c1224ee7830237d2772c47b0aba2eb42754ee39d9231c42ac4ec98e360c247644ee1841a07f276fc471096d2d866e88b611ba53b763108c7c9db7295476cca6114dd3b5e1128c089dab2f9c5e34ed39c5e30b46618e2d18a6338462e4ed196ba2d9c6d74ecf8402) (ReplayFast.packedGroup 6 0x389e7138c58a0c71a64188866d1e7e36e47a38e9120c6181c1d5910d88fe3542885cb9b0bfd442652e8a511a563b62883cee7202544166858e2aa19f2d348674f6f985a2fc47b7510388fe11cc6fe4f17a1fe243a5efca53185a297c5ef8a6d19863c5a880c833014e20c271ad0171c69405680a8bc4a1ff36444784e639cc6360a854c60f08fa181a7afcf0114c1398e6708e629fcb0f947f2504f939a273c8278f5e9d070b5c7414f939f2642a287ec9c121e543ee7a180791b1143e67e88d09121d43de4948c5aa1eb22fc85250f393aa42a2878cc1d1d2143be0808103178543b60a58ddaa1d7401462c908a99a70fb466950e98dda3772873c10f0dba0442872cd0b11c933866858e229b6b0c146da4f179e2e2fc46cecd9d19c1438e4d789c0a1c3275485489f2a16b195c85a4d71a10e2f646b84fd191ca3f42848cbd91add3f464778fd111f2424286fca0119c943764928c58995700fc6f34e299c52360a76cce551f763b6465550db859612d286cc4750cae3c3286bca690c2629aa7f2c3ad1fc9435680b8bc505b22faa788cddb01523c42869c307191d2f8e0a3821917c539a614082751c2139967328e68a1a311a47d150cf969231c41838ceea19b1a642da83111b71432e16483751c31432664d9012a18f11fc68350c59aa238627b9c5671ee542fe1f690bea18707640ef8e0ca1832e0c64150bf861e405284ec32d066e4272738c46d1ce142f61869012a1773d3472a4f6f97be36747b7503f8a1240fa85ccf3f1aa542de0948d5a99a70bf466950b588ea34da859c47320f537fe23684831bfd42c68068fb69b6b2d3c5a68d511b6a1c4c79f5087920a421c48350af9d22181c67d847d07562f22856c3ab19f53afe35281c91d7d399e7338e68a157139c38984ea962716b45894c3385b23aa27afc4fb179135b62438d6c9edf330c6708f169adb16d4846c3110cda404a716ce2d19c1422e845908d1ad942168428f6f1ebd32ae8468caa9cd3422c734502da10a3dbc8168c329c4f3dbc8428e269c8f422c7234ce7a116339a6bbcf6f1aed399e7b790851ccd397e7b790851cbd38967b790851c4931467b78c509c533dbc8428e289ca73dbc8428e52987b3dbc8428c3c988b3dbc6224c4b9ede312a685d0851a1536168428f6f1b09310e8428c429883421462088d911d9330e8468cc299c3423467050a9a1162792853d08511ad429684288d4a147422c4f350a1890e181a706c6a51c1a1bc46de509f8cde404a84ec699044a07ea84dc1fd21331b541024dc180a2370284bcda703f5362e34c832d0b6a3b0c6a94d75a10a422c7b78d751cd23f546c550959a1223ba849c13901f239fc6c450919222236c711508f8cae01243514e619cc231627eacfd513714236558866f1565422e4ef908b13be14344f0508b8d4607344f0508986aa1c3c1ac4eeb9e860cb47758ce8a10f04d40998bc6a10b232c84088cca107092c7454f7f8d3e23c447e8f7ea10303fc35083f101f61a7a82cca5f1422416283fcfbb14c141f625484ab178941ee30785ea9d4f034475350799cc6360a83bc60f1f4d41d646d8d0911c63f3a839c22500e207fa838c22500e2080a837c5570e7a1552836cbc51f8e37fa835c5970b5208125fccd331ab531366268f6f8fe21fcc7b78bf90d31413647288f9209941a680289c4a0cf08340388200989b31346258f7110394196188855ea0c7180c39b8604a0c3035406d8c72a0bf033c350505d98b2243c492505b883237a282ccf8914a531668168c589b0740b46c14c5ba05a316a71dd02d1c75305e8168c169aeb40b46ba4e67a05a399a6c5d02d1b15415e10a86a29a3b129c68e4edb8b420b3c1a84e458b6a36926b6c9ad138e35b471f89e71c8a27d47248a051e9a285472a8fed1db632aa78ac6a50d06145c6e44c079226301c6c88f14a0ab355432c810ca0a719b41879012a08b188c6af5047a08e1d0c8225051916a0f8c45b504f939a13fc4e7504d9a12243a825c6230bc13f765b08fdd1ba541262b38b730ab52f8e13b8be2a08f14e429a85e0a08b14e429a85e2a08717f43a185fea0832bcc5768c72a07f195c7ca4ee98dca3ba281ec43f088e1ac27dbcfb70d4540ee5ec8bc8a07331c48058309191d40de3418cc11f2931963518c6505fe402a7dbcfb718c940363518563201940d63418fa4a06704bc09486aea0630eb46f1502f8d4a14846e44f4f9e9e1c3474d502d92663d044984e339c66228c455502b83923b82814c3a508ea409e2f087430bc540965b28bc896470434591810ea04701240a1810d20431bb4085501f86223d1a80ecb311c01406e0be8df49dd308c47744c159f7e305280cc5e50e5e17a280bc33b067e2f1280ac2fd1b6d404e2a9873b0aa9384e2db85ad04092c2e2c484a303f92c4e2db85b503f601fc34c4b11978e34cc0238b1116262c2c7095009831e4022808c455065a36e2807c51d192140362398df6a01731c45e4847f0ab940261058204987f11ac75e4f4f85fe0dcc1ab4f638cae3a447b38fab07463d8a6f6c9050266241a6f5c6a31bd61b2c6f64e3588aa362271cce391c6a241448388fd11e21bd44774c498b2214442c74f8786a62de41a84b6796ce2d746d84ea18d323a8469c4c2f985e3e1a728cc2f1ca1316662c8c4897fb2ff44614e339c6623127c3cf871e9d)))) (q (q (ReplayFast.packedGroup 6 0xe7c1d18bc91da22db42c78fa3085645e25cecf471d223e9c7578c77173945e67ab8bc496db0e7c83e4ed18b2614c47684ea39d46187c75186610bc52e7624390129a6f16bc69b8311192e11e45ce83410b5e34dc18881a1192e083c8308cdd229e31dc5f684db20252e762c8862120c2337463b916120252e465c88b9d1c0934de2d7850503420d0464b847904ae1a7c07c80d7207e34dc0d08257036a091269bc591048a41845f7862319ba383463b8d551e3634dc68185650ac2411c1cf83a31f1e402c2c48d1b059a2db42588ead1bf2140c22c903ca2ef0c342a94d1d9d5a34742c74ed199be3e9a765d075111a302a5b4ce911f4d43c6305860d21e140fe0f081db1b7933b62988c7122230e8c2f04e7fa10203e473f8eac9f9f238c7e790dc97c709245f14c0b98aa302c8525125873e178a5f6c45517d92cbe6428fa2965b2cb459781bc9f5718941224f3187523bea60ec0db21a1325e64b8c1d1e620cdc2ca8511088a11e4595823d1f56449432b86110d3e3a6434c8225004e369c8888ced05920e2c70c4f31992e307419b85950a221a0c22281a104ae035c12280cb17de3a3c65f83ef186e1a7c7988337207d3cc634c8225004e37045e88f5d19813a6619b84451d32432c7484dc18d32036c06a8bc31b4e370260ecc97088a068423c8c1d1656098c11e909d1f56184484b869921963a447a785a9040a16dc2848f30983b068423c8257048a41843118c1d0342035c64b844504ae2fbc830909d197e0914065903e983b1a6484d85a903620b3c6625097844a425a5a8cb4d16a20e8c7ee85e0a07f111486586230cce1684167850919b63a6c66a83612015434606a8bc29f53009c11284f50379325e64b85090c423ea42e38b2b04c608f46548eb5073e195c341847921a23e540d9913307f216b434c8d1b068231227d4cc970342142423c8257048a06d4868c6210cae16443418f9507f20fdc68d84b321a20b1c62c4c97a0c206842848479181216dc1128699192e068460482250d3216dc284847901f23ea431d86390cfe19e431a8f1b207e2cac11e825d1d6a3e9c76791531d22183431081b30b46365c75b82cd183a32a47ac84b117ea2fdc6938f9916d22f6a81fcfa90c6a19e433f86390c76068460480d704ae068412282250c4632a41cf85090d3216dc78d847917de454c68a903f1d95325e34f866b07de0c4422a8f0f1e36325c7e48bc91e860b347688ecf0366168c31084b097b711440988bdaa07f3fac19d8e8717e93ea60d08c091f52089428486990b6e199c78d84790cae170481f862107f20fdc7658d149d433ad463a4ecb8342095c12281b51b0e3b2a68ad00b1d2234527d4c0f90342302411286990b6e142423c85c7165608f412e825f1d6a3abc7d586671f2a18847678fa91e3632a47b181b30b46365c5fb82cd1eb215842588f99021a2d745b48dcf02863a842178f7ca2eb17347855173921e316a84cc6070e4a180a88cc69f0cda44628b8d171035206dc84c5171835206dc0fe512fa00a44ba8b7d09b0d3145b62db9012a2d70b2c1ba8352a2d3113c70551678622381a600c9d7214545668ac8698971341e46c8911c997b32f45c48c00a2cb11d4259516388ea12f28b0c49f098612ea732c9b9187639928afc20f2135449e6319126a2bb0fbc6e64f37833a3cda8adc5590e66155a826c9a5209945662da90629d6f198c75b8d9707f6411a8abcc8322053f3607c8fcca1ff398487f8e26a2ab3c347c78d029823284460851538c32182c2f55083832e420a8a8cb812111453e0388b0ca29b16dc624514ba00e27128a4ca131821451e07c823d1a7e31cc88b4cf3820e33ca8a2cbcd1a7d338e38d8ce29f373a5c7cd8bc4a287199c63b8cc8a283369c58651258cae4492692c8331a4a20c2868c5c321a144fe0838c7aa27b11b47d14de38736378a62ecd550cae36f2850c6672141330e6618c5ca2772e6c2f051398e663dca89bcebf0e06332289ac7031b7944ce0c78b0ca263312c62b512f938a44b64eb90a6a25727f473551298392449e105909a98f331cc63c4cc98392332288fc9a5223d44962e09034a24719b42439042a1f3236c4718e2b21f144865038a14a23f360461d90f2a23b236c7129079212a394a70ac2791c29391e2b3855a988f2d345a48fb6a17f0ccc85f5059a0b229b279bc1d31e6d424e7a19081212536d66da8698982b2bbc5788c14986712841958c329c7738ec6234c17982e311a71ece3b1c79314e60b8e3c9987330c62950a3a146391a7e8d0a313ed429e85189f497fb2ff48534e339c66429a62dc92b18b5429646090a4a09b413434f50378a2e40da71ace350d4142767a1909c9a8f3d046a350b5a16a1a8a6ffc5c31bfd436686c86a29ce3141c7384e699cd21a92775c3371dd5404680886989cfb2bb473e4ed396823b4a7f2c5c51fc935fe2508d7e98470fac2e283ad19ed35066a08c229e2f3c5c7e84eb7841a3ada875c5911eb541364788f7f209a24a44928c5b21d5446e13c9022a2330eb47d65117808233ca88ac1c9041a3b3a7d6c69f06223eb26e0c0531b7d360e63b90129a8b01146a24cab809e32aa729ce531b052c5634c8b151b81432663b90c8a227243c7304f179e2e4132888cc711d220bfc2a7510f93fa2802881cc711d22440c5e44c59998240fa60fc1c9183d) (q (ReplayFast.packedGroup 6 0x441e6048c750b6e441c75a4b798342095c23a8fab0b420b3c6624b3b9896313440d8ed7100d431622290c4a05318848144daf9b621c7c6d7504d8b420b3c662510d888a443272dc621073e172c6544ffb8d4a0fbc7fd50019a6602bc8194f3f9e7e40046a7510d9f0a37e2808c0ed178d3cfe80086a50e563fc27fecc37029a3ae269bcf2320a2402a5dacd070c0217f45da8bf4a16f052c85b4dcf8b3e373a624c3410b5e31226b1c56118e20b346b14c499a3631227ccc0eb01d21aba810d0211f31353e35285091a9d373e33c86551b9d30362538c0c9923324480b4eb9888a0cb465f50279f56198c1d290269f5308142db8c8e97c32d846e9900b17362e641ed8bf517c21ac2615c6230489434606d90d0a00341848004b2d873e374264bca75185940060d09000964b137426c9098a003400434c8b25165608f464b8231004e095c5964c3598ee3aba613cc23217e2f12697c2c91c322d947be4ea59d4a34bc17f8fe0965b08948a08b2d03ba06ac6138c35037935ee1079140992f400434c8b25165608f484b85c708f218847508c97164a08c480086991dae16445958621004e11e412b8225165a30a40bb8d7b18563ea424f84ba992f11142d082cf0962348c19b8c971f0e3ae41cf8c1b17912c960d090010d322c9412b8fab08f216841678cc49ac734846ab4b25804e095c112824501aa06b40d881bd164a450281fce051c121ca434f4d1d850235326cfc1031a793e6e1a483471f3536fe282869900e215748098567193636fc6cf8c3702aa31b434f8bd71a3a16247c74ed783423b5a74cce0d1b7a1a7c22a8b909d8733541618e96965340345a88fb6a003400459481d518393fae7508c711796323c7f583071d22440c6af839f178a13047d14ea1874618442f34c35985630d40c2500188f240042ca8ea10946064475e4c979a363af2750cea12002165419684452196325c23c82570a0a16bc761869f01f23a6481f85c71f4e3abc63b8f1f074618842f3503f88f23eac66e903f18ba31dc8888c649d8716bc2828595065a111486584790622334c74c8c8f184619b46388c9107462f141618cbb0a72411c7d385c71f5540066b68ea10d3e40040d0823d1656425c2e38621065a111486584790b6a3b0c22884591ac63d3c2b383070b4a166c6478cdf0a523e9a6b1ce911f4e179c75783a318ee2f248818f1f174a14b42948d629d870cb422290cb1d863a447d385e71d5e0e7c1d18c771e3e31a42968529058632ea800c1a1143a3a84196844521963dc44038c97153e11e412b8fab19ba400452e8d37192e337412b81a11f563a841968445219611e422a8671172240fc6de8c5d04ee3ff484d82050b6e3cfc74883110bc2404480983a3221934de34f8d0901f2383481f8c5d13fa09dc4f68d8f18ee3ff484d8205103616dc69b87430c22183c2f18f1f1aa20e7c72d8c689a6f23c46268bf31c66310471b8d2b04ae06847d58a5108f217841d288db14ea035c473891b019623f444689131816421487b8e3b1a6e413272dc2c31c313ff67d590cb08f216a474d8e910bc20e8c5e4824517b2032c0d88ffd1cb608741278b3a97232fbc5b35001992e337412b81a11f563a841968445219611e45f7828520021a7c22a831116ce40fc6de8c5d04ee2e446388b791bee141c78485b7040a06c41224f098622404c06b8455065a11146d68fdf0586386423d8d5096f33eac23c8edb0b420b3c17f84b117922f645d28ffd0b6e396c102821d049e09140658b3a96cf420407e8dac97230e8c5c885e09d4335b47504b9d86223d1c3368f1b19623a441d185e11aaa317470690811f9144ce5ab84b29d434184750913316562e7411e8eb5222a27b40d082311a5629742e389a50d3e035c48d80f911e229446c789fd143a325c54f84791812425c76785b71036084c6258b670e3e2de46ae86631d452de640d8c4b13da08c46958a5d0c42269406b891b14a2363c4fe8a9f1d6e3a8a5b3cb9d034244cc11e8b2b212e206c6258eb51d9e084c60485b71d4244544f682311a5629742e389a50d3e035c48d88f114a2363c4fe8a1d192e2a7c23c8b671a72198c7514b67973a0684899823d1656425c40d8c4b1d6a3b3c750911513da08c46958a5d0c42269434f80d7123623c45288d8f13fa287464b8a9f1d6e3a8a6aec73b0c42178c7d38d5d073e303c6348bcb058e2f0c25984b11bce2d5c64d8db116ce2de47484d398a0e18842f18fa7073e31a480b82c7096612c45ab8d389d4734245f98e3311b6239c47e891321ee40146208e3718a629d484590dd20ea302c065888ca26744cc0ea81d3183944ce6958c970d3e03e45ce903f13da3a8431089a501ae246c68488f114a206846c789fd143a2a7c6048c7b18ba089452e90291036236c6258c4317e638dc7198c5311ce23f448990f7200a3b2e53a908b01963b2c86e4ea1973a068406d8ea104ae34da750cb2b047a3a8269bc1b504892e768308b9d1a6e141486785af226618842e384791d4616247848e911f4e357c75783a318ee3c7a751c5050b5e16441a0849f0b1d2e766b6869ea26734dc11e8b2b1d6a171c0d08479041e036c69f8c73020601046f38207193616dc677866d090e404a677c1a1041e081c08180411bce326c2828cef0ac2158c2b290cf226616dc5e683410d3e2e7422884591d46) (ReplayFast.packedGroup 6 0x326c63b8e891b3e356c60e8be91dce2ed27accb61073e337407c8275206631dc35781411ed601047ac8c1d08da3b9c85e4be19a0e3c7c6e9c5610746374c1ec8be09e23383466e80f904ea40cc63b86af1d1205047738df502f6404c64d83111e22356a85ed0bd178944466aa847516c609e4748911122a932c634c80cb0e421a0433d86830d3e11541888db91e8e337463b85591f9232c42b284270746374c1ed8bb2985706846158699222a3cdc11d823d04c6425a79bd1150c6a18f431c863b0cfe19e46158699044a068479f825717de091406a9061212e3b5c84d81fb1e6e3b9c7a184450b52336c75286071a0a402482283a32161341626a8d04a22b30ac34c81a1222a08ec11e9061212d445688a81d303aa3072682c5a11a09430e3368f72a22b095c0d08d9718561a641128ed7213607ec7a1807b090e445460e80cb17a2430c0d08257019611142d48d9717de142c74b8cdb05863e1c66a9103098240a2861c4450b52095c6cb8bef19b632a434f8e0d2186355423a8b28a22b445461586991dae11140d0822503f601f403d8f43213616a45f78b7918561a6476b81a1213616a411281fb1e86431c2228d550a5a38341a8869f0586308c63450c7888a2fbc16790c696f3336c5bc844503422fbc79f866d22a619b42228bbb18ba2e44877845717a23b9c7528c270c020b0c1ff8f6906a1454e60e80cb1dce34bc7b990b296f31a7c70690c31aaa403462390b2995311143368c271ee60b0c66a9103098e40e2814c4cd17d5365e311824499b7032c6974f698a72155a863cf872166032c697511598561a640d0822503f601ec79f8f37183930ae61586350c7a18e431d81a1222a431c13186211ed1431e88a8c2b0c7a18e40d0825717de091431180cb088a0cb48658edb059e0bfc66a90c69ed3111419690cb21663da466d5115985618d431e86390c7619fc33c81a1222a08ec11e826304ba099475a8c091a723b3c2db82131b2e3c6c310902908ea32a45bc85650ac22eac7d3915316be349c6908cdf207a2f6a88ad115185618d431e86390c7619fc33c81a11e7e095c5f780d7048a3a1c7ee8c2b222a18d431e86390c763cfc21281a120c230242db8f1b1a2a06ec6fa4d158342095c8308c090b6e3b5c06a82450c46036c60e8eb521de34f464d8f471a293f760d09061181216dc78d80d50196188c7ee8eb51dce341c2b2856117c20e8c6b14fdd9fba3b3a68ac4751a29445661586350c7a18ec33f86791e8610cc214911504c609741328ecf1b2e084c2b38621195240a423a8fdd17ee3d647ce51159e8610a42198c2b0c6a18f431c863b0cfe19e40d08257048a188c06590611b423b3c2db8f1b1fbb365c23a85650ac6358c1d18fdd0bd930ae61585c7222a111419690cb047a43140eb8c730c423ea41678e18a18b30ac2e38231222a336c222832d219606848628cbb1a1e18845d550c599b6111419690cb0d3e11543368c23062243147b48cd31d22032c86383a307563c3c3008e05086212145cc8bc50586380a7d4c37321661cc42da8fea9a1f159c1838d0f1f512eae74890b31abe3abc1d18c77218d32ee3109125a18a0e7c222832d219644946af85291e9e3a42863cc71218e2f22862c445065a432c63482c31c320dcc74890c51f4e14ac2938cbaa18b14b42948cba99b7111419690cb0c4211d42d082cf1db63a847a78cdb096243145d590b306ee0de45d185010cbe2eec29686b1177e341a88acc2b047a08ec75a8d3920c230ac53a85c70c4208c423a8ea1134a08ec11e8eb5222a27b40d08d8f13fa34ac5288a5d153e287459d8ed718123b3c5f985b7042638cc6208b791a12035c48d8b551d6e35b446d88f111ce38dc75188fd18a6365c7ac891318e243dc1668b5f200a12c48458b5d21ba36bc83a8c9b181634b444680c91a7d357633190289a73068406d8c7496ab03e423a89a513da34ac5288b5511e23a8c69c871f1ab93a8e6c789fd0cc63a8a5aac50708ea188422a8c23062231a480b8b5522662fb25bccd6d0d3d30ae6158b7920c2095c0d08fab019611141968bef1d32355413c900d059e376a7b4cd0f1e3616dc1024ddb865a111466a90c4985730ac0e981d5183930ae6158f3f1cd3337463b820f034207f403a8c090446087c5f180db04ae091460e824701aa37d40bd910719360c4434f80f91cd240cc6a68e891ab6324c0a080e31bb602b47b48bc69857095c0d08c2b16f22fbc23a8ba920c23b2a5d4c445065a16841678cdb0962032c8308cd51d3235446aa827917513b2e23a8a511b1e27f412b81a1185626945bc8a9f143a2cec76b8c0919ba2fcc2db8c771c663104765847508aa0c446118c9117393b2e34f88f11a12383406b82851c6e09e448d8a5d13da314c8138d2b11b6239c47e891321ee40147654e7d9cfa44fc86850b39d2217a48598cd096f3142c39d825703423eac0eb8bef19ba31dc5bc80cb1ada1a7c7068d551d3a075c6b6869f1c1a09dc66e828301f239a45bc8c7703423cfc12b820f01b630240fe821f00ea091460e82471a9a03546fa90331d120504883817b19363c4485b4e9d888a0cb469791251d2e1d0c12282c319aa374486285d108fe37f40db85a1095a081474e85b719ea404a892d0b3224a0e8c30885e8a24b0cb48628bc905863d3c634852722493c4664980e31e21))) (q (ReplayFast.packedGroup 6 0x2c640858b2116363dea63bc56b0ae21ac278fc46b1f45434e2d68d0097f716b46634c8f981e012464c4cf19f6633c26fbca131f113e861f48fa0963b2f4c68b4b1996322c747bd4f179f7238045988bc715ea2c3c69a4df18c561ac270fc4790c42178a64fcc85178a327c70f4c8988ae32227dcc6a31f7237c2603c8e31efe23fc6034b07a00607ea582cb05160e07ea6c2cc4d17e622ac87a88e51b0a3c5c6854fe1846a08cc75a51259b4e35128a7c20d229d2ffe34e80cb0d3545562d1820d22a943c634c8e9121e20b5c5ff509d9b0e39c27fbc4f31fed43fe71290fe9ca723c472950cf8b6a0c1c2af4e61883639d2732c9a51cc936de1818db69d2b120c74a501195d2317c0228de69e4f22d445b869d1e4e404278ac6a50cce3c5284fc487213d42560e4902e9c4f06847754dbb8d4204fc0798dbaa1f312a47da4d0b989a2fcc45590f518ae342c87c88db1c4a389c84a8e60a2cb18848b251078342441a875c49f21d537066bf8bc49f7f3efc5e14cab990a40c27dfd0ef1f7e32aa888c3371d1d441e88391111a9d39be23990769e7f339c7245107a20e1a7c79f8699004e0554737823b044a3702737ce6f219e441c79f8699213a1a7c07c844504ae2fbc7d580cb1a5e44947f085c119de036c75f8c7318ba0b3c6fb4fe1a19e39bc22291070d3e427479f869904ae2fbc89280cb1a5e3eac07c8ea519de036c6398c5d21663f848948c8f2135376e2d69012991f16a4858512584ae075c282917104893cfe867909d220e111486585b51e7e171c11e8621224a323a79fd0cf0b6a111484e90cb2222095c0658f3f1f562fbc2228ddb01ae2fea79fcf3f0ace434a84ed06121393cfe883869f01f2111479f825717de3eac0658f1f1ec63afc67780db18e6317466e8df718ee0b0c7838e96991f3a94638869f191e0c1c5e48bab08e63fac6394f1f9d4a31c478f8c8f18ee199c1838e109bb711140eb91250e76142428587431d2e33741618c771c32376c1af836108e611fc5d28dfca20f441c8888c490e523a3a624cbef220e111488880d717f5441e830909c9c2338446aa90b29cff08fc52e4d03873e17142f150cfa19e1a6473780db1a0633be5778af31839340e1078c73229d433e73780db08ea433c2e3823b047a34fc75a8c731a0635b467750cf9cde036c8888f3f219e2f3459e8b45061a316473f8c1d15e6074c8838c7719b9433e88890cf1cfe396c62450cf9cde433c737825722222fbc8498d3908ea409c3108be31e7e074c7738c090b6e087c111908d0d3e091473482470b82322c81985e31936411c69350cf9a062bbc60e504784b6378269cd06118b9424e08090931a71340e75a8d389cdf188423a85a1059e331273fc5050b22188423a91111e7e0d042d7858f01ae39fc8308c5d1d7e383c7378d0318ee411c783839f1a35373e2238dce9a773ad40fe4b759e4641445e44fe18ace165428282ff1fc22dd42d68c8ea09341242b38d3a965b3a7c5964ea5874618446af4c2b889e2fd289ec5c322793c1e5e6830d1e0e30726fbccd51ba231c42e88df6a0433d048105111a2221a943958ff09f1f11d432b91651f1e0b1c73b8fcaa22341848888c2b0b0a15f42c085890e421a0433d8ea50c42444411e823b1d6a171c61585850afa16042c481a1219e08946bd84871e923b1423a8ea118e24554680855d186a1a7a867cc2b0b12161488885c7227a1a648678d6d0d3e2eac7ab80db228a3a7a7abd111185616242be8ec501b634fc5e680cb0d3208f411d8eb50b8e16043908f571b3e33bc64d846d1e8e2f142128eda9d4b111475286210b8e357c1d180cb0476171c89e90c3088a432c7a78d6d17561a7a861c699004e089424390c30d3e05546e050c3888a42fc33690c31d3e34bc8054edb873e2d82888cc2b03421a0c33d86810e4216242c0857d0b0a095c6cb911117de11140658edb19b632a460e906101aa036c1228cb1004e08948a081af037a12248778fb71b7932c65e6825717de1c842228cdb0196365c34c8cb11e9e32345d58ec31e3d32a60d08bef019611148308f3f17a23b9c654869f1c1a3ede6aa8cdd04f231dc8068fb70aba311c6e94edb9db60b3c7e082ff19aa355c79c9024a22330ac0d086830e4216242c0857d0b0a095c6cb80d722222d8c60e9061229e083c038847522c233748648d9e96c70684830914f041e08940138f3f034237d40bd8ee708ea2d8c23a8c0d19ba31dc8098dbf1e3e0c3474b8ea0a2231a6461581a104ae418406a80cb048a365c5f785850afa16042c487210d0219ec3418f3f196238346aa90cf22223d640fc8eb517a23b9c5f0906103423cfc06a8eb51bea05ec7738247041e383459b8d551e8210fc66e80f918ee0a0c6838f110ac215a40df8bdd19be02148008f6b08ea412a5f0cbe11eae2d841cf8bc519ba0c346c14be197c231dc66e4f5984ae30ac2c4857d0b0a06845f78d9701961a0c83085811962383479f82450d32433c888820f1aaa1c84103821f04463d642228b51048e383459b8f1096a330745e68c8d1d2e3d5c78f847516a13d660d08c2b04ae41842c4857d0b0a2fbc6cb80cb0d0616046588e0d1e7e091434c90cf2222083c1038223043e091c59b8d550e421a0433d8d6d21663d5c7ac8257048a383459b8f3f1cfa1a6421f84251e8e337407c82752066) (q (ReplayFast.packedGroup 6 0x38427fdc6a50a3e3fea832c66d20c93ece03d8fb31bcd2c6e3338b1a9f6f188476f4afd86221552658c69d034a434425181a1190632c457e8fb720323fcc25181a1190632c457e8fb7203235547d386570d4a040c89a4fa7894606840cb8c8315fa32c47db90190d3a1a8c0228fa70bce1884065869a9bab37546eb4ff3839607547f986a29f4f355423c85db1c0216a486d4dbd889e31da7dbcfb70946068434e8c8319622bf464381a51b7a0b54868869d179a3e9c065869a9b7b2f247db8c830d3a128c0d08cb108e241dc065869a9f4f0e7c7d3846b17893ede25181971906177c2ee8baa996317e42fa84ea95fb17cc2f784eaa2d31a7c5e0916919652c065808afd1ef544960d291251cf13f8e35083371fc535260a18d48995318847524cdb883e04c434f510994ea1a9407c8a9f18f6442284bc23b212d3d3e10a8f569e1b028c01080889e973d2c35051678cd6459a79acc0721ed2e5e2b390ce985716a47674ce38d3e338c22b8c2a9d37168423a8e9b22d62e5c5e44bd797ae3b5273ac69b05863df26bdcd7b141939065a98c4e9f5f121c7d74fa18b823e8269dc20d1a7538fe71f8e411faa271262bcc4d18ad344e18885b506e12f0627884ef1782344c73a50db9906436c79a4ff79fee13cc1658f0ca18739e46044bb9915643d25d8d0f701fa246a5decbbd17622ee43584edb8c5e3bc278ac5c11e2943e61a3834921f241b25cdcb8d173633ea592cb250bae2eaa7a3c8fd122543f64dc8c3b21f93e0e22486791f053e8e1f78dcaa0ab35548478e00a0f73a4484c4fb197ee3ec43a285e6983717042388c1b20f62fdc82a50b98c1e184485c4b818d320c1c6dc8b810aa93b0628286a30a2e146c7604dd19ba21a6a5aecb5d09d53c3e34f845506223c3a781cd8f1e0545de28c917698f331e43524de38752378a68dcbc51a363e8a8a2c47117913d5e351804904f2384261ac6a507ee3c52762c69906f216ac6dc4c938256324a6bdcc77141d2be634d8e9f1ec318841d28f60a1233f6479190911e4d2bd634f83ef1f593fae34d83c71fd537461678dd09d4f1a740658bef0d35313e59e8b3f20fa16b42704ef1a0663bc2888c0d722221a82786c72f0969382e1d28f809b0b3a442e085e49bab1c9c6ea515581b61a727e5c6990b6a2fb26c6d0ef047633728b2c2c722c940d618485670abd3d2e07e8f4aa0db2f14240906ca16b08f40cb8e8a9cf736ac5e98ed4a29b3e9c065869a9b43032c34d4fa39f8e3c7a582c1a718c544ae11e8c72992b0eb464a4ee983423ba26b9c2c105aa2faa7b3cf67179143a68748d729f133e248958a129fd33fa479d869ca29f06848a74fe98d060d2428b85971eb944e618485670cd6142489c8fe8a26b1a9489a8d589f031a6c74f8dd09c3b032c883869aa29f07248a74cd78c5a16ec66b4bab975612ea754c4a11d513c4e6848f130d3d391664d8e449abb3574284823d04763ad432b826504c6090c70e85090486127c7c04e1da05634ec0fd8d990b6e45d46078da519362dac6f38bc51786396c34d80c90d3935762848d5d167a2cfc6c34d5d84863e067c0823d04763ad423a825d04ca098c2e38d5d0d3638745828fa31b4216dc1318265047a08ec75a8f810b8e09746ae869b1c3a453473d820d216a303c6f38c9b1b493e8e7d18c58960b098c132823d04763ad47c085c704ba357434d8e1d229a39ec10690b5181e379c32b8b050d0640d41a4869f1b1a163a582cb050b6e098c132823d04763ad46f38c9b1b4945368a681fc9abb11d432b8d5d0c423f2c2f1915500822fdc0fe810d027e1a848a6d14d069236127c0c23d04763ad41318bc3179614247c0823b041e39ec705820d1cf611d432b8f0d189e08ec753869a9c174594753869a9f0336147c086a09b0b07f43418e9518b1313e31082cd1ec545360fe82070d0645325fdcc9b17f52ff65fe88b51c66313c447888d0dd622da685c69f0ce20a328aac20f22a943fe87f8d0a9a5f34bc34d4ced8a5e33b269cc2311a7130f661e8d8499572cfc655510da21a1a82597cb45165d39862228f64a04f16b48134bc197823982808c10320213a562e18e949e3f170c78f50b7a16e1a7a875c50521d52fb65f686989d733ae43504cc999921a9289bd1370d49385670a86a49b871a946e5873f1b8533ae67586a499e707446794ce38d3e338c7054dcf8c4e373a7ebcfd70d4145d62899174a22f03dc88b50bf8a1642fa70dc5a91c353b5676a8a0ca253065c8944af795ee2bd47934afb95f62be479350479aaa19648478f9e9b6f0be46db50338dca0912708ce110d45371e2e08dc69e5719b47954bd797ae36aa645c65f0cc21ac2595cb2b1d6939a6333855ca11b1a948778ebe9dcf11e46624be39cf240aa6eec1a120e137ce2798df2962f2c5c5878ddca04f16dc2da8d43040134e61428fcc9dab283c7ed8ed4a127088c1024f6787463d9a624cbe71e4d36c664d85549aa31a646a88bc9060e36c26fec0cb0d352e961f486591b9538460b58e009fd71a6c1ce8f60a03b40746f7501b82d2406a5d5c70f096d3c1e3518279039238027bac66d0612404a838c20d20e13fee7fd86a497f32fe434f4ffb9ff61d147ba4b1b87d219646e64d1d850634727facff5178533ce0218cf2a2bb1a94334915c974f2e9c5d684e29643355413c8dca9633) (ReplayFast.packedGroup 6 0x45d42e081a5034e171c70a869d1f2a45d270ad08d0d4545d62e086a522ea418434e5175a2ea38542e086a50b8e0c3c34f828519b938562e38e1504aa1a7270ad0331c2a17042e38e971bae1a6c7d58df50b86171470a85c10d4a171c34e80d70d423ed474b8dd70d363eac77885f90bf617dc2fa8743220e14147208c4f0b5a41f416a84eb19ba352c772828519da0e8c66a8b991eba37542238427176e338a6fac6a30b2e2f2c66e908d047e37d474284791819375e2e086a520c21a7270ac5c10d4a171c70a869f050a1a748308cdc9c2b45d470a917506221a646eb869c9c2b0c3c74b4dd79796375c35085c10d4a45d464d85c50b86171c83080cb1d16426c34d80d50c4616a466e823f1c2a37d47fa8da721de34f46f38c0f1acf3e142228d669c2b11e40d882c71989375e06b869c97330e8c5cc8dd69e730a1407c8fa6a2eb45d434c85c10bf217dc2e38f391c2a1a8c8ba86990bf217dc2da90129e731a8435280fd1d7e16d479c4e15a2ea1a642e085fb0bee171c89b8e1521023eb28bad1750b821a942e38ddb1d821a8464a90331de2091434d8623180a376c64a85c10d4a45b40e9909b0b522bcc57691750b8e091431190330d363bc476086a10bf217dc2e290130b6e302458384451a5e456c34d85c10d4a17ec2fb85c70746304c5cc903f050a363463c515b98e2456c63482c31f0e440c25f84c517d545b62e086a51bb632542fc85f722da1a72602c6a32252072484d85a9088a0b3c6e885d1198945b68b690d120c201ec0fd4c5d98ba178264ac1a7034a17042e38c951f2a1a7264ad08d0d453e560cb81a50946032c868869b179a16848b28e969d83035c34e4ddb9bb61a842fb85c71d823eba89ace9f1fc5376e6ed85c10d4a17dc7d7851b0a0a1a8c13c91349bb7376c7ca8e971796171483e8c950d3e17dc84085fb180a115c704869d0b863ed42e086a50bf2171c7d7906f0a362e0c08181010dde43bc06580dd0d3635cc6478c6f1d0a08fc6c64e0b858e382a647c69b191e0b1c3108f971f6e33542238bc09bb717e42fb8ddb0d453e562fb9124992b170407c86a4a24b14647d7517584aa1a72812c8ef19c1416e30883d920b52e1616785970969329634f88f11a1223e48b9509da13a2f12625cc4b214a228c898500b911a44c2623cc5521ca311c4464f3598863cd279cd0130d4535de6518d76a14f27648534fd193b23f42851c9d9214538fe4eb8fd0a00f401c71f4cf9a00e271a802d0051c7d305e80289c698b7244462d50dd922243725fecbfd11d138ce71988e69c5738cc4744c419c663102842d0851c55388e8428e2298ab42144724c4d989a31525f9cc4d17e5312e6258c54a1ff188c317824495fb16dc57e506da0fa41b26c6cd8d0d4930f661e90fe9b8f371c3524f159e2a1a92649cc930d3d2e965d286a4a0ab195c82a4cab87e632aa6a2c07b1a8945de2d791769d2b127474a4f1f894a145478f4f5b893e3d6a8aec5c122b9382e34d84411c153f4e28f8fd29e6b38e479a8c169947312c5f94f478d3e23c46848f469b231a7c4778d911e8d37566ea869aa27b121c7344dfda20e37f25c4ce25171135160e58d449e173c2c06e869c9e173c2c065869c9e173c2c89e871d0d36328c1318cf9059e3ce2651c333066a321478583f70d363cc465186a3168e142489e8487066e1c743338b070b6e39a477f900b05921a6c62c8f7d0cf219fc1ef83e117e93c2e65186a30a120ccc19a8c851e162f12769c62319a9328e2438333066a328c76983ad0d3a032c67c869a9da732dc5e28d871da5328e19a8333227a3d0c0e4832d0d321a7c6a28d3919462f1438e8ca50476434434e4ca5994a2e1434e8e8b0c46032c6e8501195de4042652cca519f218bc8124f3999723ce434e4ca3890e147424e8ed2a27b121c1998335065a1a647a184a3034e44f431f842d0c7a328c8ba91251da62f12892c1a5034e2f3c5e1912520221a7c64d8c94a2eb0ccc19a86a322ea2f1472d8bfe9947072463986a3179e328a89ec1a5034e128c1968699066a199c7a1913d0d4607247ca8fa1196e2f3c7f28bc30d3e014c7588e529f2b0cd4251913d0d460724199832d0d323e5423c8b2f178a2f3c892869f18461a6c065869c9f2b0cd4251913d0d4609e475581c9032e0ccc642832d0d32199c7a18f9504623cbc34f83ef17ca40c419a8cb718463b0c34d50319e3e3e945e286510ca640c41d691690bbe17745d54f95894644f435182791d5607240d281a7032e32147ca8641196e2f3c6f18bc3224a35a40228e810d3e326c2d49031075a33f45fb8e090baa043c21190da9f2b128c89e86a3032e06940d38f1f178a33045e78f95178644946b4869f1936194c2e58cfd075a174c2eb8c211c122eac3168bc09ca701146f34be58c5a115c2d98be4996732cc358862b09d533c6107819703fd3b965ae8ee49f3f012413c8f9e983330642db8cf09f3f04047cf4b899712394a812d0330d35381e0cb8c74a27b142489e8c5896f737b473d4b7396e62dec7034f97896e12d423c8f969e73188c7454ca3a2ea2f12597cb47196e2cba5b7cb6f19452e862e18e7117423c2a5aecb5d09c1355e1678f869ba729a43098a6a988f3c8434e4ec381961a72646c5210d493e9e13c823104e13fce83c8e1195ee41446b84f4f8d463d3c8775057a0ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c2e0869907de072434d84450c420b3c0d0822520d6355c1a9869d17de3a3c7be8cd50c6a2d9483b8bc89e5329746958f289fe7236c44688ef1c461a7c34d8ff3223937de79d869ca293280471c91491bed45b678e8cb9997233da809c60b0c1a404c85c4ec5a0f23b145ec8cec9bcb201c40d8dd71c29305e60b8de4a1970cb422290ca9e5b16d428e8f2c9f6b0fe428f8dc89d8b236c34f88f11a123b127ecc8071fb1459e8b3869e9eb70cbc7ad4fd9988a3f6446d8807111a3134471869b1f6a45b45a78f2299db22344038ced20b145b646d8807111a3134471869b188a45b47da4ec599c241e26dac32d1b6937ce1ba8df29d070dd47414db588aa36d2866c69f065a43341bb83111d8a199c2da8cd719fe44646c58cb71a223bcc2b68df1214136ce16c8db29be70b5c6f94b9581ae2edc75c4b7396e642226edc69b088a0b3c1a88ddb1a1a3a7c1d58b9516d640fa6dfc9a5100e2fcc46d90a71c6631346038e3d123643dc80289ef19ce23bc59b88a31d82315c7268f4d1caa40ec4f98a011c723fb483f8a6f1ede29b452f8a531c82336c6df4ddb8d360b3c6ed4f13900e2fcc4518bb8988b236c4468c4d11c61a6c62a8c451ef341747bc88db1f6a41747898f229bef41fc5378df717bd2cde46d881d1896238c47c8699100e2cdc82e90dd17b2421c8808e229beb236c8828df4966f312c471880711f2417486e8cdb20b133be341822519dd429e7198c4098b7068403f822519d13c0e1128da719d13dfe7268de31efe3c0c7774dd7900e375a616ca5d185937d68b98df518b53e5e7cb89f29cef39dc8534be19f4235c272bd1011711413623a8621209936fe46d8e4116f63392761ca531d8643246df8e569eb344047d08bd69b7f34ac5374e679372399a864cd2b1f7541666b78e22983f065c60f4f7f93fa39345008e391bc53bd618885b5075a333c2508ef497fb2ff47bf4afb95f63b5271bc9f31fda280471b4fe58cd63f9281ac5050cda40d25dccbb91899404e229845d0d61338667090131c29435e86b8bd720b130b683f8d2b185940d624385ad206938fe61d8e3e985b39546164e4193de1a8c6728df7141a283c7ed8e6b03e239047325161880610142a94f2b890e3caa5b1cd171b612ee67a88bb89aef312c7a88d76a2d3345c6a54ed99c923bbc7a68ed8985b43d45378c2d19853c762da8f1d199d396672c91689caf38bc72b4c2d985a32aa610ce2d198540c652990309d0326e461d8e429e5b120479650fd934a43f26f1cf4d1fda395483f91699c5e29bc72bccc3185a38b2780cf011cad3b0e7808a629f773eec72b50319f76298a71cca07142d39365028e4c9c6f281450b4c43988638da620cc411c712f966218e389c5f2a747174e2d953a38b287aca9f1c5d32ae54f8e2ca10b1a0c3524e0b95da2ba48684b9995de2e62718ce310d452cf659e8e0aa2b7071c8ad50e9a1d21a7a82dc3a320b5315662a908496872d0c6554f559eaa3d3a62acc4d18a9427e2da909e9a2711541968d129833009460c4fc39f0a3f0a6bbcd7721e93cbe6738e4aa2cb16a41079164a077269481d4b2f914644c2729c4a3093e426a87ec9ad21fa27ca758cb8b1f6d377e34d82cd1bbd3f9618785529a270b5c1ba8d12a25f26944dc8c3b225d2f0e06a8bc2a07726b487e4c3f8b52082c24e8c3e98f3068463c4fc3978a3a7c7e1505b8756416a791cf2320a240ea7d0c833071620c25e0c4af190d3d3e4dc914b1e9d3e5e4d789c11f25399e61d8e6699b7241c66d890498df2d245a5904e991f1c4c16c8487199e15547988d169e9f30ec896515da2ba1a9281dd03b1e4d3f464d2911f1b023f4262fc6a30202317c7a74b839a2e155276ccfed153e3b6280fd01f0d3141be14082709ddb2d147768ccea24b19b41879124a12f2e2c5e44ced8d3622347918cec96371a942e08cb7163533be0d08ce897e32edc0658bf09857165c6154c7998f233bc84b4f9591563e52704c5d50bb22eaa885cb8d22152fae0648d3e98d30eac20a4e7b95f63c8c73d4d8d8196363263cc1a1168d3dde4f7912c95e32bcc5788f77224d43ce8798fd09b1b2edc2218bf098270cdc3418f5aa2b7064c7424b079936427a8a0c20b031e45027aad14b1ea945b67918d6e9d8326b47604c75832e31d2602c683222143968729104992b0b5476f4ec199f237926edccd51a192fc65f8869a9acf0114868504388020ffc8214bf1874a42925d2c6a50b822e926cecd9d14ea2fc267bc5c519ed2d0648e813b123539ce24e8e729eb7145c7ad4b3f967e2d046b350a78a12193a731c69f11e234247314f55a25a3d548534fcf9a123f3a7d6cd0920b938c60248e30a0273f647934d919b22236c6034b4784ae40ca877c6a521de44da795c5b51e5534366ab8d0c9eb7165c7ad4b45968a2d1c6c38e729bcf3a8468b4ce38d3216bc1a0901f88aa407a739c46b1ce52ede06e869ca2bf065c8af4f5d81961a6a57fcc0115fe428a5ccc0751f1533b68988ce09bcb44b48538aff9faa2702852c69b0c423742626cc4d214a228c62b4b0396062bfc0e18e891bc9313e2d68ee4a0ef11c483b4e41a0f23c9c6704fb5a20a417486e8df59a1240926ebc69910363dc46284f95a1ea3d446254e1599c23d447114e47860e391a77ec6211df944d689a86a09c171a6c3108e0aa2eb) (ReplayFast.packedGroup 6 0x33e4600904d13de305c53a8af91a5629744fe8a1d0d3e23c46848a511efd2c965008f589b6f1a947398c231f0a0fbc1678667088a2d3424385c10c423e0428f8db722ba3f9464184d116493e0673985c10c4211141678f81073e3e147548d8709be133470490a095f32ddc22282cf1bee1a9434c8e658c4239cc6bf916c96372c6c065869c96372c6c34e8b77088a37dc3528e6507d219641d28af905f60ccc28f8fd31d8e31ac34f8c9b18cd399682689ef1bee228c403888d18ae2c6c4fe8bf30d3a2ee47158c41134a378c48d8c53143a236c60390f7200a339c7328df70d4a2ddc7398621088a0b3c6bf916c9ccb20747ec8ec12276399482686a30d3a18841678ce89ccb40ec4f98ca114023fb46178a751eb229447614c6782aa319a7afc9ef207627cc650913b1fda30bc7af4f5993de201c6728e6d141a283c7ed8f591cca2f9c7938b889fdf29d45288ec299d308940d08ce900f630740e38fef20d63b9a58dcb1b1bee1a945bb86991ce635fc3108445059e45b258dc0cb0d3945b6660916c967b1a642da8fcb0cd6115418884db197e154c28f8e9e9fd73fac59e8b1a9bc7035c34e4dc58e8a37127f7c1c71fdd2dde5bb869c9ebf34ac7af4e59987644b26cac6a30cae36527afcf5f1cb132f634f851d197a32da72bc81d0d322bdc72b4f7f9c9a201c7bf8de3223e3bbc83c8a0d141e3f6c7ac8c491cbd3a0e74186989ec303640638f609d533a7c7548bc495f339cc57c4b4d8d362d345a58f6d0c422e2a6f9c2cb1be537de6fb905f08862fc434e505f9bee417c34d8bef1ec13e2613982811ab141be139906e9ec33d8434d4e6d9cda3e22650d10f1c7144ee4fe8e4c97272e4c89d50ad8c2242b257ac5b50d3e0c44243855508aa0fbc57a8ca122ce430477a4ef98d3e0fbc6da8455065a16d48ac8fcb1df2354c26984c905b211c4866861d175537de6fb80cb0d392ffe351904d17fd44de03d8d6896e70dcc5b94f9384ae1a726fbcdf71f2644dc351904d0d353e4e34d904d0d363e4c2228df7059e1a8c75f8fd11e860cd41998ca7048632ba7e8cf931bee1a8c75f85c7199219bc7e88fc1143a27bc4dc89a5100e2fcc46d90a71c6622346268c071c7a30ec7218ce71146315c34e8a511a56297434d844514ea238c5f68fd11f2637dc3518ebf0b8e33243378fc1143a08ec11e88a314a227bc34d844514ea369c8b58243195d45ae4dc89a5100e2fcc46d90a71c6622346268c071c7a30ec7218ce718ae19bc6958a5d11c61a6c31082cf1aae45ac662881d08e22dd46fa89fd225e3b647268f591e9a30f4616903b1c6d2fb634c881b1ee245ac62a85a70b3a2fb434f88f1194a342470a912f20d2444c4fe8ed9135a28345078fdb1b0215cc7918e28994f1a6c3108cc5194e11ac7c04bed8d3216d4243869b088a18841678db5203e2fb4809907b19f6134c7584fc18d36111431082cf0b2e0cdc7e0849f1aae3fdc86d8b7f1d220e8c5c58b9b1bd13f460d08f930d46389c44688071bee072475f823b047a228c62b8cc90cde171c52889ef1a56297434d844514ea26945f988db214e38cc6268c071c7a3f4450e8f030d32206c7b88c5519b234248b989fd200a339c8b58c2b16823f644d68ec119f2360476c8e7b171145ae34d8621059e355c8b58cc51d2211c484b8cfa99b337dc3518ebf0476068411e8fd11e061a647c98e270392171c34f845519b241ac2db8c3909be418a66ccdf70d463afc11d81a1047a3f4478186991f261a7c22a8e270b8e1a6c31082cf1f9633648ac4fd19f261a8c7138df71d7e08ec664866f0b8e1a6c22286210b2e355c7e88d6b0d3a35148684d6b8d3245ac748849f1ad62e127e8c6a31c4e1a6c78f8cc90cde188483b4f938d42035c34e4d819a5629744d28d811f263f447268ed91e9a363c61689ef1c6d37de34d8df7209a1a8a6fbc69b1bee111431082cf1b7e2d146bf8cc122d936fe6fb8dbf1a72342453a8a510d322074747869d13fa304c4518a1d2292035c48d5149911a201c62b89b9134a2fcc46d90a71c6631346038e3d1876390c34d904d13de339c6958a5d21ee3f64897903b1c9a27cc7a68a011caa38e48a48fed1cd641fc7328a6f20f23dbc7948a5319ca28345078fdb1eb215cc7918e249d1f207434c8df71b7e34e47858d2b14ba342453a81c90d36111452889a5100e2fcc46d90a71c6622346268c071c7a238c31082cf03423a3c112906b11e232946ab8353200a27f434e88a3220e316c0aa802718ae27bc48d8b1519ce2cdc79189ad1d82398c7268d811f2627cc5008e391ca239546628c1308e228748a48e6b17de35d466a8d6ea28b2d948a24c5b8d32304c62d4dbf9bee36fc34f84550d362e5434e4dbf8d3637dc2228621059e39cc6df833316dd36fe6fb8dbf0d321a7406b8df7182607247398fa70cde1a7c1f7869b0c42308c11f8ddb0b52426c0d281a7178607245e6807b1ad2346470d8c9b0c7a331a6edc69f0d360b3c6ed8cc50946361c23c8bcd01b603547fa4b6f965a3e126dfc6990d3e29d40e4869b088a294431082cf111a29746958f0b184619a47478b45209a41dc50e89fd090e36fc03f8b6f0b52386c7298eed079235cc66a8fb7061232b45be915096df121c34f86690d36111416783511bb6128c6c384a116de2c4c7f250778d3e165c24f8dda9d1f)) (q (ReplayFast.packedGroup 6 0x42ec50e90f5198632ac64b907f1fda27f47774bff9d2e2f625f8c0cb0d352fae6a28bea9ec3308c83e4ce18476434434e4d9da25a43846ce514183924502623ca5113723d3c7778fed1e4a43845008ce52062432487a8c47198536768518ca11b393f567aa8fd5225930467288e55182233826a6cd4d0d42363434e4d9d9e9a3fb472a8ce1a0fe43d46704d7d9afa36746614ce1992e32ac6614fc38a2e3f0a678c5b70b5a33c27e1c5211dc143fe2e390fe9f133e243524d4d81ae1a72837c24120de353262ac24704a20912882cb330d5d311e65590dd9a56325a8b1c2cd22c540966dd869896b744945ad4fad9b1e44825adcfe919092bf668b8afc9bf326e48a58df89843032c34d4e9b9cde3a6a780cce714023bbc7a68ce5182240c46958f011c5e325c6104e11a0ba38448724f879d1a308c6918445066e165483e8bc516a62cfc7c385411cde42b45e44d23888a0cdc2ca82c91a4638645ad907c970711141648d2f1a463a7a694cfed195341fc64b4e9b8c423a6a71cc9ed14a23e5c5008e391fda41fc64b8d7d198636745368f1919ca32a469450159982405281ccd2f2071344e18885b51a262e0a872d0e51f5a409486e502d9dde32846c7902ca123201c4518bb918a242448724ced9146201c4468c5719da1a726fccc3b1c9139364dc90e31c99392e6c78e4a9f2f26e47cb4e4d987643ca816c9ef21c1428e4fe90a2987b30f45c489af20592e665748b9897732fcc5dc869c9f2b1a746518f94992f29bc64b4cf9935e33e287aca7521e938be53a8e2e9afb29d46be4c0198023932851d0a31c99339e6738e4c9c9330047244e4ba146392a7a0cf41027e37e27dacfb50d4936d66da869895e32bb45784c519aee228c6288c47220a1a72740ce3b1d013d4679a8e80a20b44147a88c54a02b3e1480a507da0fa3f0a762c807111a315c47888db1d8937067398dc09aef35dc34e4bd98cda42b2676cced17b2338257cc69d15f23d842218bf09ec32be47b086a09c47201c34c881b1ee2388a6f2c8a30d3a1a647b88de495f31a7457c8bff1e3e2ddc8408f1501f21a7c33680cb066e1a6c31090769dd7032c34e4bff97fe3bac5bb8eab15f228746fb891b19d237f407c869f0cda121c53a81c91bae426c5d880cb0d392ec62d489a50d3a201c5f988a317722ddc46d8e33180e2ec44dc9069214e314c8028c3b18023aac07c88ef11c623e434f869b111a0b3c2228621209a308c61f8c57198a27bc7c28f791cb2355c1a9903b227627cc6508fed185e30b4238869b0c4209942e08b4d17922d946ef8f7d0bb23b6c84c4c2d94a230b26ebca7516ee3bac07c869f1bfa19b44d2869d100e2fcc4518bb911b638cc6038bb119d226e483490a71bee246c62990051876300447788e311f2287457c90810d32206c6da8dd71ee2344c7878e1519064374881903b13de38fc4f9913b19423fb46178a51185a170477c4dfd8d3a37f434e82551dd608c45bb8eab01f21a7c0818af9039243448198e8b1de22f4434d8623059e111466a8f7d1ba20e7c7c28b6708aa1a6484d85a9198a0d4c6ab91449bfb1a8c82680cb0d3533a67758b771d5603e40808af919d21a746fe869f0cda1a740e48e2716e63c0c11d8b47044a41ac16784450c422fbc6628c791ba233542e88d0c968f2d1c34d4dfd9bfa1a8a5b9c69f0cda2ddc84086991b6a3f2c6898f0f1792135c26f8b7321521a6c2e38b4699d33bac5bb869d15f233a4774869a99d303e434f82cf088a18848268bef0d46389c5b3845519d21a62775c69d01962be4775869d0d4a37dc57f869b22da30ec4dc880717e6236c85389a51236314c7218e3311462ee460390f720d2300482689ef111a315c72c913b14ea287475c881d1fb240ec4f98ca11fda30bc4fe8a011eb229447614b738c4211141678b7721020cb422a8d1316e63c3c76f4eb988aa2fbc75c516d95f245b434c4eeb95f22bfc7758b3d1b6e1a6a775c69d15f23bac6fe86a29dd737dc34e8af915fe3bac59ec0cb0d393bae3528e730d360b3c222862103423bac6748b3c95ff2bfc065869c95ff201c5f988db214e26946fb891b18a638cc7a390f7200a1a7c68488f10d3a228c5dc88e311f241744d68cf915fe3fc481d8e3f2276287434d888d209a315c4f789f319423fb4617869b209a1a7c68488f1143a27f45008e411fdd3fc65bb90811fe21a8c34e80cb0d3e38ac57c869b088a0b3c1128b7701ea03dc78286a51f021a6c31082cf19d21a727c0cf810b82199c1998b4d1a1a3c0c0e3906aa2db1a94739869b059e11143108d7f22d938ae3528e730d3a1a6457c80cb176e1a6c61982cf088a18848b64df796ee04dc57c4dc58d4a37146e44af98d3a035c3504b7796ee2be46fb8c130d493e0e329861d1f052c6e35286670b82195c2848cea95f32be434d80cb0d39343631082cf198a0d4c6ab8d0d08e213542678bc90c0e17646ef4af98d3a032c57c88a3100e223462b8b1b14ba27f45f9869d177238ac62089a51bc6246c629862116ee11141678a1d1bee1a9461d904d1ce639944f78feb14ea207446d8fd9180e26b487b8cf9182e40146008f7f1b6e3d7c81d89f316493dfe61d880717e61a744518bb91c5631044d28de31236314c6fb8b770c422c6c3528e731fd6236c60390f7200a0b3c2228e65103a223462b8fd9135a) (q (ReplayFast.packedGroup 6 0x3b4c63250bba1763d5482e8c51106620c47d0838522e23a2c2e390ad22ad33b667690b90d423a0485f866d15f2121c0cb83370b2a1414746903501961a6c5c1844518463d8489a8e9f1c3214142ca90bf0cda3e1c74b8b3f0a7a352a70ccbc50d022d4c73a8e19173e35945ec910b21fe3352676ca1d225227b406588ef103a201c5f98d8d11b638cc4518bb9180e43dc7a889b91a5622346768b371eaa3cbc7a68e5521ea330c6558c9720fe3fb48908f971fe641e472b8be09acb440c8588bc91aca13e46454e8194a21a8485c8e1d1b1e297448d8d8d100e2fcc46d8e3317ca1a7c4788f471a1243dc74089fd1c8e338c0e4908313da3cfc8954ce39236297485c8d8f1d062be43508e1d1c8e338c4038bf31b1a236c7198be51e8e43dc74088f114a226e46958db50d4238746c689fd100e2fcc46d8e3317ca3d1c48d90f71d021a7c68488f114a2363c5f885ad1d1a14142ca83370d3e03e42438ccd22863afc5f58e211dfe171c5c1853b0a6e2da25f8c9ed1e7e032c8954db5a25227b485d8f55166e032c4464ce381961a6a895c9ed103a26e46c7891b1b1a34ac46d888d166e3d547778c1114023e5c67690789c8f418435090b91d061a7c72389ed100e2fcc6c688db1c662f947a38e1d123643dc7408d0911e229444dc8d8f14ba34ac8958ce321723a0c350869f1c8e297406586a10a0a201c5f98d8d11b638cc5f28f471c3a246c87b8e811b1e27b44fe8f3f0d3e34244788487137222346268ecd20ba3d546da907917e2246c34f8d0920f223c428286a1088a0cb42e38b2d0cde3abc74d4b2d890e2cb25f8ccdd0cde2cb2671c0cb0d3544ae85d8f5520ba3b344518bb8a1072be484180c92255391e57c81c91c8e44a2741c6a10d3242e457c81971d061a7c6718c4517e1338e85c86a119c627b47418a5d1b1e201c5f98d8d11b638cc5f286991ee2206c6bb8c07123643dc3508e1d1d021a7c68488f11d9a41744dc8f551e5e37946da4c458cae1424622900d090e199c5cb8b4501f211148658f631eda2f243128b8d07523a2c5db80cb04be3ff473a8d612029311628484870cce2e5c5f88cd70b82195c333832d088a432c7b18e6f188a3db4748861b0c3e2f2429b853f171e3d1484450379fd240da6f2cde520f136d65288d8f1a563e5c7d68c1113fa2802671c6a1217238747418a510392338c50e8d8d100e2fcc46d8e3317ca1a647b8881b1aee301c48d90f71d0226e46c7869f11e2342476689fd20ba37e48a58f4d22123fb47778e4d1bca41e2741c6990b6a0cb433690bf1d063f2c6da82d91d2e42b485784c92205338e34c85b5090e0cb42828e470d3e42fc6718fcb20ca31c416c8bfe9c8f141413c85b5090e33347068e471c42171c29d8537188a032c34d4c45a1962da285ccaf90d4642e48948c4518261a825f5caf917d6420a85ccaf9032e311435086a30392082c85c80cb1b1a236c62286991e2623c4766891b0d3e342482e880717e638cc60390f713de2234711907919f23f5434d88a30d42111479a900701f22be40cb8a510cce1a8c80182790392082c52e8e1321461a8c35084450d3231148018fe90d06347c5a28f1ca147287410290a304ae424c60181bb183a097c11d8e130d3e03e433386a10d46400c13c8af9198e326c1838de102562fbc8688ffd008a358478b8bd31ed930767d58bef198e456c7458c1d19360c1c8378045164642dc5fb8be916c23db2851cd8d11b6388c83c86991ee2206c4f78d2b100e26e47cb90e31942428c7288fed1caa41fc64b8d7d14da3c647368e6715ee414488790d6a1731a6422a86a32006384c7e590b905b233f45a28f1c998f199c663900f0a3e18f43208d18988b1a84351900314a2032c57c86a3188a44a47ed869b1c761a8c0e48af9032e082c70984870d423f6c34d8c23088a3114894866d04f23b9433686a315f244a411d823d1b4e44947d78c9b202234fc5e58d1a9dcb3afc84081011dca121c611844515f244a433681c90416065c8a08b0d1d4e2f4472791251f5e41f426f90429dcb44946808d871dca1a8c3508af90c5a18ac76d911101b636b433d8dbd16e13b9689183ab1dc9400e57c9003066e307a670c1c904f238346a28ce0988b032c6224e3b8a2a14642c29134988b201c5f98d8d11b638cc48d881b0d323dc46bb8f35180e43dc62290070d423f6c34d8c23088a115435181c915f2082c0cb8e131f9636d445182d91c76121c33686a304f22be470685c7047a42b468980db16e138ee7f98cf91c763f1c50e91590b8e3afc7538b66a2b319b44f78a5d1a56456485684df209d38ee24383110cda154a827d04f1372438c6ce4fdb8d4609e40e4869f1c1a08ec7ed8d4521a13f6e35181c901963f6a596c6a11b1a236c676881d22ee2cb27edc6a30d3e33343378af9041629740cb8e131fb6228c24389ef12361a7c34c86a30d36333433786a11c7628748bb85150b0a326474f8d190d3611146bf8b87214932663508c990d353f6e24386990d42154c1868b2c9c77201c5f98d8d11b638cc7a38be521ee38ec34f8d0911e2206c34c8f711aee3b3482e900713fa2234711907919f23f54673869b1a562be47a691091fda32847778f97141a283c7ed8d930ae63c8c61e8d9c965b1a6c22286211d2a35fc1678b2d1789363634e8f651b1a1a7285dca1d1e5e) (ReplayFast.packedGroup 6 0x387e1cf8e1e979f42e462c81c91a9a34ec10690271b4a0c3464d901122ea1a845f18bcf1f3e370434d501180ea404269dcd3b0d36032c34e4d07890e341a69dc69d217231643518d3b21721a8c10681c9204e441423c9175009209e46f786a11e1639cc63b90d91d0d31de66b84870b8218846bf8f1d073e340c2f386370ca6182c63b8e689a771a6403880d519e52bae5758aed034e34ea62cc5170cce03e479c869b22ea1a8434190b90b823c2c2438c591fd216b4351820d039209e40248f071bde2cc47598cc11d5a30dc5fd8d8d21721a8c0248279041a07246f78f07166211e424380f91e721a6c8bb906d1d3e35247988f4116222c746a54bfb8d3201c45fd8d4b22c21a746498c6d183234d26a4cd49163e34c434d50d9878e0f2478e511783aa445a679ccf317c5365635185091cb618846ca90d91b0e3e3a574d0b915d22bbc03a8e0698bf1a943518c5f1d7d374634d84451ba135ce24f8d730d4a3d2c6dd8f390d3616b42438f1f1c1a379c8838591209203e434f8d010aca43aa6f3ce0d0d4a3d2c79c8d730d4644141068279009211e46f78de71eae06d485a8eb51f5e040c8684fafa2863ebc64d8e0b1ad23fe26f3c69b0c423c7c24385ad093e1a9463e8de701f21a7c8928c231a02346c74f8d17058e30341a78cd4a09311d431084872092458c75286110746171c62e51638c42320c8b191029bcf1a9475f91430b8e379c6a54e0d8d4a3ce434d849f1ae615ec282910508f238340cb8ebc9c1b35cc3528505220a1a8c13c8049041a37bc59884791e963ce434d8f1f0a323a7c2c2857b0c42121c2d6849f22ea36ec70685c7047608f47508eb51e922ccc6668f1f0a323a7c2228fd6999b1a7c07c8ccd1f12450c77b8d8d01f21a8c13c869b088a43446cf8b630236349a77bcef718fa30a46418d1702ee2f5461881f49c1b11e435285050d4609e43108e8b1c1a06d434f8c0d18463f1a693cd2716c135ce83086a4a1d7121c87586810cf6127c2d691250cda308c6808e9f178a3ebc2b08d731d92416c6594dbb9b761a7c5d785870b163ffc35291750d420d247ef8e8d041a07246ff8faa9d1b45d43508dbb0d3e0d245d78fdf1d1a1a8a7ffcdbb0d3e2ebc8408fff07de385c34e4dbb9b760d047b2869c9b771a6419b8dbaa0933bfc8a190490d4539de66086a4975f2ebc73b8c851e721a6c3109025175e19bc8ba80f90d420d243338cc90d4611d468d8e97073e33dc2f885e6990b2ebc33386a49cef19b434f5025868e0cf48124baf9e721a6c5d786a31cee1a7c8ba86a1068e0d2464281c9220a11e474b8c2321f132162c3858d1b8939de73b8baf0d460d0434c8c85039233cc13c80f91e163fe406d869c990b0d241a385870b1a1a946428dc89cef1a8406b869c975f1a7406b86a106821a641a48347175e036c10781970b0e16347ff8f390d36371473b8e8d20c22f147d78207184633dc64d82210d3e2fa407c9147216e383c68e8e8a975f161c2c68baf0d4a372434e80d70d420d1c1a48c849cef195c73b4baf8b1615fc79c869b175e1a8c0e4910508f23bdc279820d04f201246f791750d420d241a38587090e3a5c7cd83c71e6245a25d7d1750d42161c2c585831e721a6c2438349068e11d43108edd1d2e3e6c752839f175e357a79cc0cb0d3936165fb8d849a5f01c47864fb39d5639e402084871f65316674686831fd231626e3c6a50d06371c35250b9a2ea42e27dcccc11e6138c65988e309b8f145c6e34b638d4609e4022901116c63ee269acbc71a6a0984351804703e637ba7d5ceb31c6136562848d94a2eb035c34e4fa39f461a9266ec6a50a4a0fe46e44fa38cd63e8a5f7c5c116413bae3418f3aa20b1a8c1068e3096732cd459c9104a17342e4830869ca1732be40cb86a121723bac34d8bef19ba3c2c2228cbf0d3a1a6c5f784451e16199c118917504aa3eac6978af91e721a7c1f78455180a44a434c4d2f8d46142432b8d2f1d4a42c48598c710b46165424390cf22dd337657c90b90d3a032c118819704aa1a6c7d58bef22ea418412280db19ba19bc142823f0d3e38ec57c81971d0a423271dc6a31d4a38ec6b691710d3138ee350869b088a0cdc71d8fe30b0240e285cc69d01961a8485c8e1d0b82195c78586670d3611145a28e6f1d0642fc8568e9f1a5e44e45e44e83a0c236346958a5d15f2065c35090b91d06387434d8f0b220e2d145288657206e28746c7880717e6236c719888d189a246c6038f51225227b487b89b90d3e31144788b371eaa3cbc7a68e55103a34242e0909b0b522e0c45189fd1d8a38e270ed0b91b1e297448d86a11b1a34ac4038bf311b638cc70e89b914a2121c740866d217e228c5dc8c071ea243dc67681c903ae420c4f68f7313fa35b434d888d1e7e20742228c2318ae42447088f551dde30447288a011caa3e5c87a8cc31956325c83f8fed143a3a342d690d31a4644d474f8bc51a6e1594638867b0d0239d45c483db1a4933b648d8af90d4242e470e8e8114a23a0c6c78a5d1ada33b435090b91d063a046b6881d1236201c5f98d8d11b638cc57c8e1d0cda228c5dc8c0721ee3d440cb8a511372363c52e8d2b1a1233844f690bb19c2032c57c85ad1d1a14142ca833701f242fc3368487032e1a6c5c1844518463d8474f8bc517962d4c59f8c0f1f663fe469f8d551d16)))) (q (q (ReplayFast.packedGroup 6 0x3d346944e559caa32a285cc487217235cc7a58e9515d2420407c86ef02061a7c611866d1c5e1a8c106804903923b841028e131bde426c7a18699203e3c3c57e4ae99d2a2ba485c8d7315d641343514e2f890e38bc85c8ba1178a414c82481d321a12bae85c8b992172072413c8aeb1ff13a5657489a51c5e42e46b98a1d1b1a3d2c0d38e951d562bbc82686a29d5706844dc8eab034e06946958a51187645d448d90b911b631cc75a8e79179a367c5e28e971936308c1cf869f11e2342463d91171886297434c881b18a6390c4518f9517fa3b3487b905d20d23c946ce8475213e366c6ac4d9d93de367274aceab034e06942518621090e42e42358e950b8639c476e8cab1d421a8c106804904f22bbc8a190271bde3fe475a8d171b62367a694ce551a5132a66548e2c95d342e46b98197041e2ba458f8e930d3207f403b8d3f18be3c3407c8d6d0d3d3a4e85c8d73163e1a646558f2b0d3e03e47494b1fa172036c58f4e2fa17238bc34c8071103a2f2c6b98a1d1b1a12846958a5120c23b5c8af91051f1a27b479091652136080461d89b911b6328c7198be522ea246c4d28c531c8629442db89fd090e363c79f88a31e9a3e5460390f7225e311c7778fed22123eec34f88ef1c5a3dd47668c9720ba41fc66d90669e4330ec4dc8d8d11b620746518e3317ca45d448d89a518a6390c85c8d73143a1a6c4478f211896301c87b912f20d22cbc8728f251c9643847a68fad1fda3eec7168c9721be40c258fd15f163e3a4a597c81d165d419e6588a5c9f1b42e40388aef1f1a3b848338be31d5616dc5838c14a20b42e48af80710d464414106804904f22bbc7c68ee120ce33cc5938e311bde08a48778c29166a342c6bc81769c5f3d2c6bf80cb0d3534a66948e2c95df2bbc0e4827902023fe287acc971c5b38b487a8e2e960707145814f679ece1a928a1d14318fd2fbe13c8bef0d493a4e74990b8a22f445c85c5085a10a3372882d1052171340e6818c349e973d2c85c4b099612074c66186a1038e2c6c3514cc3995601fc795869896131a7458490d09c5b38b46614b1f820231ca655c1d719193c2e2db858103fd38b67168f0b19553a4e7858e929e1b3c2c7494c5f9e16317a6b9cf0b1ae5346633586a4988f3c2c6234d9d9e1636727e1cfc30d4943d678590f49b8337043524af595ea1a92677ccef0d493d6e7ad86a49e5b3cb43524f1d9e3a1a927f2cfe50d4943be78590ee9ce739cc35251099e1644226accf0b1ab13ec67d886a49837306c3525055a0aa1a927f4cfe90d49411e82386a496872d0c3524c9f993e1a92850d0a10d49423e84786a49ff33c2c7fc4f8d9e163e326d4cda90d49333e66786a4996f32dc3524cad995a1a9265fccbf0d493ece28e86a4a05714243524b458a3e1a927cfc3f90d492d6e2e086a49e73172c3524cbd8cb21a927e4c6790d49453e33f86a4a17b1cac3524d038b9e1a92707c3f70d4931ee7858c7a9d271a94749869d01b603546394e939d261a6c34e86a51ae62ba40cb820f22be07f410280771a7e317c7fc8e0f1aaa188423a866f22ea1a8434c8d7f0b6e340c2438ba121793a4e065869c9a8716d46a18cf09dd73d0c04186a096072c0c34e50df93fa363c86f4f0b9e163bac34c8e930d3e453c22a83ef0cd645d418885b51f963f2416c863d197a3622785cf0b229f45d43504eeba1723bac34e8f3b229e1a8c8838f390d3538c67188deea29f453c775c69d01aa3bac5ad81c922ea42e41068f9f0d3601c45a2902b204e2f8c5e681c91d261a7c35083ef0cd63c2c7d9863d1a313e7e7758d8d217201c45ad902b1d5606940e48aeb041a012413c81431f3e3c3458f8fbf178e40746c690b916b63bac038902b1d5607241068f9f17c644dc64d90271b492d6e351917521722d6c5a290bf1d261a7c28480710d421a7472d90610d39396e065869b1cb6386c6ca4e5b88ea195c335869b0c42396c6c38bc51dba0b1c77183a3172637525add0b91dd61a74830915ea17f1a8c8ba86a11d2642fc34f4eeb8b5a145c8ba869d1dd63a4c34f86a107de19ac7858b4516b6121c7f48c89224a3e946a58bc5075a3ce434d8e9f1d5a3bec227849f0b1e313c3158bbca09316dc2d68c089d271a7474986992092357469d90b901f23a2c03a81d51c8a34f2749d0491aba42e434e91171d173a2c0d381a51d25412634e90490c46316485c8efd00e2404406d8c74a02334ec85c90110d3631642e08d4d0a12430c89e85630cce121c77f8da5222e39e48ba86a1168a195c23a8cd72082426c2d48d99198a2dac16682c71d3e42747dc8bc899af42e488b90d09dfb1a642da86991dfa45d480886a11e1634ec3058b450a12335a77ed1750d4234ec808869b168a195c2e08efd1afe0e7c78e50c3a172316488b85b7218641048684cd78d421a6466b869b21b244f47438dcf17e9412606a869ca023032c34e4d5d9a76357485c4d4da17231640e48d4d01f2083469d8509204e404489e8071213614cc67984a31f3e412434d50119a9a42e462c81c915d634ec10690271b4a326c8088d3f1f9a199c024827901f2195c28486991e56341c78d85370ad207b45e7911b0d3242e410681c904f2012469d85090cce341c2b481ed204e369418691750d42195c2e08e1f1b81446e34d8f9f2236439c75a8d85022e04640b48bd317f1) (q (ReplayFast.packedGroup 6 0x3a8679e91230e6a409c7f38fe50d3a2d6c7508f1519ce1a8a750ce730c42361c5e28ea118fa0b1c76f4b4b8d36033473c8f8aa15b42b45a58c831e2a1a7406d81971fce1a8c6d19126990739cc3108d8719062f1464382c719292d2e34e80cb0d353cf68158f2d0d41409e7f386a315f21a741069027038e072c86851239e2a364457c8b5b1fce1a8c106902b0d42327468c848722461a747f386a320561a8479e8b4b1e6632c45cc8c2301961a6a5cccaf91e2a1a7410686a117323cb47fd909a9e7b2be46c8869d090e2d6c1068d191d223cf41d68407075635c45e48ccf175a121c79585b5215632dc5ab8ba6999f1a646a28ccf204e071c8684ccf975a121c6678ba716ae13aa891d123215e42841d684071e5a35c40388b5d204e154484a915d1e16174c2eb8b051a86128c63e80f5208e1a6a5aecaf9041a2d746408b0b1b913cb679686989b9337245ac8d889ff7071c8684f3395f21a741069027038e072c8684fe79fce40ac3508c9d1a323cca815c0d70d393e4650e8f159e2a1a8406b869c9b23364406b869c9c832be47208f909b23364434d80cb0d393c2e2db8f0b161208126c8cd910d461a8434f8c9d1a3240ac7994d9195f21a84106869f193a34646c88ffb1b8a32347d98e9f1ada18845ad8fa320aa11e41678cc5069e0d347eb4d6d95f21a7c6c886a1193a34646e28c8d1fce01241068d6d02da2fbc7004d6d95f2364434f86a1193a34646e28c8d1e2a35b434c80711ff63ecc74f820d040236340248d4718da023c0488087221a2c6479c8b209a8f2be4350820d0d3e36440248d6d0d3201c464e8d191b8a3fec7d98e9f1a8e3f5c6118f849fcb2d147f24d918d423644611869e9b2335b440e8ca30d32363446d8e33123623bc34f88a31f2a364476690f71e9e2be43508f1500e233bc6c688db1236328c71988a31f2a3d4434e80491372453c7e489fd041a28745288ed513de34ac67389a5225e30ec8968e111b563c948704d2b95f21a840388ed513de2d6c6958cef1b1a236c48d8ca31c663e547a88487009226e44fe820d17b23cfc5a48bd318de41a44d28c83032e33c47e150e1a1c23c02896caf916922d2c34e807119de320c8968cb101aa2c12896caf9090e08347858fc299cf065c06d80d5224d3f0e6438fc31fca361a834ca5d14a227f43508f15143a246c8348ce7225a39247288f251dde2dec82e4f4f923635b440e8ca30d32363446d8e3311463e546c890f711de3b3434f8af90d423c540388ed513de29446778d8d11b6246c6518e3311463e547a8869d009226e48a78fc913fa083450e8c3b1ce62bb47088f4f1b563c048708f25134a065c06d80d5224d36ae5ad84871a3228345078dab0ad615c430883ab20b637c43044aed95f21a7478a807115da0b545e28bcd21a13cfe6c688db1236328c7198f951ea21a8478a8a1d1c2236ac79f8e54960b2be41069027160a3d4a6b8caf90aae155464690269c232be47ca891b20ba38446b89131111a050c6974aed95f22bb457981a51f1535b657c86a10d3e35b457a8c9d22323c540d0820d20e63cb257acaf50d413cb62da83111e5a333c16c901695eb1a7c68c8af49adb1a8c6b6869e9c9327f472490f31a513c5678a8f1f1fd239da79fcf3f1bf2441c4f750ed95f2050407780ad21d92be657c8ec10d321a7479d8b1b0d46082c0cb908515e2426c0e590d09cab3d3c72a50858d3a3cec58d8b5b2172421478a8d0315f21a8c10580db01aa318c6e34ec19d822d6c85c8c9f1f6a2be46a786a30d3a3d6c6308c9f027631fc7608b5b2172327c7da832d1b5131fe63f869a98c331848178e0f1b8230826d4cda91b81327e7b2869c9b8f1a8c6e38fe9193e355473b84791c022f446b34ec19d8242f47b2869c9d831a7406b869d0d423b0434e80cb0d3a398465c4ec181961a6a65cc2cf0c4232e47398d7f1e3931fe065869ca17342e463f4b1ba1722c6a780d0b91e01436685c90d90d493ec685c8fb0a10b42e48424dc7a172371a7d1d0b91f45346685c8d189f8742e47e14f67a1723d9a6e0d0b91b813e0e85c8f830d49371685c8dc495eb42e457a4ed5a1722c6a677d0b919dd3d6e85c8f5a9e5b42e47964fb5a1723ed278ed0b91e393f9685c8fe4a2bb42e48ae4c8fa1721a9416b8667191d2e9685c8ba49ce742e47394ffba1723fea78ad0b91e29340e85c8d02983742e460d5055a17241527f4d0b91fd1411e85c90469b8742e46e14ceba17233aa5a1d0b91685327e85c8c9e9a9f42e46a750a1a1724282847d0b9211d40be85c902e991b42e46464f33a1723cca6d4d0b91b51333e85c8cce996f42e465b4cada17232b273bd0b91ced32fe85c8cbe9f6742e47d9502ba17240aa5a2d0b91689327685c8c9c9f3f42e47cf4fe7a1723f9a5add0b916b53ce685c8f38997b42e465e4dcda17237326e5d0b91b95372685c8dc89f9342e47e4514fa172453a85ed0b92179390685c87410d49383e85c8e0ea017402c7204ce79e7e339c76a8ec11bda4172864c9b9134a30ec79290f2a06340c486490dd1c59405e34c90171f9542e685c869c9c9327f47244e559dde39465288fed1ca229745288d2b1ca943ce879902c9c9339246008d8f1eed39364dc8e4d21c640b27ddcfbb21e932a64f789fd19cd3f3e34f88f11f9d43b609490eca17342e4065869a9a53) (ReplayFast.packedGroup 5 0x1a8c86885b5041a071c0b58deb0d3a2f4477590811b4235fc61d8bd3088a032c85283a3073e345c65b8bc519963aea61dd02b1b223d9457c8f911bba3634038869921f61a7486886a3038e368461d820d02d637ac4fe8fe122b6069480d80b913de01e448d881b194638cc22a8f4721ee228c7ca8fcf1eaa452c065888d22623d347f68afb1c993d368158f911eca2be46ee8d8d00e21a64451881b226201e448d8ca31c663e547a889ef08aa3d1c87b8fcf1eaa32a45288f4d186e40c46728a011f2e398c6e98f271f762c5c73f907e95f73bbc57d8e6299cb2be47c88f6500e21a6422c8ce5141e2f5c2b8856b1be63e0c69050d195f201d4868869ca1f72be434e90fb01aa3ad287dcaf900f243ec7758cbf1e2a2be46ee8d8d20563e447b28fc9229e1a744fe81a50d46071c60485b700f2246c038881b194638cc4518f95180e43dc7a88eeb13de121c85c8b5b17023f9c8788fcf1eaa32a47de8f651e2a2be46c881a50d46071c604820d1f92453c85e869d13fa3bac2db80712172121c5c08fe71a1205ac6f58b3316b641546e6804920ae09fc13e90f10d323f8405c8255019631548ad8d970d363a2411f85e9073e43a465b8c9b1b653ef672890a11dde18ac6bd80cb1f7934268158af91bba34246c68f9114a201e448d80711036328c71988a31f2a3d444f78c0721ee3f3c7aa8ca91e9a452c478869d219243f47f68a012062032c80550fb95f201c434c8f6515f243ec7b28e0f1f3e39cc6198bc49ecb3d9434e4d099a1236426c6cd8d11b540ae4dc8ddd8d3a032c06b86a10d3637743108e731afe436478e839f1ba1377678a8d9115f21a6476a86a31bba071c6a290d10d393f9e57c8d911fce1a8c81586a1193a34645ad912320e21a648178f431b9640ac35091231fce1a8c785869b1a3232745ad907118463cb26e5cdcb174a37ec7568d55211e408434d80b11d6a2f445fb4f0b9e2a2be47f386a3041a40ac350912303423c2c68c8c9d16b641c48178f43203e3a4434c83111b722c2480c914d08e22f2465a8c68a29b2d6c8a6869c9613364457c8b09034208346aa8cbd20aa408c23c8fb101623e4c5958d96a05f1a84351902f1c821a8c68c8c9d16b641c47958698a05f3c5457c86a1041a346464e8b5b205e3b3a5fbcd9115f21a8464e902317ee2edc5a18e34a0e33c5457c81a100e241c46779094a2472edc81586a10d3a448c61180cb0d35448e891873516b634648138f3d1fca42b46c88af91e2a3f9c3518f3d1a8a01c48aa8b4b1b223cf481586a11fce1a8c6a2869d1d4211e46e18af9041a3fec82a4dc396b632746e18e730c4211c47b38aed2259))) (q (ReplayFast.packedGroup 3 0x16d485c90fd02d6415c82a8ceb168a2fbc7b28ddd1c1e39dc6c390d505b22f025f7cbef1f9227f47778d7b0c1618ac8504fe19eca2be46c88ddd0d4643440e381a51fc2406c038869921f61a7405c8455186e01dc03a8049041a05ac82b915b1bd609f413f84890b6a42046998d9115f23c547b2908100e21a6435190d10b6a01240e3905704fe09f4106816b1bd643ec34e8255017206945e88455186e3bac5e98b011eba18848768b031afe3f1473b824718122ce48748dd9193604245ad8f1d1836323c7988d509a6734cc5fc8dd919362c3c6128289195a2f1c02c81ef1cba3e646a08f7aa1032be47b280710d32) (q (ReplayFast.packedGroup 2 0x32c7b2869b1afe18847398f1d21b20e7c6e84bb7976e36348158ddd15f23d94038881b194638cc34c8079123627bc87d845508a211644518f471f2a43dc7a88fcf1eaa32a48688f911eca2be47f080710d3243ec22a89fd1a113e468158f911bba3d9457c8b5b0d46071c5e889ef1eaa01241068e511942) (ReplayFast.packedGroup 1 0xaf91daa3d9257cc69d15f23c546c88d7f0d321a8c6a280d51cf22edc06d8f8a9aff))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040002000000004000810084000000020080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040002000000004000810084000000020080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040002000000004000810084000000020080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040002000000004000810084000000020080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

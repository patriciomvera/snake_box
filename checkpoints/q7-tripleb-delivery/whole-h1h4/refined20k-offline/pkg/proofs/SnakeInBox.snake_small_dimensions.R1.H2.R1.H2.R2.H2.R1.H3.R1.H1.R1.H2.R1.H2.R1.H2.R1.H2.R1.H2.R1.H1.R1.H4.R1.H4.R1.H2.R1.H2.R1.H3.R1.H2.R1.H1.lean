import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdf5b736c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x128820)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x10f195) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb5d64234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd55a3246)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc658523e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0x10216d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11a804)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123816)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1942a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10c145) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdd5b3364)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x122814)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd259d338)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f2fc)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd9dac248)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcad8e240)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe5dc4250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb6d66234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758723e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe35bf24e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d452835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10616d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb4d62234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd45a1246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f80e)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12789e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452835) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8d6a236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120810)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xe45c124e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11e80c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f23c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd95ab248)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x10f1b3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1288a0)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe2dbe37a)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xce595242)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0x10316d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb4561234)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x123896)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4d82302)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4f01e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8569236)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc8589310)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104169) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12689c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc53837) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122894)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe95cb252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xd2d9e33a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12589a)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11b806)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758730c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf37c)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x105145) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b324a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xcf597242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129822)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb5563234)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd4da2246)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f88e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc31853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xe45c1380)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b724c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd159b244)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28421eac925146d0ef62b68ab30add0e661cc8a2c875b0e5441c43a98c8a163a1d2c5d10de6188c30d43a38c46189c52343a19c860f1c722439f92f20f821cec7c3156e1f02105ce9904163a6a1cdc65d0cb607221ccc9e50b6a1a2a1cac80507290e5e36c8add0dbd0e5640181c887171f243e58a46870f05140ea437d8bea2b3c2f9437993b6278452343758e8e1ee21b9c84115ea20ea1b8c18903a9071e65981c719690dbe3dd8aeb0f710db639989c111d10dae37e86d886d3194c51d436784161232034c0690a5228b2192c26f06490d7e41c817d107d0d7651689e70d150d6e08a83b086b328b408581b686a716c4309434f8e9620e21a6c9e30fd620e21a3c7bd15ce1f021a2c8d311aa07221a1c7cd0f8e075219fc9e314750cb6424832c866b224c4478a46865b21340ea432584ce06e218ec5b111aa163a05ec61d1596185a05dc0bb017a0742189c7e90fda0722186ca2d036e29dc0d942cf859e0b2c0dc430b855a0acc0e843099d763b2a116c22d1a290ba61168d1285b708b468842d9845a343a16bc22d1a1902d605a8c2e85ab02d461642d3816a30aa166c0b518510ae605a8c268427084c61042b78426307a154c21318390a9e1098c1a8547084c60c42238446300a14fc22318010a6e1118bfe8517088c5fe428984462fea141c24f174509fe1278ba084e3093c5cf4261849e2e7212ec0fd170109261248b7084b709245b7424b84962d8a129c24b16c108ae5a9825304562d1212cc253168108c6510823081ff288407f4257946e278c3a7891e84ab098c1f542518c3a2adc30d424d8b56186a123c5790af6291a122c72f12621d9a116cd090002342a0a3c1470bf908a6518828f00420a5a111cbf703ea2fe2109cc15182e045e2db85b9145a045c51b420f980a29c460341079862175461940b59846081461240b3979602cc5e6400b80162f745e58bcd020e002c117824f17ba02d45c98ba31766002c5ef8bbb1789041e5358ba6816b2f345e58b8914c22e2a005c255016a093c5d2822f172e09345c3824916ee041c1098223045208b4107800b1d923b1c583400b80162c52107c20f164508b61228b2c845308b459d422384522d2a109c21316b5041e1238b68816b093c11780fd0492092c5db8bb9174e2e8c5c98b9517122e2c5c18b7116c602d4115822316862d1459f8b33020e2cc205acb53169a2d3c05a825084ab2eec5e4425384a62cbc0ed8b3084a7088c59942518ab628aa127cb9903fe2e6a117c0fd049a2e1207ec24f04a208bc115822316aa2d5c5a78b43168a2cfc59980fd166109461258b64849f09245b9424d849a092c1238b66849b09245ba424b96ba000c5af424996d607c45b64247842608bc5ac42138452084c5a44229845a08a459c422d848a08b45954245848a091c7638ec51609091e0058b12848b083c590422f842608ac5a342138452084c59b4229845a08a4594422d845a08bc7628ec3160508be0058b10845b083c58f422b8426088c59a42138452084c5934229845208ac7618ec1160108ae0058b0e8453083c58e422384262c9411182291d7e3af457e422980162c2a111c20f1631084e10982231d823afc57f422380162c32109cb1b041f289458b400b94422c22004c009155e002a106c009155a002a105c0091556002a104c0091552002a103c009153e002a003c0091516002a002c00514ae001a102c00514aa001a0ffc00514a6001a001c00514a2001a000c001149e000a0fac001149a000a0f8c0011496000a0edc0011492000a0eaca271446290a0e8ca25144229020e4ca23144e28fa0dcca21144a28f20d5ca0b001506964fb800a833f27d4005419d93e6002a0c7c8c10015063645f800a831722f400541898eca001a0c3c763000d06163b0800683071d7c00341818eb6001a0bfc759000d05f63ab800682f71d5400341778e2e000a0bac715000505ce386800a82df172400341598b82001a0aac5bf000d05462de8006829b16ec003414b8b16000a0a2c541000d050e29c8006827b14dc00341398a66001a093c531000d049627f8002824713d4003412189e6001a08fc4f1000d04762768006823713ac003411989d2001a088c4e5000d042625b8002820f12d400140fd8966000a07bc00709620012078c007095e0012076c007095a0012074c00709560012072c00709520012071c007094e0012070c003094a000206fc0030946000206ec0030942000206dc003093e000206cc003093a0002068c00309360002063c493001103162458008816f122400440a988520022053c25d0009029612d8004813b0964002409b84aa001204cc2530009025e1288004810b0934002407d8496001203dc20f000101e6105800080ef08240004075840e0002039c205000101c6092800480df048c002406d82420012035c11f0009019608e800480af046c002405582320012028c0e50001013e0708000809b0374000404b81b20002024c07d0009011603d8004808701e4002404180ee001201fc073000900f60388004807701bc002402980da0012013c06b000900960218004804701040024021807e001200fc03d000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080130005) (ReplayFast.packedGroup 6 0x41c61b406184c21264030825b04a609642534543806a28a21b2c365146e232a194ce69083639aa087cdf3065237c2073c1f50266043c073450580021dd43a4871e892f07c4283850488d728bc37e84aa88b706f407a845b08b1108e0fa842287af11ac51d400980120f5a1adc9e3146e279c4f4835b145909160028244863b07d418e433d867a28e220ec41d00120ce424b45418e1200244bb88bb1421049e0938a2a872f0e5c517407f83fe01fa1d8c3b1146d14fe3488a2c85e70bcc519453d80021c7a29dc209130514e64948a368a6f248c51b4535800a1d9a24ac927146d083610684948a671b6c51745318dae28ba297c8291465084600082108a5b20ac51944f7800613da103c207118514ae3ce8a308a531e6c518452783ea039a178c2f114650bd617a8a3285f30be45194349840e0d2217bc2f71465148e10285cc815f02bc514428f851e28c2146c28d1461097e002825e87670ecc51b43bb877628da1dcc3b9146d0ede1db8a368857082421540478006011a1f1c3e314710f9e1f38a3887cb0f9451c420383ea163a0d8c1b1145906ce0d98a2c835f06bc5164007800e080a0dac1b514590a5e14b8a30852b0a545184291852228c21f5c3eb1471147e3ca8a308a3b083450645198f3228c228bc9ab147514564d78a3a8a230024508450f934e28ea286c6dd145d142e4d88a3a8a0726b451d4501935228ea05cc0b9145507760ee8a2e89ff15b451544fd83e2141227dc571145513e62b38a2a89eb15bc51544f38ad228aa274c6df145d132e2b58a2a85371b6451742718daa28ba125c95f08ea23a201ac035099628c2044c29b01122fac5f68be317c22eec51480c317962f445df824b01222e9a044c271179613a45148bbb177e092c0448ba68877373421d8dce89e328bc36b8ad30db509de139827703710d3651d89e50ca611f204ac24304820d3451b4093812a024c0dc44ef98c618a463244ed86ae06e2260c1db0eda1374260424d8c4209321f4c3e91471129e2538b5084e309c45ea449f893e3a3a275c49f1d1913a61388bd680c301845be449989322e32239c1bf037a28c40e8822108e60a5a273c797146113960cb8a730335138e399882e89a335ec15a8d7c897f32cc34f8cb4897b37344278dce897728c414780990521059e31a816703aa00140e844b999de07dc67644b79982330c6598cb5194e2a2464f44b59af61f3c6be44b38d1628b2258ca6706310a4e1498a30895f28a453180ae895b1bf436a44ab8a9a1b5220dc975083628da254ca3107c30a5c52c8292876b023c514435d8f820d1c3a883b6867b0fa454b83e08637212c4238a4684ff28b40dd81b484bb0c6c19b8318849f28b4292835c845f108409583ec83f3131c3ca41f78e0228bc0fb81f9145a1c1c515422386760cf451582138a4a159a107c5b50c2503f62d18442816b0c044278a3281670ed451b40b183b61302005c20f095202d410982491826088c13f825d001603f4117824f17e62f845fa8bbb01622f845bc809f145102c65c08b9501662e9c5f18be117122e2c0588553145502ce5d18b9117422ed45e280b317b1097612e8baf17762f0a13fcbbb04fe2f145ed800b17e912a60838c3c841f313c62684a9041e30fa254c249181e0adc16a829f820e30ea124c29f095209c45ed824904fe2f1a254cbf104e22f545e58bcd17de2f8c5368be084e309245dd8bc2849708ac5d54249845609745d8422b84e212a425582490496129c11544ab80c22dfa254c499171d129e5a684e1169d129667d800719f9128e69a80051a6d09b66a184a31a8609b46a244a394621dbc6a24341894628ac6fe83411bfd128e6fe88b91bfd128672f89631cc1127e74584751d111276755820d1d590a0e75980091d6909fe12e8bb5050612641178b9284bb09fc24e806104b9127624c8b9080c32de4514806116f5126e69387511a5106b60d68a2c89332e240348b8a892735d46c48d8b1af635f46b78a9b1acd12460ea81ff03a1123644e889b148d0b1e16387cf1461122e30b815102460752244c8ed15c623ba240ca2b027a05142b441518c26054430b447f85920afc0e8444b945a0434225447d9476269c57889ae836f06dc516447b809201040ca42559472105c12a44798dfa159a23ac9c5147511ce51881bb037a07040e882bb08aa2912236c16b02da06e2235c9c1118a26c222fc3f107fa291222ec74f1085116e52e819888b306f407a819a88af118c0e0819688ab28c41f882bd052d114e0de816b01d6066a228c0871455113e1f983ff148904e6515856b0272159a226c30b05210dc642183711071112e0de81b4889306fc0e844479c8624d4722444590c221940ea4443832a296c0cc41cb9966072c65a44418c7e18f4523443f8ee2072221eca2f0df6194c36d443b90b6215c0ea4439872a269a1ebc8b107ad10de6348c7e886b32cc0e18cb4886722bc446443190862af441e442f945e174436f442d8e9e25cc1b744298832050a1ccca2d0e0a147c32c8398884f175c211c5970b1d0f5e38483d6883f28e41f08aa107c9050e1f08a38824f049c0a1856c881739cc1048e7486e304f41b843ad8e9e278c1d643fb93562b744d8406980d2149c51543df9b3e36d21eece09040e382a1edce9507b5082e1058e9e87b7082c74e43d9925e24b452343d793fe)) (q (ReplayFast.packedGroup 6 0x10641f6461584820842053c0a7060e07422bac6210b5618522b9c5750ae6291a2d4c6210b520942295c8c50a2d14a6294852a8d2f106c3de43ef87de291234ac62103a90e164f38525107108ae5dd822a82c30e141dc40cf82c2033c00346939ab635ba348ce4312aa39120aecc6302ba3192347c5210391186e2d5849502de186a346ca3701662a4c1dc468b909a146c41f46859c4e38e2119ca330e722884119468380b2073c27246819912324229fccb30d5632d2222cdcd088a373a0aac53f02aa12ca33fc7250a7919f63de8ae50f7d19ee68b87371a31197e4f18485146d0cce6f883331be50f061e0865e8cf3210c09e88388cef1ccc4794529956214a230ec4df14550e7e310861d0c2a17541cf467597c62f84339c0cd01a60742101c203039119c66e28dd88cdf28e413a863a8cdb345c1138d188487090c108466b868607543a087c28cd317d408e85fa8ccf38ac71d8e4a8ccb0cec2584663816a0742330c3dd05d2082c205829f07b60b5232fc3bf1489046608c812109e519662e785d3039116fe6488ca68a3316fc51c44e789ce2b7c28c465194721064320464d83122102216c4df08590e1e5158525107e0d7c1c384fe8c8b28ac45986448c970cb40ea874110851916515852509be13e2262c4c5016113ee27d8abd099518ee31d8a3889fb148427e4641947204d40a1463d89a6185c08f84ca8c7704d42108142882310441f783ea8c731f743ec8a468c6f1b9c2174635811602340dc42278e72089c51945058e561412319ca31080200cc14741b3836229d40d9463183921844058462f8dce17443704429825610a2316c73111cd18ae06b80d5148918a62ef812f04e114ce1388ad10a6518462ee85db0391183e09681b88c1b291c1ec895911d91806391873b0a7917fe4b686270c2d122e3dc87bd02f6122a2ebc5d90bae07222f7c4c7016117360fb806909f1172e0458a288b930a4454782948847175c211418391de060c47445c7918e23240e445c58e4e14f22e1c1350dce175427445c187ee16fa289c9311266075224bc513092d16fe1f18a7b07d513b61aa84ec8b7b07bc0fe8a448b771bd437283968b73086410845b780be0bca2d6c54509f90cce199889f146509ee13c827b0371169e46688cf0391166646687470a790cc62cc8895066228ca2ccc8991461157e51785d10dce14322aec3f714720d2c12a42d785ae370a2adcda91b8515666d48dbc8aaf36046cb455184b635aa25ccd571ad512966ab8d708937129424d44a799723332251ccb919a512861648ca2893f3234651449d991a32a215cc2b918fd041e0838c5a8933310c62d4491820e3152247cc4318a90b5e16b855f1b550b5e153855d1b310a9e13684b91b0509b612d84a31ad9096e136825b054e0b5c68f426d84da356212dc48704b6156c6724487884e15646674427884a155c65d44258592154465242c98592129c64742c98572128464042b985460ae463542a3820e0a8c62b41078512041c622416785921f543ef82bf09210596317816502cd102651785dd0dfa152436a43a98bb623240fa85b10b320ea2100c1f5119e196c213410584020412081c425020508de243823684a7123c2044235891e08d2080c48f020108ae1158bd104a612745f4428984560a2424c8bd287bb0f7424f459f9c8239422cdce3f1ca116567208e4e8b2338fc727458f9c3e38c22c6ce1f1c5d162e6f682da8b1337246ef45879b9637722c2cdc91bb9160e6cf8db68af736846da45799aee36322b8cd791b1915be6bc8d8e8adb0b4c6b1422d99b208b22b5ccdb045915a66588cc48acf32bc66245659962331a2b1cc871931002e0058c768ac3002c63a422b8ac208ac5d6456197522f02141cea305050b567508282856f3a8c753429f9d423a9a044c08918bd09660448c5c801702240058c608493096462340898ac20a7c16a82b701120924608456184b2312a275c25918910a0e752828284173a5c105449f9d0a127a205ce8109d50f7672d840a85d3395c17442db9bf60b6a16ccdf905b10d066fb83dd0682380a1eec3dd1c1d157e6ca855d9afe12e66b484a384da3552169cd2505a50b3669182cc85533484154449b9a3a0a9a136c2d704da128c68d849b1a55128e2518d3884db09b46a3422d99d608b2145cce9051509866738260894b338c12d42d78ab60b5c2528ce1097233c2252c4a519fd156e6658559996e155e65085519916129e63e84a198ce0ae662982a3820e3102144cbe704a5041e24e810705720a8c6048be50511041e0838c34893b2f3c24ccba91779018659f806086132cf4030428386120a0c24e8eb085070a0c75c43098612126424e8eae89330a0c75b440b881639c42508e668817102c73d42e985d239bc2508e6485d3102c73c42db85b60d0470342db87ba384a16cc2d90682381216cc3dd1c210b4e16982d9093634ca16cc4a31a810b4e1368d4e859b0b34169849b1a610b4e2518d3e859b09b46a642a985520b3424d8d2e859b128c69e42a984da352a153c2a70552126c69642a9894634ea153c26d1a9108b611682a7097233e2153c4a51a0d0a2e174828b097233da145c4a51a09098616d8261097233d2130c4a51a05096e16c825b097233ca12dc4a51a01096612c82d3011230341544259820e30e2129c253059a0a9c1458c0a84a7) (q (ReplayFast.packedGroup 6 0xbde51982f714ba0be22b4c6fb04e115962b48565196632d46558c9f151232721a0c8910fe622320cec8e9033a23b219ac6270c46178c310833503aa2534316410f821e0d0216dc2db06810aa616d858c84c30984154425984b231c22c7c08918e50d06371858e86671b8c71642d3868237446f342cd859a0ccc1698d648dbb0b346b046d7859a357a1a0c3410dd10b666f582d8828f150c0a3448593e2121451641ed83da28a230dc61b146d16de51984690b6d174e4f38a2d13c6197c36f454b8ba6152a35aca3912f225cc36e83ea8a5f1da429746478d6a28e2295c52b147518de36b8a3a8a0b231c2824429885228e22d6c637145d166640185988a13191c28485ac8b7716ec51745c1947209a42e0446f88ea11ba139c2730f190f861f08a3089371f5423f87df0935130626384c08a5b14b451944e789ce28c2299c533145d15762ae8a3889330ca424c479993c6142a3cbc9e70a051e561b0836303711e4e4e08a3a8f23169c28b478f94761fac4f1852a864b28e419283f707c51e361b086148f1737a416c4785890a142a3c1c4df0c251e0626e848a8eff1fac51d46198c4a1862048c09114511df6087858c8d8b111c51b403b8d8a12f45194027804e00ec0cb4231844e08c23bdcdd50ef31ba46f283408367252c7224049836628b2020c0410092065a01fc03f0086065a34ac6250d291dbe20c8a368ecf208441188e882df05bc0ea43b180d214941d846c59b9a0c1c6e746a38036006433a8a288b3f38847138e3d0b3e0f7410586a307b6102c36282e8858f35ec1638d7c858735f46bd82c30ecb12d451847639af62a6c6be447b9aa61e046a8443f8ee610fa04ec09d08f607423b0c8af09be1ef23afca2b115e13e23aeca37078a0434346475b813a0742053cdcd014e373a3acca2d193a12fc333cca719790a265148bbb0511072e3718666838f072c0e38a44889306f42244757945200cc0f380ae876301fc0df8a2c812f0ec404b83b88eab02345144155945a19340aa83868ea71fec3ff81c88e9b00ac147454f945e28140e4839b0a9e09c21f7c3f507dd12de66184b7193a329a1dec3bd14550f5e4f183d68e7f086414c44c18ba6130239dc1ed03c20dae1b58a2e852728c41498a8d05211ce651883f7089911ce23983f7146100860108025015d0206040808303711cde6f48e3b05b21cd63718e2a8e5728dc20c83b08e4328dc20c83b8879f0f3c49a8a368e3f1a6c1ce40b994c602e238ec5a311cd089e113873714611c6632486530e3112ce37d84b288e711cc5184537946e14e456585368e37270446287168e331c4c51645c98d3a000c0e844738b9200bc239471791d62b1c4784715805e1136518826308991c4e07581bd08850f8604d809d07c11c463a5853c8e071d2c381470f945a06d452f81b08e1b03bc385c1e703251c1e3b885c48e071d341d844f1945e192437384f08e0307b40c946ed8dda02bc0178a288def25cc12b445d9152117237ac5d106d51bce46289e313651bc602e82f48ddf359c6c28d87096a354c25c466193ca143a317ca31044a0fdc147406b832601ac0cb45ef9462087c14b40c189be132a05fc0bf018229122c5c6fd0c5d0a26115828901862f2a275c5490bb2136c2f7428d94620a3454b829486d715341b5449b840a0752184c3090cc1043e087858a8683043c1a04329865213aa12dc33309350186194833300c2096c6b842a986660aa2213c32900c2109c66942cd86660b322b6c3330ad90966194825884930ca4124410780c20ca4083408986520222136c32906660184136455180c20ca4199855089430ca403084a0884b0ca40308424854f01841948333054e365a248c06106521242243c32900c2121a336c0610652109c66642b98652018415c42a386520184151428986520184144422b8652018411542c9865201841648ca88ac7002c2b142d786520ccc03082d687bb0c241ee42e986120ba22c7c66d0b1d1636336858c85b3043c16c42db821e37bc16d46e98cda386a371c66d1c391b860898526895b12b451746df946e04540da46dd869628da36dc43519810d263588349148914be3a4867e8a5b14bc56f852c8db31fdc3fc81c88daf2794295c9c10a551b562fe8ac70bed059e6bd81671af91b4e51c8421026e050a368c4df12e61ee2367ccb303ae32d2366ca31056600bc14a426b84ca09ac0dc46cb9476194c4f3850e8d93168c2d0819a8197032c064845e887b28bc3298a2f087a1bec56886d48d8f231428988ee8ac3169c2b081c8826b28bc09a81f303b91b167258e4d088e38d471c46c39c861a7472246bb80c20ca415184ef086d1ad6200812f0d670f8c55283e48d630abc1588a44899b22a444644c3899a130c05846af9472100409583e68d5b01640df819a8d5728bc14d850d0a920e6a354c4d11ade35446ad46a58ed21db40e446a1926a0f4451b467b80be28a22b0c9c10e5223a2005c3290ac219ec628815d0d42002a33dc259001505760ae8c3e8cdb28e470a83651c2d0ca660285a3180d0c261948a3880c301842a18308866719b433d8a30821f28a4087833314611a8e75482828d43092404443ed882e0fb22a5c54b09b217ba34fc41707611a764aa895303a9030e5f180c317c1151e2a3854b03911a6e0c2817b1085193627f811109f105fe0bf864c8d33) (ReplayFast.packedGroup 6 0x1f2a384c8a30891109e6dc8dc084c30e6c3e141df884e09820eeca2f03be0772288c7090a21129e21b849c8943128421a84a68c27136430948e38a420ef246ec4a5116d21c66c3887091af232c65e48d186861d82458cbe317c222c433a45698dd215a2465c4bf193d1d8e3b1825a918700142bb4539946e24c43a1853889571bec25547d9866638ea3e8cd7b0fb235f23b1c82f094d102e6bd8d7d0fa2102a3a4c7490da11bbe43887630ddd23066b788b681af2f8c06b8be0917f02440478270917b1d6421a8cbc84ff28b40f7827e9177335414547b59c861864722444b8f6a112a45ccc6d10d917be15685ee8b3f1e2c6ea87350ef2167a0b2c16518c922de6c28870916308142bb48ab848e144a451c2bb0f7922860f78006913f1b5c13081ca835f2a040d7489b832a29bc0cb4899886e324a44bc6fd0f0520be21b849e8aaf20bc2ab48958972126c2ab48899aba35ba433cd8510e236b23accc93193a1d6465388668e5b37043bd466b99a20982243c48704b514d6196866b03aa0d0c572872d0a6916a637c85a8910b390c2e68e44910718842ce85f891031ba40e484cf89b602c224bc545092d131626784c48a130724290850890ff13446a8432b8656083243ec4b90aad1c96392871090f7131c2fa487994620c9c14740b9817228aa293c0f30a4d18e66bd86391af9192e459864a83ef22d445684b0836b07dc0da48738e8a10c23f7cc510fdd1fd62de87bd036d1fbe24887ee87b322ec45383d88f871fac3e147ef89de10da288c8b70a211e8e0dd81b68e5303bc3d146db8e52166235dc65f0a15074e65981d319690446088811f0c2d15462a8855688171f540ea43db8e9e22cc29289ed00810b4620583da83970b443f781ca8b3f1fbc2cf458f8db61fd435d43098fde0c222abc2d10aad018636d87f50b1e0182213c7f50db6109a2c1c2d10b050f7e16883de820f1fd408345518fea1b6c2a844a18fea1b6c25044258fea1b6c21244918fea1242243c7f50db6121a336c7f50db619b215cc7f50db60ae2151c7f5054508ae3fa822a886f1b6c21b42c98db61fd416445638db6158a005c6db0016321c64d42d785a21b6c3fa858f05ad082e3f7820a87b71fbc1ed487185a2366a437c6db190921b636d8c8290d70b446ce4229852e08a405284488c6729a418c43d5946e16ac49983d4854f28c4193863284db1b6c16887f504da155c42e82a690d310d464e45cd8c3207fc34e444b945a043451681bd089617340d84867997e322424f48658fb6218e4e0805f14650ece30c83b28917137c09c848a8947128c130486181e61f7a42fc47507121ccc47847b18a062be43d8475b945622bc0604045808a00943ad406f80de066a42ec7631acd1fbe3f78a371d2227bc74947ef9d22121474942d19b220b446c887ef1b250b4651982d11b25075e65684b683a7075c0e981d08db731e40b88c7a8cab28e4200851882f328b464f8cab0db505c60bc8a2f0caa05c451648498892139241dc6fd0d55113637e8a2a806300c422648338e6a38ea3a6c7750eee0722307c32f0e990a661978298826304c4307483188b620a2417c4b9105b129c12d47399462074401787389057089414b4299805e0a62414c44903a201740cd482792621c5a412c17b030e14da40fcc89086a3244333418982fa062429b481983ce1ab209ac17115ba04d240bca370e8a14dc0c484308b032f8c5f085810afe291a409c7f514562f3406182a2901f100c1f2480d83921d4c29e480181e6039a3ffc449036d0a2614487f581222e9a3e5cc93194e1f2a3f8c4df11661f123f6c6d71ae51bfe37f89710a21073e18581cf0d61152e3b9854a892b10041f240bf817e18ac26543d587aa2ba424a47e98b4603ec474447f9af611fc6be47e584c232f4668449b9af6126c6be41dd82d20772130c58f04c1096e2c7825a8517163c145456b8b1e15aa116c58f045909b62c7826c8aa3163c2a842a78b1e0a9a3f1c4750a151a5e20b86968af70cbc51941cb9ab635d4249856f1b3a15ec6d885851b8a1df46ec85910f16072c18447e1947628143fe850e8d03330425b84bf0d011f7e23481928fb711d44e181928c330f3c35081d086cb0d9451c44d789ae18623ebca39080204bc1f14135945e299409a47818eee1e023e9c4df0dfa05423e8cd7b0fbe35f23e5c43519791f2620183f711cd02b635080ac82df19a40b785fa8c8b19143828a2a8f8f1ddc26e87b88807100c4b08a308f87270437945fd8bfa2ac42fd464b8d16192a3e0c6e50dd6291a2e4c4d70c4a185a056c3cf0b9102ae05580ad051d1eb629084f88d3f1a7c51b45cf81b203742e785970b5e1eb23dfca37022a1caa3dec1c1037629123daca2d037a043438747b19476201c287458f99be07b466e40898b1e02243d78c588113022463847af98c6319453f8c508f5b169c10147a991ce2bdc47447a788ea270417a45778aee15f40ea47a382d60d8c37047a180be079c3cfc1930f3b2a040c8479b8a4a19323c6c635145108f611e8210898b1dcc26246e98a8a15240e4415b82b6055c522404190722bb441d403f83a2112402e8027807e0104013807e8dc728c418f822504511b7e0478a2e8b1b137c2c6434f90060d3a316c7790c4f12f46ea46238c4216742fd45e3811e28ba2c6c705041d0be60cc8a5d0335)))) (q (q (ReplayFast.packedGroup 6 0x28dc346827f078107ee1e683cb148905d651d817108da140c039835a829328dc0a4807706c618d20a4c067050e095451b40cf8a9a22b40674123908e0cb42648440819f10fc1a040b989d614bc1cd40a3819e074204cc79d0e01020651d87eb07ad019e0338a2880fb27ec4de851c80cf28c40a5806704620204210814880cf052c51d87eb0842019c04380a300fa01dc1b28a3b0fd6270428589e3146e0d8c31a4067945600e40fd81750676026405c807505c208cc0338234810328ec3f58077145628c41138123146e0d8c0404149844e28c4448852903f228ec50287eb0246270451b81150286052432d865d073610fc2d385c50d761c0a0fcca310ee607e2118ca3b140a1fac2a688ad06821dcc3b8839b046e0d9411842378842050c0a442318a0227020a4ca3b0fd6270428085030b4e0d6c0f88073040d01f603e84210625041619b84b100ea18d203ec4210a52028c0a58a3b02860fac095813305de05c4324865d06f60d6c32f89e300e601f451b8261046204540298239046e1a34082840d01520524203437b9476270451887eb0a1613ac2d342ef8842050c0998a3b13821fac281835b00e618d2176ca450f7a078c0cb40a3829628ec09a838d0842050c099841d0c7633246a88bcb04560ca40448421028604ac61f86f3192e052c45a80a3147610841f58529026a1fac11383850ea204641bd83db02ed028e64f817911761b5c18988b5147618ec210814b01460a941ad40a3947604d43c78e35138238846648d5104560ca4044800b028604ac61f86f3192e159415b8133146214a47298a0113f637843f584bd1b7239f43458517119a233c37485bb023e0b74644881f0dca10d43358da31ab60bb417784931aea18d42b78073042a160c0bb85850efa16441848e4b1c761cd43c58dd91b8a1f0c2f3882d093e028c5dd858e883b12c403a8634871b01dc3c78a3706c618d20a4c0c702910e1e24181fd08390c4e1f5838c81472f8433a80a3037a0646036819085bb1b9c2d0887b0625047e7218e450d86254446c84c9023e17e20bbca37022a0eda08cca3b0fd60e143a889e70d16149437d8637138228dc28b811502ee233c1db86e902321a743928386829728a40a582dd010e28aa16eca3b145a279c32987e106ca1fac50288ad096612ac1c2890f0ca228da0a5c14b0b8508d611a82dc8b8728ac0438a28829728b42928a3b0ca6279c25986fb0fd610844e0851706ca23340a581430dd204cc51485c3096201d431a45c3916a0cec0aa430b83a20c2c01b82aa8a53100c1f545098c861bec2e1431386261422103c137040d073651882ab0ed61f3c2948a3082bf07340af86b085d3394c17444e788ea1c5a220c4410bed06ce0d98e4282eb09d433241199462132408c864d09ce05d4374402780b2009a372ce530286072c09586e50cd523de26181c8913f026c22446e5903e30fc379460d8de632540bc881f113d0676372819d0c1922ae496892f11550526518895f0292101c0f5806b01fe064a0a4c1e70292064a270c4e1007213e224ac12b092923766ad849f092620b446e833485bf20e4218884f076108d611a82de8e4b167447346679922199c335422f880208ba379c49909de22e20afc15f000d084e37d8212813301f404c82aa8c7f258c1f540f9837a03e228fc5d50285098621086d3040e050a049ca2b0266024a0b7c0ed01ee16740b788e6840f04cc0dc40f981f2110a091c95f1382224450286f30cba196c21f851f0e4a131c130411f8c7e110408f81230636081a47ac6490dce14c2297c8d30a5d23ce2818afb0a0114c62988ac10a1923c665e828a90df1b5c437461d8512187220dc41b1471204e5148bbb10251d7e6c48582897f20b425f85ce8c6712d46a9461d893222e229fcd67096a21f20b2c53f0d9e0592222c0e308890cd671087b11b8a16243be833488cb0b3c319432b8c3a1d7a141c4650655082e1058282907b20fc572883c885b22cc21648eb8e9e22cc36848cb8946232c0ef48e989be04e2296c6fd0bb6184437487ac8a0f2134283852c8e53021c32244338a9a10ca0f9cdd505b1077651781f303b9184e37e86128e0f1b746b9420f8df2177426c820e8407184410145c78b8e1c1c0e44725918e1c92096c12d0e510b5630881c909ba1be410742a7946209a4153429f853e0b52472c11103a923265f1857717c122f6115848e90df35cc436cd890f6121ae6dc85588c670c7c319485f92660dc2420cbe30c562f82384cc891922127445e4207891a081a2f3c4a5096a22da2e7cc89084a20b4434866c8583213442041cf8f7a0b0438441cd839e0734358416582ca318a2cfce43015a391219acdad0b3d04762f3811d066915ae07086570b9d0b362b582cc845b08b4166456d8ad615b215bc22d0ad9082e10582b6853f082c14f458390d6160a3e1c86b1b651ec64358db084b309644374089811221ba145ccd705151d66637886c8ad315a451744ab895628ba307c60f14611c663d88a3a8c9f258442f45b382e21c620a3c5a3028d13ae3b684ea8847193c46485b3084503fe2d180fe89431f0c3ac425b8942096a266c8910999227e66a8cd10516227a46bc4d30995230e5f18be1118619d2259ca2d0a4a12ca451cdd91b72371211dc23b042119b6336825a8b3f37646e0859e8f9732f425147c391ae) (ReplayFast.packedGroup 6 0x28a401c8087179628ec4e087eb00f6032c516808f199202046f08435193e12f46dc82890842147c11788f5187e3224379881f0cd602dc210807b147627043f58081146e032c5168a29007202340af851f070e0c9c08a8067116a0cdc15282a101261a7c06c80d101b613ac082828d0f5607ea05bc4b10116032c5dd82890652022464a822f187e05e40058c9f0ace22ec16684d10dba15c45168a37070e04545148e7d0842394c1f5826107fa0fc412082cb012605dc34f8da3016e210427583df0b1e354c46e415f947605c4236850304820d6a0aac3df0b09048e1f882b1095100e601c8a28812b2f8c46485550aa605fa049c0cb145a28ec3df835b0d76140c32e85a6807328c44af812311221ccc0fc807b0fce00e41b28a3b1382040c280865d073610fc2cc4039824628c4448873300f6108451d80811382040c51b8143012a28ac01c833b039a0904049409594761f9c21088ad019e07c4290865d040e02541ad85028247021c51d89c100f61fac0658a2d011e020451b84351b72048c1b083630c69048e6a88cc91476270403d87eb0196327c5e5822b065202240058567056e048c5158a2d010238d451b8a311cfa12f46f08e210842147c47a8e530da6050c2148c89026630fc64a82cf0de6368c0bc881f117619ac36b8d5b0396124c6ba8e431c8a15bc1e786a107be19d419a85e7105a127c5dd858e80fb1bac03e412380f6020451b806704e6048c1b186348247019c03d8081146e09cc0458260823f213c21841198d2a187a03dca2914762b7403d878e813f0a24379407b946e09f404f807b06c618d204cc1ed0131027e51d809f15ba1e3a056cbe30afe2f8204fc09f010e28aa04fce35147609d42108143025630fc124808900161b4c13e8133097a0b3c6d18db90cde33241f5851f100e394c5028de115ba28044fd8e7d00ce04642e083271c42021c5e5822b0de6325c2b2827f1326233c46686e90b76055404f817911760b340af8a3b04ea10840a1812b187e04640438bcb04561bcc1248089192e2814729827d0cde0fac3698133059e12f42e0827f119e23343748e7d15ba201c28f8cc91b4638844c98155013e05e4005856511760b3464f8a37070e16ec4e083f107fa13446dc82391bc228044fd82810e660b7440f866b0dba15c41ef85850efa048c61f822b0de60b7440f866b086a322471a8a37097a36e445a868b023e16441848e4b1c761cd43c58dd91b8a1ec42498d5d105a0a9424f87bf08ee2eec05641238c6a01e415588b309d60724290883f09c2212c35b812282bf354c36686fd072e08d47218e45110a25444a5831b148e091c21888a50f6e132a091c16f024502b6420858e813f28dc1c3812b07e20ff4099842104ea147c51d85090df60e5c0f68223055a0abc0e7830f0c6a01e40bb87bf08ee06a40d380ad013e01640af830a84471494403827508420a1445a82230f6e0e12142c63500f20aac45984e082ab28b437d85251166055213fca3b04fa2b7413f4119947609f456e8091050a264c08c828705d9046651d8285132619bc21082750a3e02442dd8d51146238d40a1812b187e0924044800b0da609f409984bd059e368c6dc8cc90472201c5028de115ba28044fd8e7d1c42040c39988cd05ba322464a8565056e0a1c0438bcb04561bcc6488cad096e22ec36b88b30d16046408f8c9f0dc90bb6210827507d6050c099837f02ee01e431a42e18c4a17e2143c807145a1bec292808711660552142ca3b04fa2b7413fc2750842050c0998a3b100e270428b835b00f218d213eca2914762b74033827d0f1e28dc1b182730c6909f651d82750842050c0998add00ce1e3c51b86150c6908e620183ea846f0cb443981d4846b327c516824901121b9c64482890c19019e13a80668467132c09c88aa804f112401381d082eb278c23e414b89fa22cc3a78521103621120a4c16b100104d627a8ac109e5040e4af8597119e0db2033c5d100cd032e51d86530f2d01ce51b81150e41019e514814b00ce01cc04040c5837a0312039ca3b026a1e3a033c233146e019c03b83630c69019e0338073151e10841f540c5837e1ce2039ca3b0842032c039864111e902b611a819b08e201b408180fe80eb07bc3d14073815a032c048808b04c228ec4e0806702961fac1138421000201cc03a835b02ee12c428183eb0cb619741cd827d0e9a0aac26180370c9617342ce87c8815b108451d87eb0296019c04680cb138205d40478327146e045411388b506760cdc19c80910622022c21e863f1bc202b43a88073020a081c346827f018a1a62056c14b147605246a98a37022a38d403387eb097a10841ad81770e561a2c23b83eb04c20a1422f82191b4602b20fdc543110103161fe83f108be07ec3de80c501fa239a082c11508ee121402083eb00d20ff41f887f4819728ec4e08067064e05246a9814b146e045471a87eb097a089c2108a05067a125431f8de1010e0fac09983fd050a0fc408280910c6a01cc03a821906b605dc39584b11b4611dc24188b5148a1a2c05686e70b42239c334869c815b18ec6648421092a30fc124808900162f2c11586f3192e159415b83eb1c4236e473e8a3b1912078c6488cad096e22ec36b80ad0dca327c1c287b7042502b672280ad00b2032c057423588de0bb2119c087145501f644e807c8463)) (q (ReplayFast.packedGroup 6 0x322421a8486896711d443182f2846708cc51544ab8b461c7457c88ec894728ac28988ab11ad1286034832c887f023c5144245945603a426a81210f75062651b874503122094122436b946e231429c41439472105c13a81428477034c0574215842a08ea17fc1c9087e0daa156cdcd05fe373a14ac2ad0529125641a8536892713ec5154359837a0d62157c2af1b9d1216373867b10c1033640284fc80b7033402d80ae88fb023c514447988360efa238c0f30dc111be4af88e6889b1f4c472432b94561bf42a6832a888317540a141218272132c09081d4852b087c14a443995a217ca21bca2f140a05c42e8846a842728ac4598212883b28ac2a688af02710df62d180fb06f9101e269862501790a96459874f0cf220e41a185210d4a0a9213bca3904ee050a1dac1c90e8e20321aec69706b90dae3a982aa866b28ec3fb8062866328ec3f58062816b02d417842b591660e72148c0690a4a06c20d7c6a50cfd06ae2e98838831722a404887770ffa062c4468a05076a28ba0c5c8750315067619a81d4831723144b9818a805300a4024418b876a28bc048840714621ddc20e8a3904d2036406883310e9e22a44f180db09ba1f1c31886ff035e1f1414882b50a86062c2018295044e0dac0d585e903390dae514836b010e28aa20ec0d101b619620d7c407146202443bb8a3904d20cc43a788a907ee25cc14841ad835e06b2148ca310f721f1405882b50521104e3bc840d90d6375a203c40711161302203c4070eee22a43fe80911119101e43b84c087f7238446688df07eb175c2fa436394720d8c0a1435389be25cc1a941d983da07641cb422f915e08ba1e9c26907c50d9e51882690dc502e65188269017107060e083d306cd051624289ef146d04f607880ed018623245154135828a04f409a43f383921364318425984b2318c0448249187e29f4632413f8baa04fa15cca3112c2101a0d3c1a700f507e615c81f884c3098451c43ef8a5a28aa11ac23514710aae46382aa85031b9c140412384c6048a020c7e70081084e1098a2a87c7125451c43db8a0e28ca1ebca3b0a2a2bd428043cf87f628ea14ec5db053901f64b2807c82930d5c0a44135826a28aa1e6c531145d0ce619c8dcc87971e6451d43c581b6038451d89e308710f0623a89c310c61c321dfca39028629e41f5437586ea023c51442d985b237546eb84bd1b4a15621bac88706ea28ec517865d0cb61d32189c31314650eee4628798815702ac51d43b7840a10ea1c6c69504a10e1e03b863486eb02441ba8a28816f02dc51d437b91e628ea1bac08f010e28bc226853286db20ec51742038b4a164c101434d946e0eec53b83b686831f3427b433b9466017c3d082f3044e1fa219ccdcf0076198a18cc33906310cd62ce86c6852f1d041b787bb0faa0a5a196ca2b09b2152423c42918a860a4218eca33044a16da189c21905e50c4610a823c860728cc23183030de10c3e0b886530c921164516424b8d9211a4125430b8ba2188a184c7ff14590bbe51d8a050ffa032c57c86ca85db169c51d42dd8c92270c28b418594620fdc415417d82fa06143dd42c988ea1452162c5d507c50af63b588d0855f214c42c8a4685571c9c38842a592e61fc2150c4bd1b490a7632d831c850f28bc324855e850b22a41ba42839bae1de2140c1ed0cf6064a0e7c1bd037e073c15e82c503a100c6518840100260054018427f92c20f9a13eca2f0c2211aa11ac4190d5d08c60f38449004e03d4221422f8ed60d02111cc9102f232b434041fb844a0bea0fcc2890652316445c8c930592128403d41df86c60d8431a41cd947204ac20983f307c9072e2148a36834f10944654177993e19b20b7c8b30a3621120b1ca2b179a030c248414f8a8a14ca0a5cd510a7d031651d86530cc102e6518831f0c5d02ae329850e80ff28ec4f187e080f70a241948c591172123c21b8709191210940ef8869094501d6048808f072d019e26486d4807309d45148067007201ec51d80910c92162a033c0871455018e51d89c102dd00e65148039010e28aa020c76b099900e65148041147600e403d806700ea0d941aa8aa1069a28b403180411476278c05c4063946212a4193808d05660ab4276846d018a014c3f589e309ca142c055847501f20744031807f109e1d3c21840b9947601ec03a836508fa01043f580b880eb01d4518803907ee10841f54075808228ec4f1804114761fac05c809100f601d402040a389d6072203aca3b0fd623cc0a584eb02bd01065148421008200e451b834b07d501060d3807b147601d432e865b008200e41fb8a31019e12c401c8a3706960bb203ac09100f6023c37e8532808300e40d4809100f628ec0d3808f087a28dc1a58115070e108445a8337039605c4118848508ee028c0bb8751053a08fc020806900ea29141f7842b02c61124186814f07cd072e047809100f61bf429940a3877e0f0c1e283c10f7a16f40f18683014506a61fa81eb0505069e01c8a370696024451d807b145a19bc21e417581f61c2a0b7c5a70a01057e51d834502e904160798442812728ec280850b02e2174a01cca290072024a05bc39b0a01024e0438a2a807328a403d8081146e00e41b183610c6900e603d8081146e28a401c809300ce108419e8133062a09cc31a409380f6020451b8a2901260d8c1b086348127) (q (ReplayFast.packedGroup 6 0x3600683b481bf037c070447185961a620d6c1ad145904a60948a2e880b1acc51c415782ae12721ffc5b1146d07a61ff81e886a30d44238433581b60cd20f2c63b0809055e1448498819309ac33b400782ae07940f780c9000d041e08388b88d13215c45846878d121a1c41e46dd87be161a324c0870dce28ac51d8649011e024427646d791660dba260cd5b098236b2335c6c7076d09be518822504dd179e00585e6851f184425641b3836619ac123828e8da735445188d67096a21ba0b1cbbb02c51b367218e450d220f4446141198b5604621ecc1b30cd6291a1bbc3d9046509961328376880b359c38386b086ef00cc202821b10f105861bb81608b1735746b7858a8aa318cc2a846cb84321e320e1ccb5038632ca364c01d003611fa363c0e301ca102a078c0f101ee102a35bc013002a11fa16eca3b118a0b72358c86d0c661a5a336ca3908320d2c1fc453b8a762524336428f9c8639140d986c312a215ca02dc05b145107161c9828e800f071400346af947623141ca82dc894f129c33c46a7887236b20eecc5903b91a963248a3a8d433694436469d916e18da34cc2650b7118ee383863a860b37341828dce8d2f356c1a4468d9132129a31ecc910c790d2631883488d1728e43ca82348cdf1da4337468388020c7c39f46819aa613bc13641fb88d207ea33fc6fd018119ee5168c9f086a1d8a31dc86d0d5218ea333c4350ccd19e621a87e4881b10343bc406792be188c34a806703a914a651b84170a5108de203823681331b9c04c40438036006400981ed0dce009c5144029808600a2313cd5b0c4d196634a81d5099208322e1c659146516a62e885a8894b357425245ad945e19242d6440d8b86103214ac2951461064651588ad0a9a1bec3cd407180e2064233bc1b9059e08f2337c7270b3119b64a381d4889b28ac26f844d018119ae72189511c8919a613a841707d511fe23f87648ccb13bc45e882e8b7b30fc24f434990da18ec42e8d6e866f127c416430983fa00f42de8337069106ae224830900d206aa29fcda310463692239c95f0a7e28c20e7c473039e28c21d9c8ff07650a2614488b90eb21ebc24746638e5e209a330c4a70fca186c32fc4350c7d196619185b683bb22e40ae822a825304a40ee465188d21e82323ca37082e0d32160c51b0581190e4af8676886f05a421b46138bba184a320c48f105d148e0e185228c7f3274417463d994e23c2115c22b11721d643d788bc8c3b17542a945f3987e13bc30e45a189de22622a1c5630a8505e62c785a10aca05e42f9452d8a5a28e2083c5d5020d18ee6c587b08c6f362c3e145839b16160a28fc6dd0a3d18c636e8d748c5f1b5c28f46278dae35d2145ccbf0515186e65f866a84b3096464a45ef84b2325a005c259001502260448c948b43022464b458f8112002a24ec58f0939127e2c7849e8933163c649428985121262194c289065108ae115849889c3100c20d83ea87e713840e440cf940a033a1dac00f0b4109160728244835f1d341da40e181c206ba0fcc6e907e5069e0fc81a68ba7174c51745b191aa16c21fcc3f914710eee1dd8a3a80ff01fc51d435986b228b2242c1ed090912ce4e084b288e305ac23844618bde28c20e0c46103810cd606f833487a70f4c51c46158dee28da101c8cf0405076604881d88247048c518460d89a6124a226c13908990aae3b887fb055517d60a485b48a8715942a145f3917608b22a1c5430459095e12b808905120ca22f3ca2d193e10d42b34257811e095a2eac22b065116d651982cf0639095e66482b70baa179c14483290de6154c61f8a3b147209a40e583d307c6106c51b85b504ad13365168c9f086a13322f3cc9f145a002c21a85668bab002c64b85648a5328dc1a58528884b176c21245d38bb612b2212c6fd06a505de21281768297052c51845b18b621bda2e4c5b1040112fe4b985c9049a07520bbc4bf02ed171602f870c8b87156c31342d592e60b52183c30705e10f8e51c841907c516be51d87eb13ce0f3a23ec47d01220e5a2d3c035006617d21fcc3f902560fa2206cda50ab610322d0c6351451164e51584d90dfa124a13cc34b04f2085c11e458d810e28a22c5c6ef116d15fe02f87de8af7177c1f444b9900e28ea21cc8b710e2217425c431d94660cbc18e43138af60c4a127ca2d0e0a16bc12743219456186c31e81d485bb278c16e420d887217e20f4c46703d20c84106457191c628aa2b7c3451475131e02f8456892b20dc24a43f581b603444af84c707e9157e51c82690c8d070e35381c31459072e1b288c503951556518803308020c9c13484ba84fb28bc1cd827c8aa7314427785148a87088c45d453f92c609520b7c84d02dd14c6207841514890b963f7849e85c70d940a283ce83270b9417181928a5f203c51c452d847216843d443b7876e0ce2157c2af1b9914a651b823f07860d3228fc56f0ae221746b940c1818228aa28ec9730b19123e144848e87cf28e420083e68a2b316445c420381b20374070865b0405142637a8a2e8a0f017c0cb87e280ff231403f44fd88d203e2137ca3104de183a27dc145100e1c6227bc41b0832174430b407380e60d34059811708361e0a27ac0910ba20762276ca2f0dfa10ba270c73d0e462032266ccab1981132e4a4894f148d13066b384b5118104662e88118896f) (ReplayFast.packedGroup 6 0x28a23acc7fd14751d4e5dd84908ca30cac0438a288b8f03ec3284505862e28a42828a3703be10a2282c74f145228ec03f87fd0316196c32e839b0b8e1414153474994762814291c5231475009e00980190036009a36cc10309d61b6204dc7a7013612ca3a2c9b5147509ae5188327037209ac01584ba8e871fac325473f8ffa28ea291c7fd077506060c087168617106c27083bf0615144e289869503aa16ac291428b8d1a0a2a055ca3b13ce02aa37fca3b07820eea287ca3b1016197428745c3945a10d464f8c890baa022426685c286c7105c1b1406f84461bfa02bca3b13821b643c8405580ae015417c406580ca01ba34fc795077d09de3ca82768c93192451442c9918a0b2231ec22b18a213bc34f45c3845618f22a3ca33043a170a267c1c90a8e133a29dc96d12b214ea145cc8909de0a2a0bbcc890baa022430e822318a230fc27788bd02ed19b63368c3e8c83359c320473d947228a451b81df085108ee277861a805b00b411d46419aa215e4320418f914e063c1da41eb80be07ac23381968c93023c3248a2e8e730a5c35346a9911210e2332c1e510ba21b221cc69d10fe10e22c1c5850d52160a269cc510cc9044651584d30222124a39ac08f145e28ec37385d1010e28ac37e80748e3f30fc628848e8cd30f74334829e8e3317743c04711811e28bc2e886e700e91b46444858710fe219a245ca2b0dfa122a2e6c5cd0c8d1a160c288e68c831a4c51884b502aa1b4c3388710846f174437e82368c5b28e41f8840f07d5159e01a85f8848f15cc123455b945606cc32086c2801327844bb800889031d0438f43738a3612041b94347915e137c3a486d10e86151c1a343519b4628cc2ad85670f16043c316871884a31a540ea815904a10d1e1a3835102410bfe29082fe8ccb30fc33242e98c6e0ba42238e350d091a7e45e861a879319d41e4884084ef09dc51c42e1945622bc4744277882e09da0d1c4c905c106860d181a10d3d1cae0c583448e4f359c38386328e4b074c41647118f16219c392433387be3704338877d0ef607cc2c48333088d082e3ec859b07ba1c4410547259b821dec16d87188cd318dc1684333866619a238ecda30aea37042b3878b021e00ec38cc7d90b360f7414f871185a21b8e31b82e90dc61a1201dcda30aea370401d466987ba18dc334470d8f161c2e41986368e13096400546798bde002a31fc1dd0bdd186e34686790c7e186a0e9c6c90d6e074a16ccdb905b1069e3388427097a069a16cc5a1084e370416c403b9b4600ea353ca2b11661132319cd670b0616143198692858f359c444870884b7327c516825b0e11071e2c185850d260b0c16381c70fc90a964f183ff0549161e25286a6888b12f42c3403b888a03b401d45759ace15d2222cda314661dec222803b9ace00ea1f3c26307cd1c2634e863308711c1643386330d4d069e6d2886682ef1a3414541659912059432f4061834e05dc6ae806082bb0ca40ae86e083bb18742ea81dc85d3393417446379c960ba2318cd5d0c610f7672983dc8acb1d7c2b243df87be15922c2c75f0b09160e2c185848b0f160c2c341d79132075a21cc4390c6d1c0e21c8dae8b4322dc6d741658b4205921ecc3d91455057e0af8a3a8193087c06446f38de628e2358c4170d61135626a8a3a84cb099451845a1820e1682380c2cd0c751bfe45d85430c75142e51d89b513b6142a051c66f014504c651c84010262101237dca390696170212dc4ef04b5189651d8803119a0f3a1a0c62506811bde644867a8db71dd436d46f5843209ca083c1070dc11b1e628826c89c728ec271850e8aaf22143da86c70d9e155a062c0c514751bce20b834b077d1bc651d89c10b5d1abe1d486ae8ddf28ec4f188c513821fac1e746e582660d8a271caf90a0509ce1658272882728cc4e084e285431dec15084128dc70a0c71044138ab6104a213c4270acd0bce44d82f5113e0bca362c1a3193914465008510898b13140ea46b188360f52335c2a30cf519862e0834b147114f640a853c8b6322cc40185b089ab1974402850e868313541a042a5872a0a920afc39b02bd06ae0d58a2c849f093c516465f991230fc1448c910546322427786608caf1adc33541fb859e07ea320c51b07790d266ae8348849f195c127458b98a2162a0e1cd6711761fb4358886d0fca070c0b3428b91e2197c14543d983660f6445383b48b1730fc27786408aeb162c6d6435192e615d209dc13b06a1031646280c4894f005400c87b4864b0d44192416582ca13bc25345519ace1544136448b891628aa1d0c58f0b36111c71a428387421b1201dc77b050600ec44a855882cb32746538a2d0fca059433046e18652154a359ca3b13ce1fac281415794562f3406181568d33034c0234247848e07520aec15d05111a2618086888d1f151c47b46839776127a33fc55905a519de0438a2a82bb057428a41078456057408340cd819a07221d6c8b30d1e0eb2334c2d1053d162671385888c77359c2bc86330c5d16c63a38384898328c46a884c085a73754169459598b21d62199c3330b29163e39a85948b131cd471e45679b8e376a2b2cdc50b11158e2b18566893b163c2b2400b801615921eece7d07b90b4673e82d08933281451d437786ee28aa1d9c14507650a3e1478a2e84cf099c34143b58cfe28aa070c6691471))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee277807a8e1b38843c582a9041f38cc51b8e21088e083a350c2a9041d0a866e082a0826328e4134813084ab095451545858d3a069a2b2c5850aca12f435046d19ace0b1c44481a68d9b01fc6f044ed8e6a28bc373809114521a94276808714551aa61fb826907d5199e2c886a887bf36946dc83de8c5330fc24745dd945a327c33345478b7e1772255ca330596151a1c9c393095506460248069040a042c0ea870f032117763e584ef105d16ae31486b10a050f2e33980ae864b07b40f084ec863f06ec45042d58efa04ba107c591041d04be2c8812e841f1c2c14f412f8e1a0a7a005ca39145228c40978a330316022c6a9865d1912314412c800b12e61b3410784cd0ada076c06d82d5087e332445d862f0bba1bf42a4839703da017c21a8c9f0c2616ac6dc8de11b4a021c5e58111070e077421d81df0b7e1f9434b83250cba017c5188269063e0a4c3ab43258796388419286d10b690f2e6648c510cba32246a98c3f09de123c1e547118cba28cc02f8a3110c216d2368c04f10c11b36517808f14511aa631b829e854b28dc1528a3a87bb28a40478a2e853f0a7c1ee419d833a28ea13bc2771471133e3a684ce8ca328a43888a3a86e728ac1b98a3a8823104451c409b8e36026c51d436386c628e22e9ca2f0ba628ea164c2c91475063e0c78a2a8c6700b451445ad810e28a22c1c5830c65143e24c850e89e31cd42d643c58ca20f12143c735050e28ea11bc73509e228ea0fdc6a9058d05be368857482bf1b34514412f825e178c514412f89b625cc2ee86fd02a20cfc3bf874f02de08da075c32700be07ea055c74f0efe0cfc0c5872b02be04bc3ba80aa81cf192407580e70e2611d417140b59466087c05a428b99120a2a31eca29010e024432242d1987e18f20b2cc510922059214fc2d1053d1d7e0b884b90a5628cc3adc2cb08d91cd60478a288cbb1cd451444979476197424b424f849e28ea16ac2d514750e1e1c38a3a82f705ec51d46d98db228ea3a1c74314750aae1558a3a850b0a1451d475993ce28ea395c72b1475028e0518a3a8827104c51d41ab835628ea2d8c5b114750eb61d68a3a8cdf19bc51d45ad8b5a28ea23ec47d147517262e48a3a87ff0ffc51d41cb839628ea255c4ab1475080e1018a3a89eb13d451d44fb89f628ea259c4b314750dae1b58a3a83b3076451d422f845e28ea0c5c18b14750f061e08a3a86db0db451d430f861e28ea14ec29d14751cb63f58a3a80fb01f451d40cf819e28ea03ac0751475040e0818a3a8e37218c51d471990ca28ea37cc7a7147515ae2b58a3a869f0d3c51d46bb8e3628ea2d9c5b3147510f621e8a3a8d571aac51d45618ac228ea1c2c385147516662cc8a3a8b7716ec51d4201840228ea1adc35b14750e561ca8a3a86f30de451d4397872e28ea358c9db147519fe4018a3a8cb7202451d4653919a28ea328c8d3147519364c98a3a8c5326dc51d4615900a28ea2bdc9e11475153e4cb8a3a8a97197451d453d8fe628ea291c8c5147514764dd8a3a8a27233c51d451195f228ea282c9c3147514064fd8a3a898b261451d4451940228ea226cadd147510de32d8a3a885322cc22843ed90ce0e621f3c329099a02243248c8886f728ec32e87f906f50f2e1cd8332823303b407b81188737161c28e867a873336e425e872c849f093c37442d5884a28b41cc82d4824f045c30a40cd94561bf44f1851b024e0d3c19680cc870f28ac37e8a3712e623144f185390d4d0d1e51586fd08990d1651586fd0eb50c5e5f18be1027a15f428942ff8f7a139215ec09f18a23324247861a855728bc32986f904e10a164f189710a2109f634a84f684ab1ba43d681c881bf1d1c06f41b58c3a08ac2148c3e832306440da864c816b18944218475016905ee36d839a825f28ec1a283ca824b0e6c51d410582d60412086c2cf0a8d03165198da3097a19fa055c53d108501fe03f85e3145101fe0928a31080205ec03f8a3701560d9412a40ab9452049439a855502f628c41938031015605c451d8653145a08c423a807f146e04b4224865b082e0a9c1138401140a14143af8a2b0dfa1d643288069062e1aec0d88117021a074440c87e9018a15ec13e812f0c6a138400086130a9d09f60928a3102f601fc51b841707ce0316514807f03be28da055c07f146e04940bd8a2914620c9c01887350802155451d8a050ebe28ac37e854d0eb20c5c31483ed06ca02ac2808a2d08ea10dc118407f80fe04940bd8a2914620c9c01887350aaa1d6451d8a05018a28b40b8823108ea148a092c17b062e28a413e875f1456153451d8a051452023c2e986fd024a234c2e8854b0a9d09f651b81df082e0efa092c75914762814514831700fe05c413e8651145205ec3af8a2b0a9a28ec502807f024a023c2e984170a360aac4f182ff0d6218440c484c484fb0efc18a8a671476148c37f8387096505ee0bd8a3b140a14143af8a2b0dfa1534514808f03be174c51b8375068d05ee3af8a2b0ca21484282875f14561bf42a682e1115e1d9438c8a3b140a0c5c0bd87650ebe28ac28284df0dfa05442ed86110e9a0a120bdc2bd146204843ba87d704f9048651584df115e1d843dc817b02411d9618b841b077d174e32d85d28ec7106c1df447988f20c82149ca31054e1554200803304320a4c23681b9004a03bc418475f810e) (ReplayFast.packedGroup 6 0x11ac1b48c890eea2f2c2ea8089099a28ac21a8c9f0ac610dc2a585d90b8608ac1668029009228a40148649086a32242358369193e158c3ba8bcb0baa022426685d90b860b341158a2b086e152c6dc84bd019e14fc6a9862f0fda023c3b08582809336940248a290c92322428f87370bb901262a783de805300a425e8a29009200a419c846b02e21cfc51c8dcd1b9e215c42d8775145622b42a68649037a0da40c880e7028a042c1db849904d210dc2a58a33055a0c14180874d01461d0c32985990e8e18942838227035601740f181fd08be183a02eca2914660b3c02f8475062618d2014c5d900521dd45e5822b08d60da432485c3145610dc2a58db90ce201745148db90eea2f2c115846b06d21924644808f19921774514846b0a9610dc3ba8a2b0a7e033c6a98369179619242e18c9f086a32243138093011e3322049ca2903f61a4c41685850d9203c44588bbb093d01766d2854e805300a451c878b03e61b34514846b06d21dd45e58c3f045619246448a39011e33242ee8269064e0124515854d193e10dc2a58171086a126439f88ad0986108401c8a331b4a017c37e85d10e762eec26380a305c20ed41958db91aa637042c3882d093e2f8406a805d1452035c034864901ee00144618449021601ac1ac829108ea07f40a982e308be0fa202ec6951162232423082950b3a100c2b3402985b628a402486490eea28ac5e5846b06d2327c21b854b086a322451c85e900ba01fc0478093187e3324710822b0bba0b4c51487751456024c10788ad0e7e11ac51c8e21064e012421b854b007228cc02f86f5005228a439f8e21093200643da858f053e18dc4198e35077611d42d9863480531d34051818b024a0bb40d78747044e048c05a8a29147200e4519873f011e1dd4515846b06d205c424c80290a1102d63da81d10b1e036c05a42d39ace1d34051818b1b72354c0bd82ed07e637043498da502de219c41686c911622eec24f405d8ef60b4c04980490eea28ac23584370a9638843a68db9031605ec6d2855900ba28cc514805f147211ac2a584370eea28ac0248e210e9a062c17681af044e04943a380a30e7e22bc19384990072023422e8a291472048c23584990eea28ac39f808f06d205c4014850888bb1ed42c7829f0c6e20cc71a833f077602d423a84b303a216cc167405d945228e423587751456192402486cd086e152c3a6818b02f60bb40d782270146354c0478cc9187e0c9c5e58369193e322424c8d670bda1a8c2ab873f067e0eec22e847500b9155e71a88330b360a7c31b86830aad17b63da858f053e18dc41988eb1c6917a617480931c41176651c807f187d153e51486491912023c66485dd09b514fe51c80391acd136e18386968997175c26744c394521cfc23583690eea2f2c61f822b0c9232240478cc90bba024c515854d193e10dc2a584350932359c3a680a3086636e46a98dc10d260f2c6d18da50a7e1b6c2eb868f099e16ec447889310421cfc28480090bd217b43b388e70a9e132c32543cb94523324644857510ce20b436480f111622eec24f409394721dd4515846b086e152c051822f01261bec51b422f94520fdc519826f0be900a65148649037e07ac19381ed0086131c2838475028a00a20c5c54d0316176471a84c30ccd036e19f8656818b28a400b80151456036c2ec84db0d56124c33986ec809311ac21b854b0e9a03143ba8a2b0a9a1264024872a818b28a451c86490ba2005c00a86750d6e13bc235836919121dd45e585d501121334515854d193e10d424c8e350e5600e46b3822f011e01fc6a98bbb199230fc6dc8257020e22ec32f849f054612f42bc87270d2620b4353887d0b4237040f982db0dc60f2c062472b946617441e5c77514520cbc02f8a2b09321cec514802f002e0054515854d07960d122fac5f51451024e39580928eeb021c514446b8eea12642e8843f08d51dd6514808714551c1638286310cca109a3b9c69d08890c1e0518d5280bb28cc02e8306875b13ac1d641278226049c51d40cd819a28ea36dc6db147500260048a3a87f70fec51d47718fd628ea3b5c7db14751d964c48a3a8ae315c40e447438bae1a3a39bc08f19911a9e34987ed1b721a9c0d342a190fa0a82394c62f0c4e05d2392ca331b461a5c38d43ed87da28ca0d3cdb9034d1c2e31b84270e6d111622283de8a8f32245168c9f086a151a0b1c1631451183621f8cc881c728ac2ad81b30c19019e071895f0ba203a40d180670b460a02333c833110a199a363cd510a1e1b1c3814657853e38d438541a7834e195c33842a18e060a82371c7d90b361b8c14f46c59ace28c46a884b50d261612244c5e10bca1222090c9731456153426f811902411a9e644861b0d2607ec39285848b131034174c58907420ba414f458b8d8a327a287cd51094a161c3818da50072052a248ca2b0dd2084a212cbbb092213bc644863d0cf50dee6a884a50b1620b2184c0910e5107be4b98a2b11661bf426f84250dd20fbc35340ab867e1d0a049c33f1152126428780aa80931dfc19f88a908ba02ac446881106f500a65168093005201240f78308857b13bc15e47619992177200dc0590036006433987568e3712f4451456582ea21742c141759b72159207dc0fb03ce1e740ba471394561bf426f8425116613ac12a46dd897a1b721f6cda307d9)) (q (ReplayFast.packedGroup 6 0xf940e683bf0f2a28dc377833f001e0f3c25c831904ba07dc19d809108c6113c0ad831f0c56026e51b83bd0dfa146c028c4a30929003e514832308ea014416781b900ee12ca003c009145201fc324812b084209d402f8323011a079c00783d708ea1e4c3d080ef01ea0b3c18c809b0df212cc003807f1452087c02f8323025207cc0f386330dfa024445f86070925001e17981d108da092c00382fd00ee113c1f4400f80fe28a41268d510c92087c09584211462017c191812903e602340f3817106d210dc1878263051a00041658125001e28dc37782f308ea01fc514815f146e192409481970dde369400086e90672023c6648c891796175404484cd1176164c5dd813d00fe28a432481290dde369419c808f199217546448089093a0adc26688bb0c5e36e40aa413d8e1a04f42ee86971b7219c209eca29020e2f8409e857d0319003e514807f0596003c13a81e70f2a09cc188827f044e08c441884750fd10a361468a2902e219fc0e98634851b01fc0948125049a28c427581f2851318d45144263945205c410f805f064607cc0f3824f000219fc0e9878c849f28a421b86e9024a00b42c9424d947210841e940079452001c03f424b945201fc519805f06460c0c3ad8456847707cc00086f5039213ac518423788120cc210fc0871451053e2a5814e841f36e42b241fd886e152c183858683f7021c51441f39452021c51541eb80c201020e9c07f03a628a20f0c1e5035d074e09686ff146d07160af8a311aa613442528040838319940d741bf945201fc0f0816909c906f63cf807e835f057c36e871b05a902ae51c8039035e17444b9824d080e02aa0d7ca29010e28aa0cec5e31451065e51485c700fd06461848a28821b04dc0868206831b148c4af86630339062e517875906d2148c0c58a2b09aa0f1421185d70ad1062e0438a2882ff0bfc03f417b991208ea0afcde1001328a4004808f145d00a63c58028828f369443382d90b11048e19f890310bd04862bc862f03a623c208ec63110d901fe514808f00fd03e61b285230ede0fa2067c59f02be1b3c19b40bf9452024445f850106ed01fe514807f010e28aa05dc6930081020e514841904d2020c372846480ff28a4043807e815b28a413a86f5015901fe03f8a2e815b0984046879480ff28b42d8807e814b13241a0407f945a093c322406d9c6a010202bc5490a8a015a032c6e10cda0a22013ca2900be06fc125802680ab28a40f681e1053500260488009093216b451586fd087e14ca020cdb902ea161416a40298ef60ba2004ca290012021c51540098012152c21b80a2801328a4352802900fe174424c86fd0a9a31441b485e7191209642668a2d086a327c61f82490aa616fc47882cd09de10dc2a580411c4228e45188d530c5e01545198da30a7a1e4c1348db9115a1d2425e8155146e38d43a684df0bfe123c00486db02f610cc5dd8547099e1d0c0ed888f11261c94154808b0f2a16345e5841d0ab604742c88617053e18dc41981f31b82161c04084870d7a02b418583790c95015651480f9146202941b48a2d0d4a06f402f85d109321cec0b8805500d611d405d82050dfa15342a580410e7e22b40908a290d4a017c0b885d109321cec052806b08ea1d2451b88ad0e7e03e41b48a2d146206f402a80bb05f201b40f58065040a115c37e854d0a9628e40a282e309061e1431282ed09b2164c05f8577081e0fc434d834d0856033c3a882b102120e72090c291065a13fc17681250aee1c8c0bf871681f328a43528369145a28c405281bd00be174424c873b02e201540358475065e03e451486a506d228b451880a5037a017c2e884990e7605c402a806b08ea02ec034832a81f306c40a28625019e00d405740cf886e152c26540bb9452174424c873b06d210dc2a581710e1e051405d80350c4a132a05dca29065e017c25740a5945228c419785d109321cec51c80a504c6033c14a80f9017628a40528a391462098c19780cf052a174424c873b01f219cc2a6834481f328a4197805f015d033e5148035019e152c21b874d093200a403f85d1099e196c21986530c02153445786fd09be17fc1708345068e1a540c689770daa142c3e040a5945200a403f85d109321bf42a684370a961d3445784df0bfe029401a84cf0cb6194c3008433019e0b841a2848b0d2a06344bb86d50a161f02052ca290052137c457854b086e1d34518832f00be174424c873b0dfa153451c84af015e0b841a281210ce628dc002821f071a0a3408b81df057e02941ae40cf810e28a203fc07f147102062e882ab01cd0106067849901020102021ca2901f2174435b847f02ce112402186210886051c0e2410b88ee0702020c10b019e024424c8040821728c4085855d146d042e51c8a3107ee09a44548a29012200a42e8808706ea1ad424540e789de322466486290cf5036e61f824918a213bc28a871f0a8d035621c82c6819f033c51580871451033e5148a330646035451484990ba21cec2a6823714661bf402f821d019d035618a85b6819f28a431a88bf02e2218205ac17102d214ca049ca29032e03f40f683f4805328a40498a29005228c424c8091011e19bc27581250dfa14ca049c087145501ee61f807a80a328a402885c4805300a451682ee809318c416380490cc901760aa8727009300e46d240298c92) (q (ReplayFast.packedGroup 6 0x7cc00386fd0a02114422684b1012213d445a833f003e01645178091000e18543088386803f145c40b8475096606f411380770b460a7400f84a30726100c27082c50641011e5148009146e28e41658087000209d451781f30dfa0ea437480510a02114425888b505ba1abc00f804680a328bc02e404780a20cb2013ca3904ea00dc20b836104e6089c01380470a0a14b2023ca2902be009c0038c511472021c5e581dd0cf2016466486f51aa20adc13a8361082e18fc51781f30dfa00dc7108c89044622ec31786ef1b4a11041df8db90c520b4427784070d2e0edc0234071945207b402f86b90dd20b2414e85a303790176352850507ad009e03f824114720d843238e3504e6089c37a8d51146209d41658215082e0efc5148091000e31440438bcb03ba19e402c8cc9056e004451781f30dfa00dc61f85d109e2017c0ec8c8902ee0b443178627004e01c41e884e6804f01fc514815f00b228bc0f980070dfa17441cb86eb177613c42778a39010e2f2c0088275199200dc7108c5103a219d405380270b9e083c05a84a50efa114421c81a703ee038c0974011945201fc51c827500b228bc0f980070dfa00dc1b285230a26194c51b86e9082e02340a18441077e0fac1cb81d90dce017c02e801104821bd409f8647028202a408082530572119c0de807101fd017603f8a2902be0d9451c8275006e148c51b8417077e001c0438bcb00b228bc0f986fd0ca6144c3748441072e1b9c0bb8cc918a218fc0ee8c890a860b4428f84351776017c2778c3f03b2050c0468e351c4218d423681130096114c263809910521ab417c84670d9208fc04b87b50342191c2c5848301ce0f2431881ea80b3023c514404f811e28a201bca39006d01360478a28806f01fc514804d02d600dc51b834b01c20dfc32382410c6901360268a2f009e07cc37e85d103b1013e03f804d145e00dc51b85d1069614a421a804f009a28bc0f986fd012213c403f8a29009a33240038c5103f62f2c31f863d099a22ec06b82c3086a0172027c04f09061d74055805908fe28a403f8cc9000e314451781fb1796077431f8037146e17440558c89044622ec294834b0eba19d431e805c809f01fc51481a9006e28dc20b834b04ea013c3de80ad009a28bc0f985d10dfa1b9c23e40ad815a00dc51b8417069609d41f5838e815b06641c483ea815707cc37e86e708f90166514807f00260164424405d9452057c0038c51145e07ec5e581dd0baa33240bc87530a8e322464f8037146e105c1a582751c6a1bcc1f5855d187e039c6a884ef0c621ca42528bbb071e1a74363826d0afe0d42027c275006e28dc1a58410809b023c5144037945200dc0478a2e808f0e6c19940398e160a7a01bc037146607cc37e80aa806f28a40f98a3904ea0c8c01b835505960874121833f00be11a402382fb0efe047a01bc1f30dfa174401b8039009e121423e40398c6a28a201bca290c6a01fc2e881f30dfa28e41ab816b0e6a121429383970a9215142b78126800f28a451c8007011e28bc01c842104ea00da023c4ab145100de03f8a29029228cc045810d083d00be0af8e35146e19c43c582e910661dec1d08dc1053e161c06786368047137c2b585b10921008612480890456088c45d81e50ce2109c6e68dcf02de04a4335400780fe28a451c808f145e00e451981f304ea022c0468007146e0cfc29186fd09ea00840fb84b905960b3c3af8261079e013438c40219452023c51781fb03e602440038a370b92174437e80750dd60a14291833f003e128c3a78536803f0cfc28d80cd065a0d3c092400780fe28a400f8649147209d40ef808b04c2001c0478a2f007228cc1658215089209cc113842104820d6c0f981f7000202b46a88a310286110423980911c4207ec5e58da5187e1bf40a980750dd6008422880e3004618f403f8a2902be36e46648c890492022411582231176150c317805f145e168c04c82e71b9a05543be85dd145201fc0af8cc919120924044822b044622ec34b805f145e36e42d1859701320b9c6e686710f16163c14f863710660eb471a402380fe007c51c80070346008c288876511da048c2e6402380fe007c51c800703461ea42e6846e804301fc51786fd087a03d405a830d0942049200fca29011e28bc01085d1003d00865148015002628e40478a2f007228cc191840312be1c54518401f945228e40468037000e023c51780391466017c19181fb03e609d437e801f005e04cc16780230042024431a800103ee011c514808f145e08042cb86090c06083424980350d31011e02e8883006a011c06985930ae10176514800308760004003808f145e07ec5e58015002e19d461f81f317760a8c324822b199205ec37e805d01a2137c12a402f825628a40478a2f03e61bf401b81fb005e0acc02380d30122137c249405d9452057c51c808f199219246448007187e09240448a2f03f62f2c11582231176150c28f8db900ba00e46d28a3303e6136c338823b0e19008e514808f145e1bf40ec401f8046007c27a80ae825728a4518808f145e07ec0f986fd011a022c33784eb1166137c12a81f504ee0ffa094c6891451001e51c807f000e28cc01c8128800f28e413a81cb000d03d62718615051d001e004807f145219240f4812b084209d4191812903e602340f380070a021144043808b0a5e) (ReplayFast.packedGroup 6 0x36e46d181550efa1bbc71a877f002219dc35b80130e3606bc3c5859f05d2125c1f684a51aa6040c05140039452001c0438091011e28bc2e883871452057c0138a3904ea021c5e5800700b2000c0bb8c89001e023c66482d1187e004400a80170cea13bc62886771776173c3188a2f0dfa077433c863f04460b3428f803703ee0244228850101c61adc710804700021bd45188d510e2612940364047801228a403f815f008e28e413a802701161e54007808f145e105c1f58143006e388400886b70646021c5e5800700b2000c0bb8c5103ba19e431f8c8904460b3466482d10a3e30fc00a80170cea13bc33b8bbb0b9e18c40ba877d012217442dd81f708a2140437e80e309ea1134217825d063236e40dc846d0096131c14082f9018e06ec3de845f0412354415784a500ee01046d2878f1c69003e03f8a2902be02440038c51004e28e413a80871796077433c863f00b23224111800302ee0b3461f8435008e36e40088015002e19d433b86b709de00dc71082cb059e067423686fd0a02114422685d1064a023c306863d057a16ec2128c9f1776147c318806102ea16143be870d06c6137c02585ff07b2064c1578da500ed000e0488a29004e004433b8a3904ea01740fb800314521b7c008867703ce017c19180870a9200b42c9400381161b7c02b8031146e148c19f8189089a01640438047000601c42ed86bf072a03341e781d5001e0c2c1ea407194520044191805903ce017c33b800714721b7c37e8027005a09d40458057006228dc291833f031211442808087008e026c1de83cf0a36003c23c405d80fe28a404586df00ae28dc19f8523008e12e4167875f07820f3a02cca290cee0f7437e865080af011c51c8275082e1a7a023c08d1451009e013804680a3023c5144047945219dc51786fd050e28a400886770122174c51786fd147217440a7853300ea011c2f585f104c628a40188677006e28cc2758560808f01fc514815f002219dc0038a2f0dfa00dc7108cc9008e31442f78c89044622ec048843d0bba10d40438bcb193e005400b867517760b9441686310d6e150c28f84ef187e01843b9877d01aa053c2e980571452004433b8007177633245178015002e19d42778c5100a1015e0a385a1084e1e2c1cc82e880a30c1c1364031945228e40088a31064e00c2023c0070dc1009e0478a288023004432e401f8f261d641b482130b5e144c02b401194520c245148059199232240038c5104b2021c5e581dd044622ec2a185dd0a3e009c01b801f0a4638d43298513012200446d18a33145e07cc37e8e2109be03041f784f904aa1484023888509b606ba023c007023604443d980b0804f22cc0f9401f9452057c02c8cc91912001c6288259010e2f2c0ee82231176150c0088a33006e1e4c51785af0bba147c3bf83cf0af628e43778a3703be105c25e80911b4609d40f986fd1c4211041df8db9010201d4073877d0dd6014403b81b30925004603f8a291472016451781f3000e1bf4664803718a2004400f80871b722f2c0ee863f0ba2017c5dd808d012218d403a81d909e2011c644833908da088c2a188bb004e04b42f885eb01de0f0451b805d0336060c18b8164804f057c514807f00b233240038c51147209d401380871796077431f8a2f03e61bf404884f11912088c45d8543011a007c2368635008e0ce40fa85d103b201d45dd803700be13bc6dc844d0022388461f82d1012a147c038877d082e077c1b1811301c208e402580990d5a20a43b587b5000a08fc04b807f082e016451781f3000e18641d986470a2e23e448286130729025e477859d0bc223242e7863100a201dc05e8da51c6a193c0e240959992001c62881dd0c7e322411188bb0a860b4428f8c3f03e602046e68dcf097a04a46d283df0b9e0d22040cdb9145e001c628820f02aa18c46d286f101cd01de0af80371c42001c31886650ce21e2c174858f0ef60a7c6e086370b0e20cc6a98e350cde1c4a038ca2900b228bc00385d11b72021c00881f30dfa28dc02e8407076d01760af8037146e1bbc6d2833f000e147c0aa870d0ce21a5c6a9866f12e614e40f740278122009a023ca2900fe02440f986fd0ba213c402f81d908a5009e514807f00b228bc008805d086a001c6288c8904b2009c31486e109de075c34688f1187e011c15e80810c620aac64f81f30dfa015413885d31992150c28f814f00be01c42298a2902be021c5e5833900b228bc0f980070dfa0e5c3758bbb057a13bc0088a39199200dc7108c511b72083c3be8051092601dc5148323147209d402c8a2f03e6028433980a3052901de5f080610872069c3c582e90ef637040fe86c71b4a13443c986ef0efe0f3c71a857b03660102038c01f0511014626f81f2804f01fc5148a39004e007c0968634808f01642e88a2e804f016451785d100fe001c6288059145e004402e8c8904b210d451b833f03e63324023818b193e1334194815d117605e42ee851f004e28bc0fd8bcb03e62eec2a48a37006e0cfc2238e33199238840038437024a0e543a5853712660254172882d0c620a940e24047800e0164517821f070d009e1e280710799007e514801f00b2001c0438011004e011c51b8001145e07cc37e833f09aa18443558071070d007e0048a2900b20044013804700be28dc51c82cb010e00041918275145e)))) (q (q (ReplayFast.packedGroup 6 0x5dc2fd85f902421f2c71087ed03da1b0401a86930926016c24d804080bb28a400780110026057c27680071aa6095c00b8a330116012c45980211c6a28dc0288bcb0baa0224006861d044600dc26f86fd0bfe314402f832308a2140423a876500ba03dc07480f10e820dc42bc83850862391464f8857033e16fc17a82f10b0223c416582250fda04c47108bbb008201ec349405d9452004c02584df00a21d940118d53004238d451b80370dfa00342ff8bcb002e3694228838d0d2a185c02b819f0122063c3e0807480b3004c028800d00961404228803709be1bf42ff88b3048e02440604057945201fc0af80070022003c12b8db90baa022430e82231b9e1a1c2188c9f0f4a16fc6be88f102421fb40aa886d0ce21e2c16d86e30ef6370443386930fca1f2c664855f09a5008e00988b30a3604d441f40218006004c006805100961bf426f803712e60d4c459842d0e9e0cfc00587bb072a0dcc34d84be801b000c5148013001e01445e585d50112127402586fd09be023c664800d004225cc08c805911761c04009800300fe003c0038a2912e6005c1348bbb011e33240288bcb00961bf426f8da5085a0cfc0c88d53045e327c02e85dd03ca1a4c1ef874f11662f2c1b9840b02be001c008800f1c421df46dc8da51466219c0d3814706661c3443e8dcd1b9e0f8c41681290b7900860018a290026003c003815f011e33240288bcb0baa022401b804b177600341348a3707c617cc11188bb00de19847108c3f1c6a13bc00b8da5146611442808db9004602442ee85bb07b200840f2805680c301fc2768a2904d2017c19181e70eae1d54149405d8be6041c1f1836b1191015e3c583df0d41003603f8003009628c402b842d146e04b439e800d04f5015e0078003000e28a451884b500a22f2c2ea8089093a023c6648d51056e15e40258bbb002e369461f85f3044622ec36983df00ae003c514808f0be633240c885dc80af1304213805680b3003c2ea80890322133202bc15f0026004400780030f160b6c51884eb17961bf426f88b3085a38d4371866f081a09540a582030ad608044168c9f0c16127c36b8741119101460438a28809728a40438a2a806f174400940179452021c009807f000611343c78a37002e28c4337803711661dfc37e84df0f260fbc275804704aa0d2c28985970402145c3218117028a0f1c1dc807308361d4436b4047802622cc275810304a900de51580871451005e21f80168063023c5144017802e332401883e7117500c6514807f0026000c0438a2b09be024404682690062368c0458327089a1e3c2148a3703be174401b84010d1604b43b186cb052e0d1a01bc003002601fc514800f0022001c0af808714561bf404884df092611343c78a3703be2eec00b8cc904d22f2c0da85dd0e0e18b421484f900d204e471a850108a2038c3bf808d0062368c045805f193e158c116863b187e00dc330811508321464710833d07fa04cc0a98207059e06b42dc814508ee120c3a888410c56127c16f882d0936222402040378022003c2768013000e000c0af8a29002e3324134844d0f1e28dc0438bcb03be06d42ee8707012228ac37e85d109d238d428084510852038c26f80311b46327c2b1822d0c7631440738889058e111401b841b0d5238843be8591053e18dc419871b0f1500de5148013000609a419387930c2e0d1c2f085e50e621d041b787bb0faa061c34240318efe00c451b86ef002500c60078a29000e004c27680030022057c04880870062332400b8c9f0ac608b431d8c3f013e17740f280370ba216ec5e586dd008e28a4003800f0022000c00980311992005c64f8563045a18ec61f809f0bba079401b85d1012216ec04386fd09be11342288733009625cc29580bf12361aec3308896808f354c34983cb084e1e2c16d80471452004c2e886fd00ea021c26f844d08a225cc291852b017e246c44b861f0cc21222023ce35008d012e0078011145213b400980070006057c0488501010e11440188cc9002e327c2b1822d0c7630fc04f85dd03ca00dc2e885bb07b21b7471a804b0cc238840d7404b98a2039c44485750e0a1e2c16d804787321b8a01bc003001e004c0af86dd002e33242778c3f013e1774226871b0f1e1e2c71a82db0dc60e642ba88130cf500c6514804701220044001800f145200dc00b8cc90062177464f8563045a18ec04380071452004c00186fd09be09a42008a37080a177c1f18e3503ca0c9c22885010852038c0d785cb1c4204c435a821b0e71011e0438a2a806f004c3774031802609a401883e30dc100c63778a36804f000c3a387690569005e1848a28802728a40478a2e802310d403f400f991213b2003cd67000728a4001808f145d000e009800718a207ec5e581dd09de000c32e8c890c1a186a001c00718a207ec5e581dd0cf218fc277801303ae009c166851f145207ec33b8047004628a403f8c9f002228a40138013147200dc0018a330dde28dc20b8da304ea19dc277803100ae01441df810303e233241b284db0cba1bc437b800e8023197461f81fb1796004400a80170cea13bc0038c51177612da023c0270006368c00886b7023a003a013c00718a207ec5e5863f09de077400981d705161922009ca2903f62f2c0088015002e19d40038c510ea5003e514815f006e38840018a33097a) (q (ReplayFast.packedGroup 6 0x19412f85bf109e23c420987010f121e1c0aa86d303f219c40b1878b0a8e0b6c26083990415001603f800b00c2004c3778a3704f20d2c1e18079069a1064010841b059619bc002877f024a13ec2d5850300c602cc2bd83db022e004c005877f00fa174434a83a509ae0e2c29d831b091a104a036c78b07da01ae16d820a80c31e4c005405d801e09240448cc91176088c247859480af023c514403189da003c0184045800e000c022800a806330fc12480890aa6088c62880310515012e0478a28808b1c040f0404189da003c0cb8cc9008200e42ee4041801628e400b84ed0022002c514800f00260da43ac8cc90fca065c61f877f0d66207441e85251776055a01ccc3f013d00c661f848e805b1ed4020400b802617445148013010e28ac37e8a39004228a40438a2b002628a403f84ed116622fc21b836902e20244047839703b2021c0468a3300be0c8c1da8051001605cc23a851d0e8a01ac31c8031005a0f0416782f28063000c0af800700260044514800f010e2eec26f8bcb0baa022424e84cd011e332445d8701193e02346d28c3f00b2009c0f28d530e220f7c3498e210efa00c40a38e3510fa25cc08c882d1186127a005c013145222fc21b854b06d205c4048808f072e076401c8a2909da004c0018087012222cc26f813900a2022c0478a3300be28e400588610dd6009c7108061006238d44b9874f0a46046411982450f7606040ea400b802628a403f8a3904d2021c04888b309be13e4046808f1466017c1918635059e16d400082191c42072417b800b145201fc276805f064600cc3ab8459008a099a005c031004e03147198e3503be08f40058471089204541d782908073009c51840319452003c003801309da000c008815f00a222cc0438bcb0baa022424e84cd011e332445d8701193e02446d28c3f00b21bac01381e501c6354c1ef86930efa0f2c2c88038805300c40098a39009612f401086fd029e08dc21b8057004e2f2c0018a2909da004c008800f000e057c61f84ef013e33242ee8d530d26092404484cd11761c1c2e886fd177601bc64f8a3909be106c20c815118a2059c461868101ce096c3b987030efa109c16b8028809728e40258a3907ee0d2c13483ea80af021c514404b94520084025810300ba023c013404b80ae354c025802e80bb28a40438a2a80b3003c5148c3f045617740478cc880af28a40438a2a805f00c4001800f0026008402886fd187e092404484cd193e332404f814f117601bc2ee8bbb046e05c4017403f8006001c0af8da30fda36e439386930efa1c940e0878b0d220ba40b383ec805f001c001801302be28a4276807f097a36e4393877d0d261fb445986fd09be1bbc2e88087012213d403a8bcb09f204e41da86eb005e368c02f81b300821b2435b849b0ce600fc17583b080a315ec2a0402f801e1a5c017404b8022000c003800f002628a464f8563064e00840278cc907ce22ec380804b09be1bf40a788b31776172c11b8437004e354c2aa858d00c21fb433a8bcb1b46041c04885dd0272006c1da404b9452021c515401b8382006c2cf403780260d943ca81db016d009e00986fd029e028a011c0130eb20da42714021801e004c0108e3500a22f2c2ea8089001a187411180370096137c37e85ff093a005c6d284510a02008c6a8856d1b7228a4007800302be28c425a808f0122183418485bb1176177415786408047004c02588b309be1bf40288023012204e2011ca290026008c0138013009613ac459800d00a21bf426f803701da03dc1c685a504aa19ba013c04b09d622cc02886fd09be005c519805f06460d0c013825500ae28a4001801304d2012c4598021146e1bf426f801714660c8c1a583f7044a1aa435a829704f9015e4af85130b2e015c07487410e5e060c47684c50eca0dc202bc01303aa1964052857d0ead008e0098a2904d2022c0108a37006e012c26f86fd001a17fc02884510a02354c02b8023098a1934358805d00b2039407b806d04a20e341a587950e2e0534015822711de100c43c40599452057c003801109da003c6a9805117961754044800d0c3a088c02b80230eb2327c2df88f10fda095c09086b11b72008471a80171b4a28cc02c840b01d221b40ba843b0ce21e2c16d86e30d8616443bd829f1b8218dc43388330d2638843e5819709a50176459851b0ae613ca02bc0131452000c007800702be012c45980211c6a28dc0288bcb0baa0224006861d04461bf426f801708a2140425c831d0122183418481df1c4204e4071806f1176177403687ed0d26102c0204023802601746a980211c6a28dc00680511796012c37e84df006e005c6d28023079e0d9403680571452004c276800702be01741e783650096137c02880231aa6095c00b8a330116008471a8a37001a31445e586fd081615e403881a510aa391434a88c909ee2eec03086a900f605dc7108707017501c6009805d079e0164001801306ca09a402588b3006e137c37e800d0bfe1144280848106be01c442885210ec613843e083a30bee04241764071800622cc0be87410861015e2188741071a1a5402b861680db003c2768011002628a4003815f04ae09a40108e35146e01445e585d50112003430e822300961bf426f8037002e28cc19185a90c421f4c1cf8159193e13dc3b184e1029a39142df84d30d52) (ReplayFast.packedGroup 6 0x3884007801119920f9c45d8c9f0ac6007401c85dc802f005c00540098016005c514800f0016004c0048bcd0baa022424e800d146228ac39682691aa6023c66480051c42008c1f388bb0dde28dc11a805901060076001801300161bbc71a84bd0e02368c01f84a70089003600580170026007437e800c803b28a40438a2a801b28a4009800b000a040c04786d909d6053c17680df03910016009800b0dde28dc1a5801d08320fe4007800b145201840098c3f003a023c664877f001a13bc065802b0cf6204c001800f1452001c030800b02be004c6dc84bd003a023c6648c3f0492022401c822311761dfc00680cb0bba01bc39385d10dde38d414180510dfa053c11b8171086e009c6a98693004a002c51484ed002601fc0308a3107ee09a419386ef146e007420c8115029200143bf805f08d202e41378367030a13f401a80eb109202740f6816107f61e12012c7250f160b6c2c88025028a19a401886250fb2212c423836d07da1f046bd87dd1af900c60098061001601fc5148a3107ee09a4193877f01961bbc51b801d022a06a40a284830f0a20f40e780f900d2054c0db402b8006003c030800b02be28a400984bd1b7200740478cc90efe003406580390bba30fc1248089044622ec02486710f1601bc39386ef146e0d2c71a80310732170428740258026002c03f8a2909da28c41fb8269064e1bbc51b801d083204541a5872102c20e0c1c08229088500762768013000e01840af800b145200440078003000a1bbc51b8e35097a1dfc6dc8c510042096438480cb193e133400e84b5005609a41fb85d11776019403885bf11e21c04383803b0e4e065c0258025187e3324073817109de222436883d70f16144c0188027073228ac5e685a10186154201dc011001e001c0af800b002601840018c510e1209643bf80210196133464f86ef146e01942df88f10e0201c471a84bd1b72368c0f281550ce21e2c01883990aea008400e8c5100ae01840078013001633243bf80cb09de19ec0b1802709d6037421b80628063057c087820a80570184005800f000e057c00984b518a209643bf80cb099a1c243778e35097a36e46a8856d0af200ac03084ed0006003c00880070016057c00984b518a21c2412c877f019613346a8856d0af2327c3778e351b72065c2778031009a1fb40388cc901ce05d4362837b05421e2c035402b9b46055402b86e1199222ec2ee86930e4a01b2012c00f000e057c03f84ed1452004c030800b00061c2412c877f0196133466488bb0e0219bc25a86ef1c6a12f402f8469032e010427e8067044a039c383872712be2224368878b05b6082c1508025089221240e88093032a03f40f681ff024a02dc1be85fd0c46143446d847b0c0a14d2012c0131452017c1938299004a1bb41b6858d14550076005801314620fdc13486ef146e0d2c1f5800f00c2000c0af84ed0026002c3bf801d18a21c2412c802101961334277802b00621c045188d530dde28dc71a84bd1b721054021803b0026002c03f84ed145206a45188269064e1bbc51b8415039e0fdc002834b08d209bc1b384fd020a06e40e880eb08e200f41d583a7036100ee6d180db0e4a05543c582db041600ec39a80e68087018403f800f09da001c005800302be004c514877f0042032c64f802b187e09242a985bf1aa613bc01887ed18a21c2412c84cd0e0228c42e886ef1c6a12f46dc81a902e205a42d583d70a06332431480e7057a238446f857b038e20bc44486a70f160b6c10582a1007635ec6be87d101721f743e085a6805701fc514801300161bbc51b8265025a18d200ec07f09da28a4029801d01f60e44153401d8026002c01580611452003c003800b0006057c276807f00261dfc01080cb193e30fc12485530b7e354c27780310fda31443848259099a1c040b6805314620fdc1348327000a1bbc71a8a37097a36e40d48415039e06fc66482bd0c52039c0e38693105e1a9c3c582db003900ae51883f704d21bbc51b834b07d5007610582a1007611a402140058026002c03f84ed14521bbc51b834b03521b241e180051462354c2aa832704d20fdc110845509760f84254802b0216021415d834d0a62106420a81e3004200740058a2909da001c0af801300c2095c2bc84ef00621fb40ba877f019630fc12485530dde38d425e8db908e2368c38f886d0a8e19c4349878b07da0b6c371401d88da0074029817e803b01840038a2900fe002c00784ed0026000c0af86c9000a28c46a982570af215543778a3706960f0c1fb8269044212a4042834d0832008427780310fda05d461f82490aa61dfc0658c9f0b7e02241118c5103520f8408582bb0a62078c0dd8327097600ac00e8e351b7209ac23680f302760be466482bd01ce368c0e1871c800b01fc030800714520044007800302be002c00986c90dde38d451b84bd0efe36e400281f5029204b409d8c51187e3324370802109de123c12c805d057a01bc0658027177619ec3838727193e28ac5e68889058e030c2a886710b421e2c1cc806a800b28a4002863480e3004c0058011001e327c3778a3700ca16fc3f280571991001603f800f002213b4001801302be002c33786ef146e0f0c1a58e35097a1dfc6dc8279042e01e431e82cb069a327c6d1841b0832158c628802104b2133400280d901a21db426e867d0f9e))) (q (ReplayFast.packedGroup 4 0x2c0098a290012314412c8bcb0c3a088c51584df003e327c2df88f1002a19bc6a987ed00420cd40b888b30efe1d1c16080010e121c043778e35146e00147108693001a00a40e98634802b00440018013001e001c514800b001231443848259179618741118a2b09be007c64f85bf11e21c043778e3511660c9c37e80051c42005421b86e9092604e421f8cc90bba1c1c00b8019000600440078061001628a4276807f002600243bf86ef146e008451586fd09be005421b86e9092622cc1f7843f064e015400f8c5104b22f2c30e8223193e16fc47887090e0204e466485dd002e00cc045803702e2074c09281db00be116c064805b049e074200ccda30035005e005801309da001c38380090dde38d451b8c51000a388407380291112003200ac061002601fc00586ef1c6a28dc51588b309be007c3bf86fd0042001471083d709c6144c0a282550dd210240b4855f089600a2004c00b00261bbc514800903be28da004c00b002e00243b88022801b004c005815f0dde38d410280150032102c0164009802601fc514800b001a354c0478017001228c413480051c42195400e808b0efe1bbc4598a371c6a045420c833d088204dc0998207059e032410c821101221d44256802f02a605c400a81aa803b28a40068a3104d219540478d53000a) (q (ReplayFast.packedGroup 1 0x4c0058001146228ac37e84df000a19bc02340018026003c008800b00122f2c30e8a2b09be007c64f85bf00021f940278cc88003000c008800f000e) (ReplayFast.packedGroup 0 0x147200040438a288003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x420008080000000a0001000000004040000084000000020000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x420008080000000a0001000000004040000084000000020000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x420008080000000a0001000000004040000084000000020000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 86, 91, 114, 122, 156, 173, 175, 207, 215, 229, 234] 0x420008080000000a0001000000004040000084000000020000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

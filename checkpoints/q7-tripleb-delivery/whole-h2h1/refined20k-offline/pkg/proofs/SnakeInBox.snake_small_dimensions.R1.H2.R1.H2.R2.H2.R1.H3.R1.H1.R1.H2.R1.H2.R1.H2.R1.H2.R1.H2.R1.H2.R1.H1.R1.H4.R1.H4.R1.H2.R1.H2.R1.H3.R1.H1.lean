import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214426811) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x85)) (.fork (leaf 0x1ba2844e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x14624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d18f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xb215429815) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6565234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1141f5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2844f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45a899)) (.fork (leaf 0x10c153) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 40 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0x12781e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11518f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429815) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b43584b) (leaf 0x131832))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee19c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x104177) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a899)) (.fork (leaf 0xe615429813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x87)) (.fork (leaf 0x1422744681d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb355f2bc)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba15429815) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842f85d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11b806)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac6586b)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb215429845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x111197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa1742a815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b839)) (.fork (leaf 0xe615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18624c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1aa1642a853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac728e3)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722d44c839)) (.fork (leaf 0xba1642a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b85f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19224444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16629451883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1941a825)) (.fork (leaf 0x1822844e891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x10a177) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xee1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10d1c7)) (.fork (leaf 0xe619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c678c7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722d454839)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10e1a1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1c5)) (.fork (leaf 0xce19431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11318f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742a853) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c440871)) (.fork (leaf 0x1111a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622b45588d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x104a07) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea1642a853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45689d)) (.fork (leaf 0xc21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43b859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209436b44838eda281a240c8cd039907de0fb8aca835306a40ea4471895e2d04258445f95a6087c22f446f959e23fc5c888f888d705942a681f888a72094229445f8b5e166a22ec8d50f861a0222dc8d303990f6e1ed8b4307ad11663df8ad2813f027c56686a9159d115e18582d4883b2b24412876d083911562cb8ad288a724fc36b40a3959a2b3c35480a2883b2b243238a1b0f0d106e1ba83710395106625584b3017613cc0e94413959605942a682da876b0de41da41c391ee070c47e440b83ca1edc39d873287e3059427043eb95a61edc1f4ca5f14890f3e170822505a10f360f2873b0ed21cca1e5c21905a90f1e16a8b35059d0f0e0f88aca877f251c4a78ade8773241c48581d4876b0ddc0e543a1959a173c1cec09d04ed0e66087811103a50e5e5668281164209f21c6c09d159a2a0c5674387880a100c0e542f5916a0bd21c1c451070322d4495437f87be0f940e9436d9efa3e32176c2ed1b750dae1768db886d30bb46db436785da36d21b2c2ed1b6509161228cca86c709146644361848a331a1afc24519890d761228cc284e309c465e435b84e232ea1acc27119710d5e1388cb686ab09c465a428f851e327a19cc28f19390cde1478c9a866b0a3c64c4331851e325a197c00b191d0a4e1498c3e865b0a4c61e432b852630ea194c293187109b61368c1e84e709cc607432784e6303213ac2751801099e13a8bfe84972fc4125826717c50c961258bde86472b1443c4321958a197218fcac50cb5028e56180a2863b249c5c2892a8637231c17ac94d12490bc602c8aca85df041456342ed9b5e00046d842db83da2b2a15ec983130a0732026c3a9009a0ec215ccac90f1a2d7c3c542a9982e025460c42958d4e2b3a147cc9303ca3252138ccb1196605a6565816915a109be6508b19194509ae6668ccf04cb06845654245997e07a4660424398fe31f45888c548017310c0058291052631e41218c2f187e313c005829304da31e41218c7b18c2318c62a8c4b187a0a54616424398d631a46128b09184d002e15482b9052631041488c33051e308c1398c1504e20914132826b04de090c0058f8b1f122e92005c00b1765090e1218bc084df09bc5e5426b84d62f62132c26517d109161228bf884e309c460342b99886314a154c293052209b46328c6718aa310c6278c3f18620a5660f8c1716063062125c24b179a07745e7424b84962f42149cc3503ce30da148c26d051e3082136c291052609b4133824b17e62fd45f68be117c62f745e8817f179d0a4e13a8c02852309cc608428f851e09d41388c04851f09cc609427597f6000c5fe42739812078c6054271848a09b45fb424584ca09145f3426584d609945eb426b84de09ac5e4426f84de09c47c48f87174509c60058bb084df090c5df426d848a099c5f2424584ca09145ea426584d609945e3426b84d609b47c38f85174109b60058bae84d7090c5de4267848a092c5e9424584ca09145e2426584ca099c7c28f83173d099e0058bac84cb090c5dd424b848a2f0c12582651f023dfc5cd426580162ea2125c243176d0916122824b1f063e045ce424b80162eaa122cbb904872b0c5da400b957e2e9a004c00916ba002a11fc00916b6002a10bc00916b2002a10ac00916ae002a0f5c009169a002a003c0091676002a002c00515de001a0f4c00515da001a0f3c00515d6001a001c00515d2001a000c00115ce000a0f2c00115ca000a0f1c00115c6000a0eec00115c2000a0eacac515822b6a0e9cac3157e2b620e6cac1158a2b5a0e5cabf15862b520e4caab0015071e54b800a838b28e400541c390fe001a0e0c75f000d06fe3ad8006837b1d6400341bb8e62000a0d8c72f000506ae35d800683531ae400341a78d5e001a0d2c6770005065e3398006832b19bc00341918cda001a0c4c66b000d0606319800282ff18c4001417d800e18bc002417b800e18ac0024179800e18a400241778006189400041758006188c00041738006188400041718006187c000416f80061874000416d8006186c000416b8c1600220b3c607001105562fe80088277179c00441398bca002209bc5e3001104d62ef800882671164004413188ae0022097c36d000904361b5800481fb0da400240fb86ce001207cc365000903de1b1800481e30d8400240ef86be0012075c35d000903a61ad800481c70cc400040e1865a000206fc32900010366192800081af0c8400440d383020012068c17f000903360be8004817705ec00240b982f2001205bc177000902d60ba8004816705cc00240b182e20012057c16f000902b609d8000815704dc00040a9826a0002052c0bb0009028605c8004813302dc002407f816a001203ec0b3000901ee058800480f302bc0024077815a001203ac0ab000901c6054800480df01fc000406d80fa0002035c07b000101a603c800080cf01dc000406580ea0002031c07100090186037800480bf01b4002404d80d60012023c06900090116033800480870194002403780c6001201ac061000900ae02f8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf2a085cac700be00dc085459d859a2c9c168418383d213d40ad81fb0296060a2cbcad30b3a2cd42cb4105820a04220e1c1c3159d02f60f380bc8b37166c56945938b262b4a357c59d15a513862708ad08d5b1f9456646ab8fce2b32354c7e315991a9e3c78ac88c03000442c423f847e180234dc1e70d791a6647f8ace8d2f23e4567469592022b3a348c001066511860f2813c83d707ac230468d83c60202343c1dd005907ce0f98aca86df00141b744e389c62b42275c4eb15a113a62748ad089cf139c568456983d2060a10ac2150ad107be0f78aca83b307645644073800601ca0e7c1cf1591075e0eb8ac88d0b05a456287548d070794399427b84f62b3213cc279159909fe13f8acc8cff1e14564467d8f1a2b2233dc787159119e611f8aa68cef23f4567467591ee2b3a339ca4915a500260048aae8ce3290c569466f94962b4a336ca4715a519ae5228ad28207040c563410182022b1a2cac59515a5199e3838ac68c1b078c34045278e062b1a27ec709158d13e63828ac6866f0024306432b89f213f456e4275866e0cac643824318fa31fc644871318d631bc62c8c4304e90cae19585270656310c13a8c5b188a0ca417282a9064e099c30d832517b62bd45ee452798aa3164621827486fb39c42938e7283a30744564437b86f60df40e54665840e07ba2f8c925170224aa235c0090be21832021c063008611aa083c107158d198e03081d28c37186c5f7449389263d42330c4931e9d0cae1958c7485530aa460d42e585ca30a232fcf2b1e5a1564568465d84aa2c6c12c4393829a19721c8c39306fe0e440a684a90cbb034c12b43e79c420f9c711465b9aaa1fdc6ab46599ce2243473946539aaa1fec6ab4651813a193e567864d92a22b1a325c93f0a92249c44881cc8c7700140e946399b2a0c246c946379ac635946aa8d571a922cdc6a046358fc22b32319ca8515a20d3c275463182ca13a2055c3b115e60eb2054c0ab01520b6a317c347084118b6566827f04ee13a403b85bc8c57285c2fe41f583ea2b2a314c30910822b2c563855700b60b6a313c1611595189652c8a5315bd188e5308347095518861a385bf0955187e1a184f3095d18761a385ad09551396566828504fd062e2a8818b0a590c463b4876f03990c261848311159a2124563423b847608e40e5432f8d4a1c0a148c7710ee60732147c46d0a6612aa138c4e515a109be0ee863684db230445e81cc848b24a45c58924801709bc30e824504e209cc657828f0016310c1368c4b065e090c62e400b865e090c1488c6118ee002c648461d84d63362137cced19d6187466d826f19b918761398cab06b60d8c19cc26b19ad09ce19c861d065631dc139829118c51876646832b18e631a46358c8b18fe2c4c63e432b84e6317c62182758496311a139c24b04da3132125c32b0c3a187c13982750c36092a30fc2a9183918761728c2a8c372b2c5f6805d17d518666d080071b45185e6ee80051bbd18566f588a31bd914ae756852b1d55184e79085411e450cb67b6823f1edd0a4e7ba80091eed0a461368c5105260b941488c2e84db0cb430982a904d9184e1728c2c8c2337446e7835315a1183e144809104a909de13b8acc8c17116c0e68895124918260ad81fb03e9181e56581ff009e0f0a152cd55054a355a302cad30912116c52142e5984a027c61341f198fa31fc38f871903a907b66bf82e51b0102c656581ed016207c2301cad314ba1eb452445ff944a284450245fd940e2e1c50045fb8c7a18da200c169013e1f7c13b43f788020fdc0e945f9959a05742c145f795a6290c5c68a4885030a0456645f580e201dc12945e9814a01fc12945998b322b4a2f3c37f03a601441ed45e592de25c40e645e38f122b222f0c70d03a9177e10d821d039517761d8804d096612ac08680bb03a5176e58282568bb30a1c0a482588baf03b4412803d159117461cc81d3007203b22e3c21d010116f627984f503a516de06280c7039516ae1ec83dd15f6131c5634139800a04ec09c836e8b430dfc1d54583850e09fa13ec27704fa02cc2bec28903a515ee1298aff04ad15d60a584708ae313d40a584b08ad70c2c0c383c68acf13ac58f84e48acb042c0ea80050731158e3cd87a115bd158656584cf0aa212941e981ed01d602c40e9445b91aa116a2aeca8315a2104c566454991a6222c493453b91aa249a29ac7fd0ff22b7a295c953159d14a64638ace8a4f246c48a81d48a4b22344c18a008a471a8415e45218b7e108228fcb1d03e5147647d8ace8a2b342468f450b9aaa0a346ab410982122b1a262c465098914264808b6b11fd141e2da82568a0b2b2c0fb8b1f0785140e563830b0215140639e873289ef3cd410a8f3689bf2b1c182810a89bb0c4c085429582162b1a082cac7160e041204fc09f052a2b1a26dce451cad135e75c81eb1d75132e7ab84ca89ab2b1c185810489a72d2c2cd44d188da1652267c55107ad12462488f60899712447af44c792be2b3a22fc46508bd13162d6859c859f0b3c59882ca83832b24412876d15921e240e0878689871db450344bf8b62087c2cc445f95a6173c22f44b9884a2d0421344a5959615441e1449b9e0213dc78144939e9617047a644919eb6085c7ae448d8e062b1a245c7c70f8a0732240c8cf090112263e187c10399121e15e8a00890b) (ReplayFast.packedGroup 6 0x38ac402ce011c291e5e68187971a09200678089e31e051ff668182031a0909c65688271168613a23a0cac90e821e5c33e47fb9dbe3bd23fccd2b1a651fde0a782508e6b0c4439a422f9aaa20046ab41bf8d5606fc31a422d845a08bc0e547ed8442088c0e547eb9c8e393a3f4cad11dda126c3988ef91e161e723f3c5d515a11e6e278879a8e6b1cd434147e38fde1f8a3f2c7e5158d083e10782148fcb0c2c08047e38fea2b7a3f0ce530fbf39a473f47d99cfe3a4a1a4cdbd069236fa3ebc19f05950d461a88690832f19ec0cb867c8fa3284450c8ade8f9b0c4450047c99df23c2a3d2c43503a51e763a1852b09221bcc19c84cb06c51e6e2778adc8ad70b9c2b547998fe6075234dc7f30d35151e2a38ad083532b3c56386a50cee070c0d486668a8f13bc2a384e88f2b1a24306479395a608943c7c5b10b291e36350860c85bb0b7417d83c68f1728b4004463f8c7e09ba3c4c30305ad1e1e3b5876703991e162348467039511fe4c38ad308fe2b423c1c14302c211823c0c3ab167e0eba3bfc7670a011df640f87798eda20622e0c5c10b5a19b22b9c5730ef1147e565851f07851dee2d887798b8219aa3bbc2ff062a2b723bac14f0a7e0d1c3108b4f095113162628ad28ecb052c0eb47638b62022c21044bf897e2b4a3b0c819046221045664235846e08d40e5475f80661d523aec15f08c11d6e23e847b0395073e564853f029e073c59181d08eb307ec0ff81d28eaf024c2104755868e14fc1d447538b5a167a2b3c56715a118ae3b6862a8ea32b4c52d896d0cd51d3e01881a30d0d1d364b9897503991d26450892486c33b3475083608e8b39dc74546fb9c96399a376ce4b1cc11b9e7138e3c8dc737f470846199bfa385a30ac6190c291b866ad8d6e8dab356c6ba46cd8d023512363cd2f1a8918e66978d4a86bb0d7468f426b84d633ea30bcce119f518461358cf486cb338467a4335866a1bb473c4335864a1b9c7314325864a1b8c7264325864a1b8471f4325864a18e47144325864a185c70943258c220c9419a83651b8918463088dfe864b1afc19286d51b0d1afe35e86cd1ae11af635d86c71ab91aee34086bf1a8d1a0634086bd1a611a061ae86bb1a410d761aa835d1a150d56135835519ed09ae198826b19c500b6007800d03ba015c20d802c8103078c0628089045e0202334c8cf0d12078c3dc86a10d01184e4b0866889ef2a543ab436d9542247a18ccaa10f49029e18c80a68497092c37d42a9849631bc154861319090cc6125833106da31c2249c4f709251bc637884928deb13dc37a47438de21bd239cceff1e211cde77e8f108e673bfc78747319dfa3c3a397ced51dd11cb676a8ee68e573a5c1b447299cda3a12393ce6f1d051c967368e828e47391472c47219c3a38ca38ece1f1c651c6e70f8e348e330d7c70442ed9af60bb238bcd7d05d91c566a98d668e1335446b347079aa635a2382cd271a75002e0058d168e07002c68a46fb98de0cc2125c6fb0496312237dcc4518b50a4e7b2829286c73d8c149435b9eca3da219ccf631ed109ce1398cfe85cb09cc67e400b84e6002c680427585ca3392139c6fb06720d8c1ad827504e632b237dc2e519d11bde1728ce685273d9c14944919eb21242249cf4909251bd67a384928cc33d1433046f39e86198227bcf1f09ed1bc678e84f68c373c6c30d452b9e32186a1b5cf1506d50da6754836886cf3a9c1b344d79d4a135c2958eb289af135c76046ed9cbe1b9e72486e39c761b8671286399c1e185e3088dfa86bf372c1af43599b920d621abcdc706ad18566e183348c230d9430a86171b8218446e946178c2e378230ac6151bdd0bb66c782ec8653362c19443279b120c9a30ccd8506490d9636a83650c32360c31c8d968c3318646d246d59ada1b366ac86c79a861afe69686bd9a3a1aee683835d99e60d561358cde8663320c154426b8c2609ac1ae8355194a3204198426b84d63342309cc6d06db311462b426797ba099a196cbdb04cd0a4e1b68293065a3dca149c2931ef50db61b68613065a3dc2309c2931ef113de27b8f330c263ca227bc4f71e79186e30d8f310c263c9a30dc4f71e750dae1b58f2f0c263c921b5c4f71e710da61b4852b1d6d0da626b8ec486cf0d9c2958eb486cf135c761436186c214ac758436189ae3afa1afc35f06c218446ed43618c2e37a21afc6151bed0d661ac835f0c2237621afc6171bcd0d6630a8df486af0d5c1ac86111bad0d6630b8de486af18546f94335866a0d5c3088dd486af185c6f143358c2a37c2176c2ed066a18e46cf43358c3236b2194c36b065218e46ce43298c3236aa193c369064e18e46cd43278c3236a2192c367064a18e46cc43258c32369a172c2e506c209d4654835885cb09ac66a42a985520d7c1ab8335194d0aa61358cd284cf0ca417282a9064e099c192861a898f3a6c2238e9c88a3131c2288ac68acb1a94563809f0d3a159213ec27d1599171e0f1809d0b8d04f60f2819b02be04f235cc1e3010e020235bca5d14c20d1c25945598ab2281a311c1e3017e027404045fb9592285c3a4878c8bb7297431145d9850e05242ed85d88b0707742fd450183ca14022bac4f50ae9056656681590b050cce000833d08ce0cca35ac1e50332058409e46b383c61a02358cad115062a141f88acc88bb078c22e43cb85c2))) (q (q (ReplayFast.packedGroup 6 0x114408349c7812202844e049c5914621d41d849c38b0e15b40488255014a2706223893b068e107a327c021003206fc05e809b0c9d26fe3de87bb039926f6738843b1ce5046e63f8c7d0236222456349bb936224944a88ace937322644aa8924935b01ec4d645e98bd211442c3856d0bea26e403d807d04ae0abc153810712a22b3a4dcc5870bd211442b685f504a2094c04c82af054e041c4a88ace936b299c33c45e98b0e15b42f480910ada26c4495844712760d1c20f47d99cd21f641b34861913224921ffce2107fe388a3bfc5e510c218023a2c1690efd0fee71183fb1c410fbe7108b491c450fb670686e31c5a39047278e651cf63a3c26b88f71dca26d41b087450dda1b9c7108e2307da0fbc56e49b78e8a0d824dacee10e7126ce49289b191962b3a4d7c89f052126b604c825292c72b2c0cf896283b32b240ec8af703ad26ae56884f502ba09c24d4c99d039a227c49249a78f561a8c3ca49a58d121eac4cb412d831e064c0e541298f3604a409685bc934703f40e949a184a201f412b499f9ce220b47394881959a34fc32d8d491abd18265648647110115f63048aca83b707fc0ed41bf850e15f20d4c4e101e213a20c8cacd032206fc0d4499d918a23240e6499b913e2314493499791921a8c30648038c4e18a2329cd551aae194c4018ade932b100c4c9c33b06e220ba4c8c113022a0cac1cc46379aca18dc69f8d48931f0b4c58682ca846708c41198670931b231c4a885f09317114429485f0930f032c34349818c7a09ba4bfc80d045e07524bec8bf12f724ec4934979859235aa1a9c35315a10eae1d68b3d075518be223893b0c5d25de05f80c1039525ae2208adc92d3111c49549679cfe3c2c7498ef906ce25964798ee292c7154416d49618682074a212cb3d0849257e1a2856092b30404585810292af027c33a4953950629322b0c4291602108a267c05b099d129656585611596014c2a883d700c612924a5c0510209252601e81d08b430dcc2d04939828e0942499c3470bb9182e18d894d1136182a13dcacd04fe2c1c13d492d80b62b1a491cacb03e62be40fa491f85e6094248bc93f124d158602d8560922b051c2554913924a1d2444f848a921f0c4c16d44538c8e114a485ca8315a2058c566414b829613d425a490985de01d4080490795a61f9c56788c70cd9178638585e0920b2b1c27c8b6709f9221e4438903927e24a205cc25101720952480c3410761055e089811515b904fe09f815708c123fe09781d291fb2b243a38a170cf5134656985ad09a121a6564814f101300cc0c981d08fd30e9c5a383ae83f72b2c0ad81fb03e509d61968cf115962b2466e87fd04ea33e4686479d865a202232fc65f0fd11cae32f879c8de3197c37844c7898e1caa1b0c869098e0d821b5c65f06d5135e26384d68def0cb437b4615869218521abc34906ad1af619682670d7a35d21acc34906b11c661a4871885cb0cb417248fb865a09d2135c267065a09aa139c32d04e50c961338349065a0c9473046cd865a099c36646bb865a099c35d461184ce0cb430846bf865a099c35f48f984ce0cb435e8d6e86bb0cb4133835c86ab0cb4133835486630cb4133833084870cb413382428d030cb413386811a951c1600587048e87197c3a144938cbe124a37ac65f0de9186e32f861a8a57197c295472f90d21cba396c8690e590d9e263836686d3131c74c836891ef21a476848f390d23b4a0b1c16308c123c618283ca91df146c2a08a0291db074c2de8345095923960e8804703ad238e0cc819d039523860e985bd068612b246fcad111bb059413f48d98a16358a469ca0d14262b7a466c87503d62b72461cac90d4e2db42f148c183de2ca40fb48bd959200f417981ce916f00c43c048b39aaa0a8c6ab48ab86a61a52453c3e500720eba452c0930b7e107a44bcad30f7e2a0c338488b85c21672444cc7f0e2631f2442c19f06060b4a441cac90c7a2206418867a90ff0c1406182d090fb099c1968cf106b921e649d892690ef25b4337487587c20f8c56e4873929a24c2438c37f069a0f72437cacb060605940fa47f78b7e1fda436c3e71c5d1ce632f8efb10461ce437a852b10cf124437984cb10cd21962d782250af518d63548b730c691c0e50d87cc80170cb4381886d19de21ac432800a90db0b94005486b8ffa336a434cec708fe3b22196cca102a2328a133c86904ce1924196486995920cb4020826690cf3dac149486584ea09ca34fc69f0c19218e2a5852c90bf152c270455b8ab61534501443f887e112456e485d833e0684500476583f61d922b5c0c30ad5216e4b68a4c90b32a0c54986ae90af2b4c463885290ab2b240e683110e76065a0c8c6670322149a429cad3150619b2428c70f0e222b7a025c02f00961a1a427c54d0a59055625684ab02aa1e6a359c69f0d6521364fd86709097067c18582ce909314fc2a08ac90622280a41ac33f105d20ce56580591596155c0b2819d05b520be1a78690905b04bc21d81d2891b2b1c352848c9057173c2cf4081813a02023ebc3030fad209e5678a830d4a19d2411cf0b1e1a126c7758ef48fef024c3fb481d9dea3c1a407cd0304223412406cd550ffe355a405cd0f055333c41b2424b8a7a16e411f42438496090c154449f893e13a2404ccf105ca2b2c6888d130ffa33e466d8274900f) (ReplayFast.packedGroup 6 0x2b1c02d87e495532b4c553c8c70ce12766410881892e325c44ec4aa5829a13d425847f99ac618dc32d87f8954725c431549898b7e0942442c541131211fc25547d7910a2c343eb479f9a061e7c6824aa18a16357a305c16f02da182a54fc00503a92a7604680ec953702d42754a9981862b1a147c28f0a6625d605d84b290bf217c568450192ea14021f6c09b07d92a5e145828515b92a5604d81069527005c008838695232284521427b959a0a1c0ae827a951f0f7457d83d8951b1edc3dc81cc9513155c02d83d292d7112c4b54a85950a1a0a53fca7f15a12a1e2af8511140d2a160b48acb15a2155c2704a8191320bd253fc55707e129ee56988d10ce129de5658303033e104a522cad312da2912539cd8105ee35fa139c27319e233e2538c09305e60944597824e884f03a4077842681f704bc07d842694df2b2440f88fc87e32b442e783f08f1f2b4c1c3878e94d708040fe8adc94d31a2c3064a6783a606fc0488a65882e193c3ce80bc941328245b889fe94c300d402f81ee92f708ec239846084db09b44bd478984321e2252bc30906061aaa3bcc8410ef12946148884110310b3617085b70599291e5648643148d292e12b89a1019a0dfa524c09304a123464688ace948f0654461458382e2160a246cac712b61232522c8bf0f99290e46389511249160e1888582947f355414f8d56947b227c45084889477022c31747cd94b6237a38aca170f991c1e38a87071aaa355c6a68d41166e34fa4f7c8a11401241e17088f3844a0b5a46fcad30cd62de4337472f828e1ad2396cc691886090a316c62d15a1131e263872e86d30da4397435786d21cb2193c32706ad0b961728d1084e709cc689472f91e61cba1afc8f31dc90d661ac834906be382a41cc3591c0d1ed61ac8e0486cf3a541b3455f8abe2b2a2eacacf1526175456642f785ee20e456447618f6a1db440f87608eff00544f7417582ea1dfa424c53310911d5e2df875690ef173c483483595062b343f388de8ecb1d94564478390ee2b4a3a7c467106906160c2878286f30de43a7463195a2173c318499588f6265251cc8c90f1923064608aca8497110c12547678f5e1cec3b386828c2f1bdc30b4a358d161176351845c945724ec49549ed8a8227b24e2c88f1452271231ac63515990426450889f0399040e5638109161e040a514c53d0a722b72513ca5f0cd9288e541866c943b1ecc3354a0b81921a32284c509159d2816749836693f7175433743eb95a626141f549f580b21a1a4f9cad311420af433849ef8eb620ba4f6c4ef0965279656988b914be278e3d6885293a322e44e849dd8c8e19241d449db959218f447e49d98e7e1a0a0afcacd0606057c14049cb93962b424e8c2bd13a1275e25684b302a2150433d49d5846220aa4e9c225139d274652f89cc939f0b8412a49cd8f5a254a239c47308ea072a4e5ca931506165c2328ad293932b1c02a8502938f2b2c02d855f0786084c1068adc870324ec1c048f78192032c0e5486d898e1cb22f4c43d15b90ffe0df827a87f70fec1ff8adc81b317a406c814f1591017602e8aca901724ec4954107958e041c57d82948f3b01c403b82548e73228444f89be8b0f39ec26bc8f71d1e135a2b6c9dd1e05103668185631a090a9e68182131a09036620680d9055e0a9c4d8892b08a215b44a88ace8adb2b1c484805b15951356563805b09a903662b685870c9e161c2b6841701b1193e03f80a504a9105e03d809904a90fb60108019159a0c1413e431d8db62d7c36e40d99362103449580d900e20c744d8840d12560fb44a88ace87db2b1c1858aca863b114418e8951159d0c76563810300b62b2a0f6c76d104a26fc40c40d993621034493889f114224ac228856d0b0e0954327807705420a6456685eb0bde105c06c8d6b12f21db44df82b7020e20944e140d99362103449589270b0e15b412a80770c9e17ac69f82990542223c45181ed07da110457985e908a2051c2f7887515ba14e41d680d90b6e2b3c4a88ac70212016c56541ed9362103418e8e0d124e223c1f38df90b0e34646958705116624ac3278d3f0e1207b417687190e4238e426d856d04aa0a6415080771ce211442f4814f19b623ec621811b0aee3d4c74385891e821ce44478451114617ac2f788750f02033c5678951158e042402d8aca8e73315419885f30bd617bc3ce861710163c4c4668d251a4614e469b8d33138a353431b8d49094e35dc6af8ed7065235cc1ac83271c0a0d5c70c8e0110da38547218e2b1ca639043938e4f098e39ac3968e7f1d260d9c4798ee30e723b7c47b84d71d1e39ec72d8e649387210440c4417911e391c1a38417138a14e446643ed9362103418e8e0d124e223c1f38df90b0e3464695870511661c240f682ed0e321c8471c84db1ce224ac2f4814f19b623ec621811b0aee3d4c74385891e82315419885f30bde1e7430b880b1e2634946918d371a66353431b8d491aee357c1948d7306b20c9c70283571c3238044368e151c8638ac7298e410e4e393c2638e6b1cfe3a4c1b388f30e5e2b3c70681ed116634ac47d811b0662185c4058d231a6635246af8d73064e0d5c7008e15136238e44a88c6b10fa1b1c37086151cb60fb2206c091088e26c42b685eb0bde24fc4e389c305b20abc15389c100f210bc21b840d15ba14e44e289251376)) (q (ReplayFast.packedGroup 6 0x2b1c088894a974308ac5cfc08704a126d604386228d230d2c348494587320bba2e3c08b0b8d020e04b808291f325144da461591f21852286c50d1e012e763d38818973709dc03b827e9543357c36a46618cc22a821f9c3f3037d2e6672d8e648e57396c39546bd82a20942193c6bd064d2e5e4a8892a90c3253443046b38e5a1aca5b2c5150c7124de4a68899124924be49b888f125d24c6447895112612c4e4a8892a88e7021c23947e196661f84502427584ea2cf232fc9650cbd287623f84651439201e56482e7031e2c4a330cb8d1abd132e732880716c9048663f812118f90dae249836b092219841ad84cb05252e4e1bf80aa962f12cc58b84ac9673032c59c412586160b5a091cc7d024604925c6c65b1a811b863708614971700ec5824b89862604025c3c899120124161af8ef88dc32dac370472d9bf238341f386e28cab1954482456b8e5a0cc42b58c54970b33745648b75959633c43fe8b74970716d427884ac9623259c2858d5e90132b2401e8b10825704ac09444e5959214fc40442ff959a0bfc2724b819aee0ca23f8c4650b7a1fc25bfc063134527fe6868b3c9203280c5c989fe8f9b0f7c480416395a625b43e641438286058a5a3ce2b168d2df65698a5f0f7219aa5bcc08d06fd0fce1f98a9696eb0d9428a4b73845208ac0e54b719c9e3992478c0c311e12dbe1ef836e965f2cbc13c450d8a1a3c0a395c7311cd21caa58ac253162a09525b6c5151a692dae28a86c696d30dac33084ca96cf38ac5b2cb471c9d2d8e56482df030e0762594c87514d610f457b497f854600144bf49679a6a2ca2395c9670e5521a656482df10d12d8600281f090cf25947a08866901320245644b299a7e22046a48b2896bf296c5264b5d9ae60c9a5adc5151a6a3522041c0830d192d6601d83e507592d5e62a8ac718d2222436648679df23c2c295886696a72b4c54683e8824b049456e4b51900e2d1a57bc3b115ee0eba3e4c5af029e14fc23984aa8d7f1afc30a450f8e6225943e4872a8a1b143428781d286f301540608378922b0c04177402d806200b2373c5af122916962d2859a8dc71b8c3734b4d818626e45634b4b8f521eac0e6495992b22b1a50ecad314be28725a4c90903a52cde04d81d29603051c2304aff821225f257ac1510cf52b0610c8acc8ef31efc3bc4a73819e0ea2169c2fb05b20b4a4aec7bd12b929a6184898e9457079408448079c1a37e41f3880692bb1a8c534400992ba0022439c8b510e515a63f385cf0cdd052617b882502910a8e6aa82a31aad079e0f381d482bb05742b446f395f62cdc36d4049805e0122359ce511cc90d863d586b285fb0bf456e434998fa046c56081d2866b1bcc265432d916a2544515426795fe310c57a8a7306c20d24133832d066a3a2a43ecaf5188621f232fcb010cbd1cae580872a8dcf2bfc37346bd98862bd435e472395fe1c8a26dcaff09b509ae621826a864b2bfc6218af514e60c92366cc4315ea1b3235dcc4315ea1aea308cc430c211afe6218af50d7d23e66218af511f10d766218af506b90d5662183548487310c121451595ea1452340caf518861a02382caf50e09002e57a800b1a4e34f2248cb010921132e58084ca968f2bfc7204b4195ea349259ecaf51a452cce57f8e42821b0ec4026810d037d21ce44c88728fe3053c2d784b48093012434346af95a61abc59985948f331fc43cc4b3b9276249a59cc03300592cde22383a8828b05142304873927621ca433cb010dea219a598c50b1a7d0526564814903b2033412b4007800e2b72594cd611a561b1a592ca170eda28024a4c541142e2524564475195a622fc3a8495592aa2c7e44c892885370a6c56e46d58daa0c9a589cac9007a2c4a58ecad314ba287258ccb45074d2c4e5648145162314fc0e84b0f828e2622586ca1512da2802585c12f1613034c0e94b079082017e3d3877c806b00d402f850480c3028403089a2960b14fc1d34b03829e26221f7c3ef1c192c065688f530baa3d5257fce37136238e231bcd4f0c6d2bee36d8b610dbd0a8e151829f03a52be60c68aca95eb34641138d1a91b32b346a08d4d11b12bc62598b1b095d2bbe0df865c95db017c0e943ab80760f941d5489b92ca3be244ac89511360732573c44515cd2bae37086148c930d1c57540418c9201045644aeb8b5a12ca448c93f112224a2574c34707612b9e01c83b284b306fc0e9809104b12b961a384a895c722e45674697959e14745c786968c0307344ce8600827b051c09e4ae198862b1c634888906a92b6e0df82808663310c1984aa19a6a35245504ad98f6a3862268c5ad08da134459986ae911b223444981cc95af1ebc3d881cc85330dfc14c887495ab053412943318662090c4448c6a958b067c3c44ac38eb61ad2560c04500c20eb230fc3430c3e2c6c25946dd8dba1b6c18e804105ee074255fc1d3068a10621fbce2107ee388a55ec3271abe35ca55dc0cd03a52ac6558867095730514255407f884201fc214432794e60c9a30aca730c290ca653983288e2f29cc38b42ed94e60bb255bc5bf029e12a45a784aa956b16b423284b295672a0c3d6867095632dd433745a986060b2a2d1c5a30b5229aa557c93f124d2ab62d4823e92a7231c4a9406d8baa2b3c4638a4c80d301a403682769287250c32386d687d32b4c45f83e89557) (ReplayFast.packedGroup 6 0x26dc13386591c8d0bd656882f503a5255e0e983430831114e01c807287af19845ae434b812a024c229428f92ae0a5202bce7d09ad014654783d700a2015c0e9834b039509f61a3828e81f3109421080f903a6006403c827c87eb09ec2f34299850e0a2414c83f507fa074a612c27b17a3074c1bf834d151d15860488bd1162903a6074856101fa03bc5474c2395961d640e9815b124501f603e8bd0984325c40844c1f94ba1d345264c1d871a1a3260dc07f0bb9306656688410c69250e4a18ad2982f2d141ea442b8122193c2154c158396106c4fac8e313e92f9e565818717cd1096212842297a302942128c1292071bdc5658cf119f22f42081cd3311b2353c3fc407b911e240a038c0710206028403d842280e301c403c84229827029403e8422982308245654c0f868e10aa0aec1d3037e0572340cad102b6248c06884e68cc30cc437b8cf913fe34d43408661064d303656988bf0cd5302e50b8a0098132b4c2d784650b29301e04f8676971b1aec5c646159a8218525c4cac7013a2e22602c087123d300e006838701161a321adcacf12a20d6a407cd031a0a2b2c4078bde98031efc338441d82a21072498c93f118e24c2598cac700b60c2c4c582ee9623089c445488d8422178a28fc1ff00a6147a180cac70b7a1e6c0278301023a0bba43fc2e1043221fa193c3310dee33e44ff83650a2a2c4469586bb064e2cc436a4175911a05d40e64bf98542186a075c37301d5250e2e7845485eb16f409fc34d09d504f63588ace81d703ac2318ad081d72b3c075889905e903ae6008acf15a204f45fc8ad312862b1c185805b117e0d1c2a8893b12562f643bf80eb07a60d3c29983e5027e2bc42de8ac3121130065fc8ad3159a1efc45f8acf150625f451a89f297ff053427a84ac92870cb4567468b8d16250a5fecbc704c1054e5688289037e16f41a68152923f053c48f4bfb916a2b3a5fcc19f08da15442f985330a592fde563839903a6025c0834bf597ee12b405b80af03f125d64ba84aa899f2fd40e540eb81d6133a5fbc0d1016a07e25facb7312ee020a3a0c74107852fce1eb80eb81d60f4a276c34d09d92e760e1879896f320d4567429d86120a724b9c14d16f115760b28acc850321045ce413f80b62b4c52d8a2315a22b340b2834f037e2fcc4b9855d044e122c14081dd013a026c0e5819b08fe04fa2aecad30cda067c2ae4bf395a619ac337822710692fc602c81ca97df21043df8be091af0e3413b446f91ae11ba5f6c34f0d61287e26d872491f3287c47c452f8a5e2fae1f180aa852f0f7c1f2829697d30d342714be794d607d25f2c81f0e8e19f214bc229052d193602d864c8b570d4c2d54bd5869a0e62532cbd5032104fe09f8883869a074a1f4c883039909a656987b307d109860df8a6503a5086e130826904ad04f610d813c97c71e6c2734be1904a2062511cad30f7e288a5efc20903a50e76189839c97bb014c1ec4bdb80a60f5a5ecc4511255289e56987b3144d08161028adc92f702ec127415395a2059427340dd81ba02e20a0c14102a625ea5ebc31308252f561a98a7e903b25442f842a195a23bb424d881c8337068c0cd429d82d20b6a114c2a1053a074a0c2c22903092f4e103821497a30aa443589fe87e72b1c1db83f306fd23060ad820911812dde0ad81f88d531aa43568b77159915b62b68f008d7308ac35c4a65811a29925e7c6a10ce9149e02e805b0a4d2f3656685cf02ca09da46ecacd0b9e23720c5c53703150aa630b82a9150d0cbe420832e928b2b1c0588944978b17cc0618bc497970d4c33a4a95958e043c54a4bc995a2056c27a8270978f0a1c5e340e981d203dc547419b8336072a5e3c14d0af52f160cf830b120d2f0e6af8328975f1ed45d74b8785222e1a5e0c64f03a52efe717872296af31545638c6916ae22245decaeb0cb62d025ddcb410d9a196c5754bb995920b7c0a781d686b71a9433b429386b60a4a5bdc67716f614725dbc8211031048e0918c7e971b1b545c6832686cf39ec1b3480d901a07c23f0c8391c31188e71787e086c739f41b34237846e188a19cc33906c5049647b8124910322045ae4bb596aa16525d9c193132a08ea5d8c24306c92ebe70c8bad9c5e2ce25d5ce5b0dd92ea6121832d18d52e9e2d8809304a92e965a38aeb0c3116962e285a497471e9c4ec40498092072a588cd2b1a6618e45884a8b951600221b5cf0706d52d0669586bb15d62cc430a478b846e0a6a1fcca8b0f150fce04d8958874325444954299952e0fe41f9429785320a5c43a42a58042026c13e429b959a0c4c1d0418f9aaa355c152829a8287063c0a1485b9506216a599ca3d12a52b0e47b832d158d25ee00b801312f51de611c801315851cbe41287788e2f11a4110872e86b31c5c1ac42ed85da0d6238cc7170e311246176871886b712441ad433989220ce2391cb330e452cf65998e5496732ccc72942e585ca2d02139c27316810ca66bc8328950f343c59e49d7962e275a496cba315a5175e17b85d68287086c0a144d189a22b4a3bfc94d08a2254449683d68b0705b42c1417582e205d22b9c0110efd0d8623f857281831a241b0402d818200b24b3c541150d0c8602e8320863f017418f432386a60c8a330c66112cd2c2e0528b0a8327064c59c4ba38b620e1c2cb4915958e055c48a8adc9297)))) (q (q (ReplayFast.packedGroup 6 0xad41588ad100120eac12c834704962b2c2ab806d0ce62b34643886f0ba617240fe8b2880db2b4415f82b5056201b2004c6c300d21504388870f058a0afc1588a1b141e285437487b30f4220544f3875d0c4a002456747a193b21bbc03d475d8ee61dc44f58a4d09022b3a095cacb03fe04aa374cb030b7e053c04888e518051b0e15f8acb0baa01a42a082b515a2155c567898d15060eac64342598756096209ec557069e04f231fcb5900d915662df814f0122304c12d4537829e16fc1a38b63090f292c57b406980d20b2416282bf056a0ac456885370ab201ec49f888f0dd6152429d863f0522121a2acc5370a7e0d1c5ac806d0ab225b455b45598ab2096441082810381096629f8347160616fc12c406d902e01b44fb8a43159d01b656585570ee61dc422d86e9135e1b0c0368acc8dd3290c56746c38d3e030404a8b0284b3053c04885bd096907065668a0113de227c2458acb00db321c56785d50b9e2aa2034c0690f8e1f140848a43159d01a603486c3159220943b688190dde24ac4638ace80d32b24412876d10321cbc37786e90dca21145658acd0e221c3c16282bf056a0ac40e085e30cf617840a880050eba13fc0348c8d11a2037c0e18acf0d62323a034cad11066155c0b2886f0396311c3d0820903c601a412c82bd0c4a01b2647c55715a132361998ad099171a2451c4873991a2b1c4398acf1276322a439c873159d322e5688383191532361968ace83b700ec0ed4c8b858a0ad4565805b0aae305c16d834f0c4e2b0a644c83d1031321e56681650c592646565818b0eda2b2227fc8a104dd13ee4c884fb09fe055a642c1510c3930661a38b8a961b223c58642eb85d60b5a576c341075d14be56581a300aa14ba553cad309d22b3c2ea8aa694d30084011837306fe0d342a58a8e8c6b3064534863491f30344576456b84e60b9447d86f719de15ac66d4279818e00c447c41f5959607d457e81f6813301d404c827883cf1e5c0f3880e8aab2b2c2aa816514c1270e3df89c2990708ec2cf4b53913e22845a945a98eda09942d48aca990309943b68acb06060b5211fc2eb047d1a364b6868c96f72dec5674c7b86fa000c3d24c599576056c0e9492f916a24ba35ec6bd15a514de29b8c5898f3175454184d298b30dcc4314c378396079422d474d8126246235ec74d0d1b2974335409781161af2042c085012e1a32601c57515e9288e2e185ad14452f5e15e8ad2976b2b4c11d859897572b4c2d6846512852e8e56885cf08ca26aa438c87103a5123616585a909192cbe59782768b1f089c2c7448d861212345664b9185c21fb416a44d789ae2eac73e458f8b1e19c25c6c219178d21fe43f8b2b11e1180e569896d0c052d7e5418b5e8b332b4c5da859896bf22e44b68b5e965b119457ac1d30b7a3162545cac90f0e19ea479c2df11e52946189805b03f11f9e2e787e68dbf010436f42f385e61fda025c04b039528be5528b3f17fd27d62af854b141117562ea8ad0845f142c1178acc8bb3176457a42e585ca340c13988fb19ba336c5968d04880f2b4c56788c7080d1f9e3f38ad2936b2e3419343f387760fca39ac7bf14a119860b9873486bb0d7433048f9802227d20a4c82102911a063408aca87af0d741eb485b918e216a3a5c1770e9518fe0b6863e8a5f2f5c565451f8a3e2b2a115c22b180505061b9852e801f003c0a0432f865e2b1a0c5c373031516962d28ad28ce721045d145938abe28ba269cad309a6164a335cad30ce62e4433548d5880a30da199c37106651a7e46a869e906f20dc47c421d843a26d24aec847151522ee45d895c8ef3003c3bc47a58f4a39c263bc01d0032203a63ac023003e203a639cacd0bbe2b6a638cacb030e21ba637c309108209da636c8d50f292b962e185db169e2b9232fced70cbd319e0a7853f0c413196299804c8e171c2c18e4c0198022b4a12bc14d04ad318e0f4837c98c3157c50347e78fce21dc62fcb950ce12aee0fa8c47157531761a38520834f2b1c38581a709f913ae56884eb1642139a3a5cac90622286c3a54c5b814a01e413c4c59868a2c5a0c1c28703051e9673989bd0f49315e4078b4095eb0b7c1d58a6684a72bd412949dd959220944ee867a8eaf0d1c3ab4c538c9e1742628c33b084104ae02983c282532b2c1858606824f04a409581270b79313e564883111f91d2e39d86088e6b1d2c39a4c4d83fa083415c489383a61d6410882b8911b07fc446463f91260a4431f433f867e12b217fcacd043e0bfa625c21f152e095a619cc3315a10a0e0528079050531265688271168616f4623c1f5006e0b6a622c29d16472c8c0f74c3998722b4a621ca17007a2b2260bc55700b6305c5444c4192da2c9261fca4300b62b1a5bfc07f16fe10a256dcadb159930f65698c3b918e30e65118b95112d30de044823695d314cc5744333869e0cca61ac717039530ce1a68a7e962b024458a4c31919221822ecc21905be1762617c2190332051c3ae452988a214a4492415395a2155c3c2815295372a6c2704c2d8eda2b22615c29505de2b3c04f84511506231c33a4a4985c216c41128a48923308942d880b88b5702c41e1810b03a5147633b85ab0a392446488891915bd2e2e1f28b8a901b2eec4068aea8d3f1f0c34f4c29888e24fc1d8413f8732264409f4c278a960d3c1e94325864a) (q (ReplayFast.packedGroup 6 0x3222360c42d0682107a21bcc430a8210da03bcacd02ca311c46e8bcd00ee31621d5c16500ba0eac20989008d1b231c4658792800f39c47398431000e24421f6c3ed15991a061a78a888bc31784565467f904a19e63b688188c7f208439a4627934a0a445db4621927622ec08483948c3b2b2c307c05b0c132b2c0b085e18aae0b6a21bcb19086d173656486470cfd16ce32c87ea8ab323245e7453795a6173c26944e5869e2a3a25ace71086239ca257c37f0aae2f6c438448786fe0d341ec4485908207b2204cac9142e18f454540bd8c9e024403e80bc814f029c2044213989a29ac56e82130571116e1ef8aec886f150462183a8883b024c2d88c5087b7284c414894114aa19e21d5c05d0abe0b6a1cac929171e249a162c7470f210afe4ce8860856b1b3428586d485631dcc4d440678d1a2b4a004c00900ce2b4c2328ad080df0f7c1f28a6680cf2b3c158806f00ce032456388c712a20cb4495844718b90ac600483db159e231c004895114862074495844712260ac42348ad08563002456788c711460eac23f82c5057e0ad415881cb004e00941b083470ebe1e041d48ac9091e1db40af896707860a74525876707290f6e56380cb0f0a2b421d5c46715a1057e3b68be082932b240a78808801300240a48ac715a203240af4259929a26ca0afc41b0e2e2b2a0a4c1490012228c5218ace82930afc1648009114605244d98951159d052656985ad0b29051651087470c1104f62f08666801316fc0048ac70192032c0a48ad3075609640e58acf118e2b441a7841d058a0eac15882bf00122b1c0a481450192032c12c81cb159e2b441a78ad3118e0ad409e80010eda1ecc3e287c70f7e244c2458109159a114431e826f0c1e017461383db188228bc1bf413d827a2b44565855700b61a041ec82db06fe059456689a5132e193c0af413d95a62b3c463843713e604f45654437869e2b4c2948c17159510765ec8c1715951056299886284b30b1415f8ad10c4e2c020ecc2bd155105161a38009158e0b1415f81d911ee051456841d99592052456982c5057e0ac456788c7083a096456487b30f8a1f1c581864b029e105424381d884b30eb429f8ac915a22b4c12c868d156d10764178ad0875b223c48b43ab82922b4c44c831b159d0d2e08d879716c2203a18ec533109d0516564814502c22b2a0a4c009158e032406582c5057e052212bc9b110c22b3a126c9b1070e28ac493421b84162b720e8c7d1098505260a48b010c4e2b420e0c5410a66281a0a4c1cb070e1d3c56840d1808e0eba05ac14d0969002616482c5057e0ac40048ad30b5a1654567806f1362100c1d08951103a111c492889f114202d40688acf03ca073451c80950d122c3a068c1cb01a21d7c61640d185620afc16282c900122b4c2d6859513622b3c1d0881d12a2249444f88a1016a111c201806f09a6072c3af8ac917c2210456685cf15a102d61258347088e2b4c2d684d315ae26fc56685cd0c1e02d43c7802507521e0429c83e106fe053462540b59602051c10d406d930a0af4240878c80d3111401e875480130afc158800900da01a4408876d15962b243fb8b03012a2bec36d84470a6d01a60368009057e0ac4034806d0b7e002416282bf05621fdc581814f012a02441a3853f03a205240684069959201a41a581c080d32b243978acd104a16fc15f82b1068e01a41a385bf057e0ac422280cf114e2e343c083df14cd01a605a80950cba094405c828902a20dfc03485410cf61b2c0eb8ace816b209418e84470169074604a83470a7e0dfc61486dc838316fc581841d04a102d62df89c315f61b7c566878107be0f940df825714cd01b615882b5057e0b1403680b505922b2c086824d11422b2c568855703822b441a3876d03a107063398acd02ca2b3c6238669057a07021cac669021109365218ace83a32b2429f863e82bf02544e0410d8a66154429640b5931a2b3a036c06d131a2b3a036c5411042002416282b5068e01b406880950d1201a41f280b5021a0dfc1268b1b10e60d1c0af844703ae2b3a0afc54115961ecc15f82b50752107c01281b3014a01e4564872f142e057c0e8424d858a0ad40fa854117722b2c3978acd02ca2b420ebc8c7172d07462598421083e23441c38acf1616290c41a89f2838f16cc21b841e821b02dc05781f4816b0d1c2a08acb058a0ad4158810d0eca02d450b84ae821b15042ed8009104221cc1a380690f660b1415f82b106fe04341a385410b5a18744428a1703a2075c272839516fe23441c38acf12162932086c10d142e25b458e8ac911a21562086c5410c4101a61d8844700d1034636f86f2816b034405a81f480db11145394069875a010405586d8801301a42a080091592285c310806900122b24508870f0e221db415882bf0a82286c50b83ab17c22114036862514322b7c37786e5104a054443983470a8216fc578814d049a043422386c1009a108420f87cf105a23440e38676821b24ac4638ace80db0024564872f159a01a43b682b1057e150450d8a1707562f8437783470b7e1884578814d00da197408684471256231c56743ab868e1cbc566876d0f661f1c3e285bf0c422bc40a6806d0cba0a24086837f088e0eb40208109124e24a422d86eb09fd01b604a8093012217741bf8447075a0104242400980d2150416482c5057e) (ReplayFast.packedGroup 6 0x3060608237018226c449b8ace846f283c5fd8937159d076632b858281ff2b346a0850b0de50306060828111f609cc57680c100120a0447d827315c60b8407f80c1050223ec139800b03b2030435d8ac9160e218c14088fb04e631ac12182a90ff234e438c86370ad634d469f8acb147233c41b2851518ea203c1bf8ad100b6155c4f5834d0332305c1ec84511146106c4d98087046d07666958d370e0e1c6408182a9048631ac36981d904e634ac69b8103048a353469f884f04e909161398d2b1a6e040c1218c6b1082358c45982750cf21eec3de810904d90766569872f04e903fe5668d410dfe086428587191ac6353469b8d391a560aa41218c6b104203fc13a8acf12a22ea4640844511aa07643d887af02120e544a88447048a26cc3ab41d99032322c37e8767135207941c386e681ff09d456987b31042090c6358acd159619e437c86fd0e021d9c07f88a306e2240c61b892481ff2b4c3d9824318d62b4407f8543159e17543ca81d895db2b1c634824305521fe469c8719020618dc46c8d2b1a6a2c1c5c24ae7959a34fc32d86f29493043c04780ec909f08941218c6b10820b8433c87bb0f7a04241368289174d09b61218c6b05c209b44dd84450126213c2d88341084124a61a783d890c71aec56480c10f4e0b84004828111f609cc5698b0718d6090c15487f915961c642b58d3f14722b3c61d885715062aa42e18ad108fe11140498a2f0aae1fac2e846bb81820a0447d82730d76090c63588410f4e0b845db877d15f2052235dc2a90ff234e438c863716ea34d210ec3430155030614088fb04e6002c5718d6b09221fe435d86ff0e0e0aa469b82431a5631a45768acb048631a40cc8c6b125208741218c6b018226c44318acf1752111420e48638a862b4a060c0c115a22654431421d91c6078c10e89b1070e218a494ca49048a24a449284471362024c62e486390c62b4a524c951159d240e10e89b1124a254456746ff9a822b34005850b0e1109b6122826d0dfe160a3fcc00b1a721c1a172c481112d0a0614086f704e60b945668d3f0d761c64481856b9a7235343fc42e585ca336c66e82810dee09cc00589031a721c1c38c810311b234ac5838ac7144e2b42172c2810dee09cc0058d6b09221c1c4818d3885032b9c1218c6905ca15ac66e876d104a0b94573824318d231ac66d8ad11596289c185805b159a141414081b5149115ae2b58aec85cb2b9c1218c6918d6336c66e8ad319e20b94576872f159a289c5684aed9ad6124406186bb060a0f2a573ccdb030e2b2a571c375001a09e456546bb9a7e2b3400587090e0e196c6958d368cbf2b4423187ea8aab22e456740dd8d76037218aced70e4e21b43ec865e845724fc1ca4099824e2b2c566831502ca155404c85bc8027004c1154ab7810a074a556cacb061205a46224a9d843e2f1a373c41d03950a3e1778451051d185623a86e681bb2ef430a40d58732035406e4a73958e016c5c44015802a00345b98c0494cf11141a384208c77046c090863b03e115ee069857a94ab10ec20f4a4b8042006417081bf011a086432e4a39958e030c1828a948f272b4c1c3879294572b1c061894a92c72b2c1818231033e258a513cacb0aae05944f5831300b62c8a429c03f007a19ea40dc6a512a219d236fc7a710361b7a0f0c2270432214c56641df81262622080c1e103be0402510cad30b5e119410f8942866f113c2a98336942b2bac63b879f12fd284e03088b6941f11143ab49f7888a31424f5cacb00b6155c3c749e7805e072a4eccad1069e29fa4eac1cb006630523e4c015067a1f2236ac9470da9183e565830b0c1e0b3a290c08b0a41270e219842d14d526be1b9819f0219122654184890ce1258e5658acd15a215343fb45c78192171a3ffc3470a66118c4ba841906fe2b9a146c7ff051a2b32488cacb00b6258a235c3050a96113c2e9846a921f2b4c45c8a2692172b2450b82b891cb111c4aa48d796460b6a465ce0d07ce1c8245dc445083922162ea8a8311ad21ce0c3845690e3043c54e4863947a27cc5418ace8da71b4c567484f866231542228093048631a4061874d0ba11b4e154833118aa1b4c1218c6905ee075c1968b9715a6232c13a8831012616c4061874d13a6111403e842106821742417c10317011d562ea85790ce10fe63f1875507f120a649f853a902f00640108a668c1f2b2c30788f69023318c3d24809959218f446147f795962b4431883f101e201da3f5cad1069a13cc2754543918e2b3a07fcacd02ca0c4c10c83ed04f609dc07f84ae85d30ba42f5854315591d8e2028762830b11f40c2471d8b5e11942cd471b8e361c741f78e188f430cc41b2479182ca17823c7cacb02ca243a3c6ccf913fd1d9e45085828ecb2b8c2b4475d8b7e2f1a3aac8430fc51d3e52e887715a103de030839901ee107a12fc021004600742d68b2c84bb097c12e81f8860f11944ea42f985f20c1c56e473984320b841684735821207944ca81ca882b0dcc20a470f92820e52379cd4d1ac51bbe090897e8dd7179460543ad875a2e3c03d46e9911e0e5221bca15086d1b9656982310a6d04a60948c228247048c36646df907620620f3c79f03cd1b76344869e8db72c9439c815e8907285c24146d9942e130a27ccac709f213f404f8c6e8dab24d449546cb91460dcc48046c39036))) (q (q (ReplayFast.packedGroup 6 0xc2402e8189030e2b442f0850508ca14fc563864909e2130460b8167089a17ac535418983922b3c4d28841158e210c0db810d0612208402e8ac90eda002416082c715a218742f0855708ca240c0b485ad132a062418f8613146e18ac5688ac90b2628440e285e3057205fc0a8873b09061894256462b8c56228c44f81090e760f344c289e91516010460a8405010a11541bf84d907b118ae2d684651406150432484bd0982305c228852913661152312c4c1182d0fa661881d10372157c21341d190c230c44628b8683932b340db830900ba2b441638790836f2b3c0e881c9021a26940db81b9030e0c2400488f28477297442d41b99592285c3a3862b154625bc1f441b7821a07440e48843159e26941908687021a07440e48843159e2694190818710822b1c184805d15a2155c4ca86090a0a07ec556812b102a061c4b888f7032608ec08489d505ae0e5404281b70372111c1bf86248d0f100c2028187001227544018ad08c4b074c1a083a6890711444d4432190422b243b68a170e8e291c4ed82b9064217943098483146e167e0e28592898b0d1c2d6807e839307241848187001223ca0e4c4c508fe0744086882115921db450b87470c56120c52389db057207240e283210c2628dc2c944c5959a1314202840306120174471879115a1131656681d1046216c4357874f0b3d074659181d087a714fc2d68347171601fc3de41d183a2119456841d1959e18944108ac90eda00243538acf134a16b41a3830900ba0744202840311c62b442ab86090c52106c0e58c1503ba01044eb84bd09820f4c22889a9044a195c39d8985150907463538841158e208456480090eda210c41d85ad068e0434567805d15a226542628ac910422b444ca876d134a16b41a388c70daa07444c282bd021207740bf852912f6275c25d8c16898b16642628bb505760dd43438629008212f44eb46258d1a21820e8cac90eda254c529862503a21f440e28a010cfa1cec08446a78d4e11945684b5590fa2cf6222808916391a9e2d6830900ba2d520cac7e1160106260ca8189167a1a9c2a08c8496c739c421c8e7296bb150433d4b55959a2b444ec8791060e2b3411888e300d62f3237ece010df90d2e5b6834b0c2d04362f9810c967b06540c485e2821b067c086421b9ce239cc40884390862086a4d1c34716522ba4632807f13452bee5b68afa87d32b243c383e8967334cc3da474b82ca155c21346fd8dfa1d2a59bca251422280a596c21100e52cae23a8ab896530d1c2d684289647061c184800911e52c761a385ad08412c6e04f87e4963300246b542598b5a165c12c8ace962b2b340df8b7896172d645538b8a854b2b3400c82a490c716f443146e1959a350428586e0960716bc5fe4b0187ce2eb257dcd490a162af257ccd2b1071197e2e585c515b9068e0d18aca8a972b442a5865e95e3118c5684aed954a2afa1cec39d15992b8e08d880e95ab228c22889249563155c5654aa79146111c4934a8783fe014c0394a7195ce34ac0814a338012135237bce010ded0436236810c85d717ac17549df808a30aa30cce030c3126d618488410595015602a8234934f08ec4c7497b8b5a320a4b1cad109c62d54273493782ca05845668387187a2b3a069c0d312f5240e2ab882e81070324111808285a30b5459582d091ff2b3459b8ada91d33c044ef8f0291af067c56544119ce21e94208828715a9233e1448b148e972eb43a583ef87de385244ec21d17f900ae023802b03dd13764748e46817f2b1c04e805b073202fc26e487d84f2072a10ec3df04391aae06c8a208a5b17cc236852c8d531aac14e86a8899b09943c743ff869a133426483fe90c7118c578433186622a1c67887a08ae315c44ab442791ae2b2a07dc0fb084e138a427c0390f0120e65b28abd0dce1f2628587c8905f2b2c02d830b016118465638c691112184240dcb6b10d61b1a40cc5bf14e111e623c834f10bd205e565830b1221193632685268fff2f945644697959e0ee434b47f98db223623fbc94d119224923e4cd3f16d5141e56e8a970a0d12c61a18b6e895b12c459f84ac8f7b19244ba88fe8f772b346a0850b0f6b35245e1470595a205943188aa68487090c5438cf1176109b6382826c84eb002c36c870715ce09d23cac00b0db21c1c46c8274827f04fc5684757990e2b42135c23704d51d2e7188b388e4738c459e471d9c621c8a38dce2f16791bfe41c871a8dfb20e470d46f98f6a1c6a37bc7b51c350ca66b083288dcf35845ae427384e634da36cc2731a71002e139800a8c7321f431c46c790fa1b1a30bc87d1a690cc619886168da70cc437b42438486185a1d5c3ab15951aee1b987fe8c4f1fdc566440982da10221aec7a70c4d01de03b8aca856b0d7415a448989122b4a086c37302190c76231831c8d0b0d744da451d96f6147227bc963159906f60e281bd0b261a1427b8a328cf3206c56741e1844a0782330c01f102d195e38e8ad28b1f25b436c427986ea09e22c1c1770cc115ae5588ad2888700443e442e988860ba22accacf12a215622a1c47f0b1d14560b9874a801f06640074365818237e449f888f072a2b3a176c0c11bf2223c49f8395159d0aa616389ea8503233c4d3426d8e0e09b210ac0b7042909d65c082ec84db20bc17642459436223c50041d9913a076211bc2430ded) (ReplayFast.packedGroup 6 0xcd227dcf410e8513967a08334812b0254306447b8d4e2b4218fc0c9063d11e634e8aca881313d425680af04e10ffe1ff8acc82e305c420440bd8f3a105c05e434b84860d2a11dc7ad047511263c88aca882b240c56543e988c610521d5ca5d15c90c662f68448862f2cbc56642e788f22b4214ec29b0c7109e6006827885370cc430b41b9837213a2135cad3159e22e4135429184322c52135cad1159e243c50e85d50359096628783d6849b2b440b2827109e2155c2a383e107ca1ddc3ab404f958e0444027828e846b053412d41ad95a2155c0d64217844a30220d7cc23035e300a104c26b13fd04fe56884fb0aae04fc0ad827084072b4423d89d8839b0f9c5a341b98baa2f2c275403d807a0434567418b8b960c5c19b418186fe21d404781c680ef080c1e14075959a05943c5403d807a1db4564818b0ee21dcc5688acf159a289c563895113521ec4645405f95a21d6c4ec81ca807b017c03a803d03162b3418188a3159e157c222845b15a2155c4ca818700ed01d603a805f113e22844518acf14de00fc0c58acd0abe087c181844508b62b445638ac9142e1d1c40f8acf12a22b5c566855f0b9e155c4ca807711c60b1c0f181810756073203ac18b159a01d45138ad080eb2b3c2af818b00be228c44c8ac9142e1ffc568805b159a0c4c0b2855713d607bc1048557159a173c0b28313046206640ce829b1736072c1bf84e480bf2b4402f890103162b34567855f02ca173c410839504621b4436488fd00ea289c5664075958e254427c830300e906365668303058e189a0c5cad103721dcc3b8818b031a2b3c4d2825907d226a4563845100b6155c60b81fb069a0e6451941b995a2062c3d3805f159e20844d28bb7030e1b7c17380f1108606e4084897102d218a20dcc9a50e1e0e5436889350d9e13fc2f28a01141a252446987e302a2298c3e7418b95a22b245838ac700b61db440f88fd0f4e2b3c2ab818b134a2edc368829d18420e520c5c55700be2b245838ac700b6207c50b87470eda065c3ff885311fa1e9c567855f134a2edc4ed86d106161b7c0dc819d108617941ca8a070522228c0e2859f12e228c40b4831903de1114126873508b6085c041889280bf2b3c2af8ad100be17cc0c5405f95a2017c11a85f3159a2b2458380090d5e058418589108d5f11dc4c88ac9142e26541bc81cb06162b24222805b06e61d1c40f88530ffe116c4608bf707320f94596423595a211dc02f89d911aa066c4f5405f959e157c02f819f159a17cc1818009120d01de566879100ee016411a405f959e2b1c4a8832f0be6017a27ec6a30ce910060f1887c839b1e1c0e68a8b0d061b1420084fc8563119c3c2822d110909664a888410ce6269412c82b08d532b3469f865b0f691a9e56685cf02ca08d45e6862700ee1d6c03280fa8d3b155c0c3851e8d1b01643a54531811203b2224c5310b72112411f46878ed62602320cc6b19e22ec22f1c1cd0f0e19044468bdf0bc51926020867a8a1f1e5c3cf850e87df1c6c1f787228c5731fc38f8c7c8c2716bc30989568c4b336c35f449f809e141224ac495093d18862d78a2e8c2716bc55246078f661b0a146cd57051a35522d1c02300420fda2c9c01900360fda2afcad30f66019a287ca9f101d137e5028f410a1d120e4ca887c80d300f4222834700d22d14582418b88ee062a172c2e51a91109e56687a70d3a1fcc35443f982ae0a3a1aec353182d0c867a0872a830311fc4b684d280eb01742af842680bf0c8407882590f4e2edc0c0805f07d22b3a02fc0f106421e9c5db818115a22b3c00485570f4e2edc0d0805f159209641ae899d113e24942288951155628cc5638075182e0d3409443e9933a21821d5c30315a203c402e8bb703421e42190cacd15a2119411881650b9e01743a98303080a100c47185e0863f20bc55b43159a822bec56642e58c2e21ac5b640d180c6034215dc74103a90a460c3819f1592042459242598f5e1dc45db421783d208243d140f1902603c20e8c90f1c8e136c79f890f062a391c5d641c9968e1c8a078c0f1159e0436447822a81e32b3c0868ad3023203c20bfc07f1805046644c831a81e304345678ad300ce04641a38841158e2a0c184882100ba26944638aa915a20af42e089f308fe155c0c0817f0a52275c5198c17001213d407884c114c22d220dbc2bd05c904660868acf00ba046456641ad97920bd208cc30915a2155c3a581650f2207bc00482c710660ab415d811915921db456988c70daa211441e8c8b0742290c4f98109128229d439d87d10ac60ae208cc24b03322b440b28557158e06b420d878511c61a041a7844d089e0f6427383e50b7a1e6c04d811909bd06b65638ad102ca2b4c46381e3171222144f98528831306d40d6850482672884538410d83120724421883b108206dc0868acf061201744308c311132253446388c5072a1c3c148893505920b1c2f585ef15a2141412c81d107d206e41d58a2502d20fe456f821714f229ac356809f163604cc28142599132119412c8465116218a450184bd0a8219220c4c1c910822b1c42181b7021a2b3c184805d134a0624190818715a218742f085570a0a056c0b48607102a26544d28841158e0b243438971058217ac2f789d50c420424042839503a6111c1a683411386305c214844d0b4506260e48841036e)) (q (ReplayFast.packedGroup 6 0x175411986cf00d90186568816512a2231c38285230371010e0308347088a2b1c02a8acf118e2b44004830b01522bc40cf831901e6010c0a080e081e700f40548533159e01545788ac7061600245688347088a231c5668a23096625d427983990d76041c047836481532b1c1858ad100aa1ecc56780f302ca02a423f8465155209e415840a981e62b1c185800915a201841a3844500aa1ecc56788c7152a045c56885570fd6006c0544117835a16f443b86b70a7214f4070ca9515a2155c563805b035a16f42ea85c90ba6038427540f38eda2b1c185803d00122b44030834700aa1ecc56788c7103e2b345418a23035e01a402d855703aa31ac11b8061007a2b3c02a88c715a22b340d7806919b6090c36c8ae70f6619041f38ac700b6288c5418f13061600241768df9055a0b1c079824b1c1a1c8472d82071802261417585411d0e0a0c08883e7159a1db47898ad1103e045c08785bd095a05440cb881103a22b643548b6d18ea1e5c407850f0aca0d3425884350d1e1a6a175ce5b18d608dc36c8ae707ce2b1c02d8acf007a2b4456681af14460c2c0048347096625d427784f3073228cc0838451089e027c74381c303ce2db43548ad903a226f44cf820506fe114a0eac42717ea07545688ac70616265430e829483ab300442b898514b2294c3be88430786075456384f307320a0a0eac4ad0d6e05442a087410cfa065c2b1856503aa251c0e1429584f20e1c5aa42839466114449589250d9e026a13ec4450842264c04488e2840f066413c8995070e2cf447141af88fe119444b40f391322b3c02a88c7033a06645078a83070e30043fb860b057902a605f866480c32b1c0308551159e015457888c715a202a418181650012067c18c846b14a203a44a5820b02161144226809f0f3606e2074ca950fd62b44563805b035a16f40e985d50b9213ac10380e186a60fe2054cac700aa0024054810f166102a6030803d00aa2b3c56688c714462bc4563830b0012067c568805b0aa220bc0548035166102a63b68ad103a62bd41a28294814f396c30640a38b3e1aba030cac700aa1db450d888f00122b44122855b08fe0c2c030816500b62a54598898b13d61fac0f78a7311c623e41a784ea80c31db450d8055048a26142928ac7061611fc568888f0ab600f440f8009159e231c5668a230152016c598898b0222043c4ac81ad01462b1c0878111035a045402d8ad10dbe16042bf85cb0b8a0184079834d09b20d3c07482ea8147028c563805b069a13641a78945035e03a2051ca8900c201ac0708407014e028a074c1ef11c6078c2f140a980aa223c18d8ace80ab00f456985ad00aa11b405484450a6609f42a8837313461014201819b0a5902a602a8ad30be603a402a8acf015213444d8881c81d302a45838acc81532b4c01e805508da16b4563805b01521114299834704fa0dcc3e689330732023c20f8079050502a6563807b08a202a40878a3281532b1c1858ad301d2101401e8acf158e016c02a855100f6124c4a6845108da16b4252837b0152002428c8945068a12aa074cac7061600f45678ac700b601542a8807b092625342288ad308da16b4563800901d200744a24493833e01521e4c639104614ac2728493052503a605881d3068a257c074812f0a3212ca1e0c86b0f19010e01c80430fd1086e72782ba840b086c001820486cb01e420f429594362b4440f85bd0c8a0a52190ce5b0577185c732886d0c521bd214acad10a9a2b3c0d681d3157e1754002851b084e0aea0c6c4451639015602a8b07159a2b4c3b08ad108ca14dc2ab818c85070024281400f801e21f20abc03907ca0e9a04dc997021101565638ad30b5a2b44507840302ae05942e7831300aa04345674055888a0d1c190808f021e026c20f8009052a0154141432180120d1c2228ad315a2173c2328557174629fc17a88a7078a252a0abca0f158e1db47898e8715a616b440f800900b6055c0868ace82af01a4222834719b619040ab808f021e1c1a0abc03d15a62b442328405088a0d1c33280691bf216b41e08e0d1c8e0d941f3872109b631ac11b8cdb04861b64573803d068e2b4c72d8ad108ca126c7768ac70b5a3b5c56781ad0b7a10642bb85c50b9612b429c853d0a8205440ab81970cfa1354408844d0e4a28a4436820d0642340c5d68b6d07911c1e383841e8ccb2b1c02d8ad10aae0f9401c88a7022201cc1d3841b09aa082c29e8161089e11341e28be287931aa456c43c1958e0f044538111079213521e0cad108ca2b1c0d685bd083217142e589d70a7214f401f815709aa0f241e083ae8413090c435820881e706b4563805b15a213543f2891500c203cc1a684d90cca074a383c0790a051bd63988a0510cd018656885bd07aa139c0ad81d300c2257a368c4e702b61b42322c64513ad1b7e23285ad04be06ba25cc08f087612e2368c1d3086a257a26fc7250fbe21b426f46c98d3a219a249c4930e6e1a7424d8eea8d8b08b43ab46c389c2174c3cd42059ce239cc3d2843908620812306c6171cca21b43068731140a167c44d86af85263c2c35746bf90da2814398889b0b3e3c2c19c86af8a560cd21afc35f0e651a9e1af8efa8d3b2594399463992ca3bea314ce6b1d01185e73487288c1b39a4740400b80161c222f6c00b0e0d167e79f874289ff3cfc37a43359e7e) (ReplayFast.packedGroup 6 0x2e043fc824318d619a411a4061801e2b4c4b68acf15a2155c1a388c7088a2c9c0cc827d046a2a444a88a4303c61ee435080951146238c030841f114e0d3c27a882d0d6219da13ecad10aae1fac5638a3901860c0429e853901c2006c45380bf083508560078ad3049a2b3c463808912da26145688acd0f5a2a0c2e082dd05f626940844081801e2b4c4c9827d11c6170c0f1823f046a2b340408ac6809f003c56881650aae1fac1a38ad3118e111459381a111322d344dc8a39042a2b442ab853d11de14e445680e1009e229c4a583c50d6108560ab830103a616f42dc84e708e203841de82148603055c20c42fb801e2b4c5678a43158e030c517852909aa2f5460b42dd95a62b3c463886081132b442ab8347088a0674593800f15a615ac2ea8a830d622b341a78165045a238c13882770eae02240358157092e299a14ace4f07ce2d1a135cacf150613f212ecad10d8613aa126c00f15a62b3c463888f155d08fe4f18ad2840f0cd414941eb95a6089c1168bed0cd907566818d05054e203c106826883a30c2429341918b4e08fa09fc4a7027d063644d8f0b0a561c9c2c3886d1dbe0d7c77a836a8303078c60a41418186115a093c3c10661031e789852a813337e437e809880c7014c4b04047912607ba021c83f108e2b7a007c1910bd617bc59a8043159e2544568855708ca003c566830302ca173c1f88631179a18b404f8127001e2b341818191166a2b442ab84650b9e05943168053179a23740218acf12a2031c103825d125617c44928063008e111c0a0412780a62b440938353159a2b3c45a892f0d322434126803900e6082c3cd844103d60f143c0414191461e02063c8c713622eaa007c043159e0cb4567804312a2003c03d8068801f16b4568846503222cd4567800f018e231c4d88942818f2b442328557001e0fc41a9830303a22b3c02186a512a205043268448801f074466d88fb007a35ac0c080c318d2090c36c827515ce2e0400789b1141d003e06280c71c8e2b3c02186a515a211940c88e870be63c4c59a89510aae396c5a6892b0be2249470688cb088e37e4451889f11421cd456c84db07ce26541a38295114e2d2c04a8bad001e058423087a5031a185c3ef85890aee0bea0c0c1d10b5a2b44232803d032217ac2f78b3500862b3c4a8855705ba07542ea89cb179226c40c08acf00862544447826a830311141a382950302058423084e109d2151c24c835309e2049c3cd80ab0a120f1421888cc85f7281424a8369015107560ea89b1141d0a564ca829483ab00f40c881d105ba010c1ad867906a62b4423285eb0bde155c4ca8445052a058427089630aee1e6c2188b2883a3081c5684191959e064419680428323089401e81d5007a08940e884050806238c5688acf032231e423e82cc83230894021803d03a2101420188e3131e0c0c56786a515a226c4185830912a209e40c887ab0e6a26ca0eacacd0606080c0ea85b71115074601e822503a2263c17d830d06062b3c02186a512a22b442ab84650b5a1d4c63c85950b8a18d446387ad104e05a418083530006258c19984ef087d0746568803d164e07421b2cb6b15c6206a199cad1159e11942d688590cf20d6c1a984b90b7a1b42180cb9d14ad08e6516895c846b2a4415e41d5833208e44c7413f894202aa07acac7061613540838451180d010e0ea803d158e030c5688acf116a0c2c17083c7033a06641e785eb0bde119402185af159a03d445a886081eb0c041b280f511462284083813f0906078c03589d10b2d04fe2d7819d033217ac2f7822505c2155c563805b0616030c2ea8577051e0ccc1a984cf11c60f640438297046a0dfa07acad108ca17ac2f780c301ea04fc2bb83330d72238a1b2c45112490c0656884650aae0bac563805b0616030c26a8c1712120c040888113027e0d3c1a6865f11c62fdc1f1853917a5010e56884650aae1fac5d1804286c32b440b285cf0c6206a458443459ca20aea175cac70186113408a84d4855b042438a428384d22dba135c515124a22444ce4269885a10cc56e4181868e11140c04233889a271210dca171436150460d41d5807a2b1c18580c3141e100c20288e305c20f1a0e8c279132a081c4d341b99dae0f220a0c7db0fba19d2021c0bf00bd00f60218acf065a00f208bc7d9015103ce3ef886d140a02a201ec043159e2b1c01e810f00121354228838081533b5c5688eed09361b22047c5ad181d00f65638acf008622d401e8ad313ca09a44878acd08fe175456881650a8e09ac5e4855704e2044435884f11502023c2288a2a814b14fc2b8409996a2086a01ecad1008600f456788b5143a2b1c004809908a213540888113022a06b42e285cb1452184a04ccacf0702010a047cac70626016c49783f3007201cc105808f089e11341e28add08961e02047c4af1146249202ac75916ee074a021c8bd00aa1ecc56788c715a2010c23f846508ce0d840d78aa9159a17541818165106608b43c28277088a0d1c044806b0841010e5688557159e010c02a87b3118e2c1c004877d159a0c240b28833011e170c2dc85c110ee1ac41388099088a0d3c24e822d0c5a1ad40158c4703960ab4298408f95a2010c5838acd02ca01543d9877d0612155c5678951118e2a4440e8a431256228c2238347114e01842de808f083e01e40528c5b072e))))) (q (q (q (ReplayFast.packedGroup 6 0x91e20a81d2826f2b1c185871700b616fc231888f0a5204dc42589090a2e2bb209bc0c911ee0dec34040bf95962b4405f8137048e0894563805b05ad091e1b58ac9104a1db411284650b7e28bc4ca8ac7031630244d8840511c61c5c1858009182a0ca40208451089a24944b4824685af16fc2ab87170566108412fc4650b7e28bc1a3861306fe074c1a683d908360e143b14137817e0c9c7898ad108ca2b2c563805b18d616fc72385571c1a3b5c62a86d31a5609cc6b58717061604dc72d8cdb1d0e0cc4081826d1702232c26d83e7132a28bc47b87a506521c94228886d00f637e456c8bad0fbe28140dc8edf0b0e39947278b51000a0a7469f811b0b9e05942de84ed03a502fe5688acb017e2b1c1b58ac90eda0c2c4128acf08ca16fc5178995068e1c5c0048329118e11442278529089a25a43b188e3182a010412385790b1213140d64247844a0dac1a3846504960b5c16c89c50f362e0c55a815116b904de185825e817f119456385bf0aae1c5c112830b132a28bc56788f7017e15e42c485eb0bde0ca42288529089a228c12388c708ca0b6409b424788ae02f41238c24817f1c5c4ca88f708ca16fc517830b044a062c125859d059e0b640ce88e3070e022c0418425017e184a194cac700b6305c484888284bf08942df814f04be0b7c0c389a100a90c9e1af8aca83cf1c5c18584310f2505f60be81e685c728f44f9429d9a56336c1988d3315920a741aa822e84970b8c12542a79cb63b5c3d28366841b340c68282a703aa08342f48b28845f2af44598d2b10722af4117850e849b254403d41cd839a093201dc03b150d09de3698d2b04e6040c3798277041107c65b5832682f734ac63582431a6634fc6a48acd18aa1b4c1398103158e2f0c194817b0d8d00166958c6b048634cc6a48ac718aa07c455e86e7000a0a8c09086c68863032c0ce82ce884f30440f7442181b202f2186cd2b0619103e16f88728773231418843678fbe143437a436380823052186cb6506190d7e2f9840e83e3090c6998c551a922af4373828d03e10d5e62a86d31a5609cc07f83f317020d644658e0d159a142c6a08c6b048634cc6a48abd0fc20d7c6fc8e0116a20fbc30b8ac71c9e399431483570e62167c14983350a563c2c44d836706c60bac376835507710e4e49f8549111e20a438143518efe2fcc33142478b5e0e4c44788a3118e0d1c1bf8ac70616016c20c896911c61e04348835113be074a09bc3470b5e24ac4b4862f16522714123813709590e4e0a683930959106651d892a881f11b44d74407865a2b3a193cc6b158e3154550817b064d0fe64c28afe87e709cc2f643f19c021f7c70a8a05168e2dc416e43cf85d61f7a06ecc6b01ba2b1a0b7c16f02da192a126c3ef0c2e1afc12685b30fbd037606e83e70dc50f265d784de878b383456c43c188be2b4a16ec7270b0e21b416e43bd959a0c1410c801f00420fb459088fe87731b8439643b598aa18421b5c5bf0ee90d7e1f38bbe81bb34ac62a87a116d60372199c8b510c10c365e187c906510b7676f82dc860309f4567417b8c561bba06ec80d02f60372176cee105d907ae76b849b03d50bee15e848885db3bb439b8ef51e1a13fc1498bf906690bae090862b102102d62de80b485bb1a9c051c35f014507c60f886c68563126c56842a1868e14cc30a846d0b7e0e544d9844718361d8c1da41a7958e069c385427d918e218213bc121054503766958aeb0dde037212eca41155d093672d86171cca18a435f422d95a6231c55941ff95a6231c541866c807b2b4c54188b90cd9003e0078ad3007a2b3c034888f118e2aba040c1ff009f0c2c24f403d801e013c23f803d16a6003c027847f007a2b4c0408acd159e22e42b5830315a2059413c82b1158e119c234887d169e155c52f876509c60d4c1f58b7d0cd6089c13b809f1522249c328846f0c010206007803d13ca2b3a01ecad1009e09340b2800f08fe2b3c04085d501d200f423484670b6e08b2126c04f08fe003c56680e9159d08b618183cb141e0c5c03588e2842b0c442fe420b92da302a0f5cedf1e160a8427f861b066a0a4a074cad3150602060408ad281c32b440b283030aae20cc62386c4809f08b40078ad3042a25b456781eb118e013c1a380e10cd208d2070c44515a205941818557158e28e417580c314a203a429e853901c228ac10588a7078a0972074cad10aae0c040ab85b9035a174c074422d801e2b4c56781eb007a013c4478a4311e22b1a10ac279001e2b4c5678ad103d605941818557118e013c2b585d515061ac41a7822d173631220f5c00f159e2b3456981eb001e2b4c56788c710c107ae4638a830ad6261430187ad0b822b4417d89a5021102fe0e9853904d10256185861c81131f7c63b8c750f490206463856a809f003c567804f13ca2b3456988b9049a066456885570fd62184040801b00a60f940448447162602fc471841b1251022600d803907ca1e04451841b148602fa040c00f15a62b3c4f288b907d62b345688557033a297c0f58b270eae21dc3dc810910f101861dc88aa809f003c5678eed15a22b4c4638e471cb609341768df9007a067c7898cdb11f635ac1a383e709363a1c044896d1dae020410a804f1c1a1c8426d80610b86103c11f8e710e4a21b4398859f05260cd42958f0b113628143ef8bad15b2) (q (ReplayFast.packedGroup 6 0x14c1f281a706d62b241a38717159e015c004807b15a6155c02983e5034e0c2c024800d0ec624b4223839511460f6426c8c4680f72b1c0258763080a111c510899b072a2b34450848480af2b2c568804d15a60d7c7898e5b159e3a1c2ab80b100a60f940d38c550da634ac139836b19b60cc4081859318ee391c7068ed71ad609b45c0872109b6015c38b8ad308ca0f941a3855703ce0c2c47b85eb0bde0f1c02482d9001a1d8c496843d0b8a197c3cd8a29041d015e5638c691112254403d829d16a2065472786171cca21b43148a0503723b7c02b86ed0e5a33c45a0404b8836012a026cacb15a202c4068855700a60f940d383470e2e067459388e30fda042c567808b03c6155c02983e5034e0d1c00d80190b7e231c4a88137148624c40eb8a9112d201340358418809b228c44f89c1009a12bc17d81310a7214f4566839702ca2a5c2e9831682172b1c47b8acf017e231c0a3806b1556140c2288ad5008a25a41d740d195962b44058805306d62b24068810b0e5e2b3418184488217002438b855700a60f940d38347003a0064563830b00922b3c0a3806b0b5503465688acb0e2e02c462a86d31a5609cc1b58cdb0662040c1a385931c8e126c7068ed71ad6046c1368b810e42136c0858889048e155c02983e5034e0c2c47b8acf009224c40eb88c71522290c0f184471146227c06882fb0aba07e2123cc69053a2b3c70681951d0e0d1c49881d714862d4422388a31c9e31947898e5b0c1a3bb2085ce470162164c7068c550da634ac1398ad106d6336c1988d6b04da1c8426d810317022b2c08d87170aae014c1f281a709363b5c5638c6b02420a740ca8ac7159e231c1858e8700a6155c47b804903c602fc5a88e4f048e14a4450889f05f62b340b2809d021607e2123ce5b0036006425783731e263bb430641a7869e0dc41ec4147918e16fc20c8521154e1dfa05fcacf118e02fa08dc71707ca0d1c4ca8147044a265438b83e50aae0c2c47b8acf059e0b5446385890bd617bc16c80490116307408d4147958e2b3c09bc93103ae290c22388a30ec6279c3c040498836012208dc225068e16fc0458a0b0a42109404f843d0f362ad451483850872147205fc88f155d02c605f8ad318aa1b4c695827315a20dac66d8331020634cc1f380b11c8e383456583f3023626f44598acf026e04346fc87190e42136c0a386ab0781051e5698225159e04346fc89511cb63a1c1f38e470936383476b8acd1a7e0d7c35288411a923c4c2938eed17860b5c1e44137817e2b4c08d8e5b159e22cc4de80b11d0e2b442328c550da634ac139836b19b60cc40818d3307ce22247238e0d15963b5c6b5835f04da2e04789872109b61c94436824d1bf22b645d687df140a06e476f85871cca393c5a8829d157a31a46a481e70d5634fa08dc0b11d0e2b442df80bf15a611945178c550da634ac139836b19b60cc40818d3315920d1c1f388891c8e2b2c2ab849b1c1a3b5c1f980cb0c26238478981470236097c5678e5b088e0e8c02e805b12a237e40d38c6915c21c64678850f0d0a0c3439084db01323bb205fc0b1017e2b441b58ac90b7e2b2c09b80910e5e2b34181828904320e5c56780791382075a09bc36b159216fc2ab85bd0e5e2b341818165043204dc23f8465159e254446389130ce217545f48b14826f155c51781d30fd503d624381d2817f2b4456580b1017e2b3c04880210b7e075c4e0843b00f2069456682190606059456d40bf959e2b2c56880b101ea37e41a380cb1e2616f47438e4707ce383462a86d31a5609cc1b58cdb066235ac136872109b6040c5c087171a6622242df855709363b5c0eb8a911486231c22388a3113e046c09b8023147e053451784a908fe14e429e8489159a350410c830302ba35242fc8abd1cb6174c10280be826f391c1f38e0d0da634ac1398cdb066209b439084db02062e045e887a518d20a7409b41a5918e2a0c1ad41379cb602fa08dc3470aae097c4ca876317e103d64988ace817f06541f840b195a22b2c05f80b115a616fc09b8091158e0c2c56788c70b7e002408d83bd17b22a0c4e0843b014203d209bcac706162b4c5638acf118e155c08d845115aa244c5e88023145e11fc0d7867105222b3208dc009158e2b3c60b8329145e06bc56083fe819714cc43140b19c8e0f9c7068c550da634ac1398ad106d6336c1988d6b04da1c8426d810317022b2c5638e5b159e02fc5698c6b0aae126c76b8e87118e04dc78980b10a52228c44788a1113e37e456c8bad019635ac568836b19b6396c56785bf1c8e126c76b8c75145e11fc24483571dd9032e3d28bd10fbe046c502829d09960b72058cacb15a22b1c05f80b115a62b3c4638717068e016c2df85570192032c47b841b0f0a00041a7868117fe0f64358845106fe1d244958091077a270417d843b08ba069433b40b1826e3c4c5698acf118e0c2c6b5836b19b6396c1a3805b0b7e391c2ab849b1dae305c1948909069a31d427a814d145e12a423f85411dda07ac1ab8a830ce228f442e80b083d7223c42e8246826f3a1c72383e71c1a31543698d2b04e62b441b58cdb066235ac136872109b6040c5c08acb158e396c1a380bf15a631ac2df849b1dae118c09b83730a6629a45ff8df906921e9456c829d0e4a2eb45a8886d0fbe393c5028e650d3a161c76f86a703d5) (ReplayFast.packedGroup 6 0xaf450d8ad113ea21743c740e995a60af407441e7853635220edce471c021bf470a8295014d0736570831483732b6470081b883772b2c5688557188e2aec2de8be880f701ec56341458342061c0a241b99c2a0732040c187010106c613289ea831f188c054417d8d121b5a0bdc88f04b905160a28ac882b71f7c7328a05028f0da408f41378eb614da08fc587120a1cdc27d829309ca14ac1588f0a82371bec26b40f3973218a2068ce5b0c2d01160048ac480470694567400d9596238c30740059a56336c69f86c7159a2b2450a8b408007000c564836b15a1000e0588ad3044a2b3c565800301622b4408d8d3f023e011456985af08ca28bc76b8c550da634ac1f98e87129a00143528407110e095c4dc89551c8e076444c8239186237e415089cb118a24d44a0836b057e121406887191e26396c1888cdb036206ec6b58b3706621ab45c086531a6614d437c8d4918f6136c55e87250dfa03ca002c003129a3a1c56580b115a2046c69f811f15a616bc2328a2f18aa1b4c69583f3158e003409b833310c2391c4d887170be617ac2f7834706d6165c7898cdb0b8a05ec1ac8eed000a35ac4bc810d05660b1c6fc8b1f017a1be4223820d09b61d8c0a38cf10045051e72d8ad31dae1bf430b886d054e26540244005800602c45698ad115962b1c09b83330b5e1194776811b1a7e003462a86d31a560fcc1b58cdb02f60d642f98f131c8e396c6358e87145e126c76b80050dfe136c0a38003129a221a0a3cdf91c021bf430b82bb10da393c0548a050fbe26f41758c7b07ee1b1c1468ba4826f000c0588ad1181226c4430411f959a2b3c08dca2113622182022cacf008a000c4ad80b115a62b4408d838108ca0d1c2d78acb0e2e17cc61881d904ae26a447287690ec617f420d821a8237000c4ad80b1181222644d88924808b2b3c001833300062b2c0588ad111323a1c72d8ad308ca16bc76b8c550da634ac1f982731c8e0d1c1b58cdb0662040c08d825710c230c45108597118a17cc2f585ef1a7e05ec2e283110e063c4c2ff8a0114120d646fc8541143227b45168cf10df22ad400384db09e61c9443680a9140a1f7c37e802302fa011208dc2571811042e62a8c69076a206a068c6d31a5609cc08180d10662336c0a7853f05be061c0ed40d18da634ac13981030de60cc445982a319b616f429f861e817f164c11483fa8163000c13e8ace813f2984147407b8e1a1952022ccdb18aa1e8469583311a6635245648c6b004631dc3cf850f12fe00841b28aa0804731543d08d2b066234cc6a481f0801b31ac5638c550da634ac13981030de609dc104828d16c1000e0068003065a2b3a001c00d15a22b2c5638acf1276000c56985af08ca28bc1c18ac706161c5c5678ad308ca16bc2ab8c17069e2b0c55584d50652011408f811d07ca015c60a806b042e165c2f5865e80072b2c5688003001a008c1968ace8047053c0c3853f05be076c2ab8ac700b60c2c56780230e2e01ea011c01f0046015200cc019003612ba030cacd02ca0c0c2e78b9a80072b3c565800d065a2b1c02d893b117e2b442ab8717061602c423388f7000635ac59d8bd9035e228c60b8909159a2fcc264821907e9000e568800d15960cb4563871718d624ec62a86d31a5609cc66d83310206126c7068ed71702000c09080bf053a37e470087e116a20fbc1c18060800700341968ac712760e0c76b8e87001a19645688acb065a2b1c72d83e71c1a31543698d2b04e6336c198826d0e42040c5c08ac9016211fc2318717000601ec00f8023013e286c0f5409f9bf22b645df872510da07a4789846711ee31ac24d8c1715560d4c04f8eed0e62167c14983350a563c2c44d8a050fbe1c6c5a88005053a35043158a830d2d02c6565800d065a2b1c1858ad100b624ec45f855701622c6459d892b17b21354451890906a216fc51740b195a22b2c38b800d065a2b1c635893b18aa1b4c695827319b60cc4081849b1c1a3b5c5c080b1024202fc14e8df91c021f845a883ef07060182058cad115961c5c006807b0b7e28ba030c32d158e155c02d83e5034e23dc00d80bf003219647438c55155612bc1b9841b071a02c2001cacb001a0cb4563830b15a2016c49d88bf0b5e1194517800316322cec5ec8909114612ba001cacb15a2003419680bf1bf20d7c38b8ac700b631ac62a86d31a5609cc66d83310206155c24d8e0d1dae2e0456c810b02420f9414e81a71c022d4447b83ef01a20f940018ac9065a02fc563805b0cb222fc743855718aa078c03a83f9150602c422885291146042451e83d90b060182085cacb15a200342d78465145e1c5c03d40d191c6012a058cac71cb61f7c502812100060f9c70686d304e6336c198826d0e42040c5c08df915b22efc789805b18d6305c5558b8906a6027c69f86970d8e0a34575872d1ca239940c68eec80f70cb4563830b127625f41c188a306521a04561404d82b6109a006c00d1d0e2b2c568855701620f9402b804d15a6119402981a718aa1b4c695827306d6336c19881031a660d1c2c98e471c1a1c5c0cf819d11c6396c7898793125a1d8c2f585ef058e173c21e818f1ad634fc1368b811a921c8455e84db09363b5c03d8ad3068e126c76b8eed097602641d18ab480f70f641c480991dd9015e2778539041d00365658ad1009a2b4c23285570162))) (q (q (ReplayFast.packedGroup 6 0x2b3c5638669030e04340eb8235088e19ac0fa83a903660eaa053cacb014a2b4429f8ad30112002c56781b7158e0d1c08688c701d2228451181af187e14a45ac8c0305920c2c48440a58016157c567408982c631543698acb19e2049c36c815f18d6029466d8ac90f420d2c31b85ed15a22b3c005855f09363b5c569814b1dda03c46a087bb06b23a1c08681191bf238340be88cb07ce09dc56c80a71e262efc7238bad0111058e56580a515922b3c0058acd01e32b4c3d9816301e219fa052cacf0016157c29f815f15962b4c0a587b315a20d1c08688c7030e27ac02d8b0b159a2a0c4d281af144627cc052852906160024484416395a6231c3d98a8301d20a044f9868682bf002c56987b302c62b240af884502961c0441e876d159e06dc3348821068e04640eb8a91148626a411a8aa9088e24d445183cd0e7629d43e881bd13b9058e567800b036e2b340a58a2715a1052e0b18ad106d62b4c00587b302962b345638ac915960c0c5688165159e25443348009043216a40af860701e221143b382bd155219ac2ea8a75106a29643e584f904821c444288ac50fa2130c0e282b882df0dcc18e4163959e157c005414b80162b1c0db8ace816b0d0414140b19a562b2c62a86d319e2049c6998c69076a07fa01ecacb0aae07ec0e8857c80172b3c005832d158e2b4c45c8ad104fa00f40018a5b02c625b40f08acd0ad20c1413d82a506fe2b341828acb13d620cc2ab805b02ca06640d3839d039500f65678ad304fa002c1968ac715a200f4566817d014f2b4c45c83eb14be227c4508109151a31b41c088f50cd900f65698a5f0f5a00f2033cac91062097a005ce47159e2b4c13e8e0d07ce35ac62a86d30296336c19886d90bda002c03380b1014e05bc6fc84910e42136c05a8f131dae2b4424d8e871dda2b2c67885570f4205f445188a101d21fe45c081db062a31dc63a83bd17a103a64d280e882fb2b2c4f58199060a20cc46389250a52254460b834f11ee29cc0e5416f95922b4c463816f02fa07a20a5c06706d62b4205ac0a715a2052c00540a795a6019c0588ed7159e09f41f38e0d0016231c7438e471ad62b4462a86d3158e31a4444898d12a22a445cb8669041237e436a8a4312d2250407482bd13521fe43ca856b0f6e2e0439085d514fa29d43358ad909b62eb40538ad115a602c43db88a30a66118c4fe8ae90bb60544341816910be0eec53b40a79e26029c7278b5106d62b2466d840d0399019e5678ad304fa38340058e871c8e35ac7768ad118aa1b4c1538d41016a060c7898195016a2b4c4b68acf04fa0a9c00588c715a229740338569044e1ee43db81090a522b2c4f58165073a085c60b41959a56142c13983f30de62e041ac88cb09b6289c5648cdb066234cc6a48abd032a034410d81b11619086e5a88e4f01e6028c08d872d1cb639942c38e711ce626f448d850f0dc233c43d04217869e238a0c1c00b016a2b440a5cacb02ca205a05acacf15a609f41538d4107ce38341a3800b118e3a1c7238d6b1dda2b4462a86d3158e31a4444898d12a2052c1048df9148625a469586d9020609b469988a30b7e08642858b810e42352456c84db157a2eb45a880d11c9e03cc0c183e71c8e37e47068d6b18aa1b4c10486d91a56040c5c08ad9175a002c2858d331a922af45a88e4f01e609b439084db01a23a1c5028369043216fc1a38eed15a214cc231854b18ca396c2ec8cdb0d8e2bac396811b0dda241417689b7137a02d43d241839e26028c08d872d15d6085c5658cdb03062bdc467837e83130fb4612414b95a6290c548889f15a62a3433486bc80172b3c56988c7159a0a8c15380b1134a2b4454187ad13e62494228822d046a2b1c23f85c1068e2b2c1858c17069e052c6b58c550da62b2c67881270db229c45c082a315a22b4c5678acd054e02c411689a5046a2b1c4638a830f5a27cc4928451182e016c1858e471c1a0f9c69f865b0016086c6fc84910e42136c4a3894f047e294c52c80e9130611fc2e08ed7068e126c7438eed1062062420683110c7a275c66d84c10f42205c5b68f131102076a0a5cac90a7e020455c814b11ee0ca2153cad1159e2b4c54188c703e225b43c187c10f8628f44cc892508a2254414a8ac685472b3c13e8ad283832b2c3e087c30382089c54188c712da28f4492852912a2305c1a78295142e2b2414780c9081d0a565658c17069e0d4c02d830b10ba025447b8295006b00d417741c1912a0c6a0dec541038206f433e41eb83d62b2a150cacb0422013a0c4c53f03120eaa14acacb0616042433c885d082a0ca210aca17042906a65688acd02ca2b4c0f887e703522c52104c20915950a4629f8574851f2b2c0c3809511ee275213bc19f07d1097e3b789da82fb20c4323893f02f9097676b8eed1c8e393c190424798ea1e5c31d42398f420d2a114cacb15a21a3402f40a795a23bb424d80a6815b02b430e421b911e2b4c4638aae842f31545638c6911121b1a107ccf115962b1c444810a83ff2be43fe829c82b71bf40688e4f02b507c656981f10ce107e656988c71506317c0ff41b995a625b433841b795a619cc33487710ee606da051c2b10145022606886bf1cb6022472d8617159e31540dc86bf079e0ad20f8cb950cd907ae47189ea817f168c05f40a3940a0da448280a283d32b2c02d8ad3111e) (ReplayFast.packedGroup 6 0x31543698cf1024e09d4390804f00ce26942f28747142e20c42f988370d2629b445a810302ee1ea43b483cd10aa1f3c15c8a070faa1fd43f787d30f3207141df81c2809f391c26d86d914e22e041d68df91cb61d1c50b88311d0e3c4c776812900ee0f9c7068ad1001601f42f980d900be2b2c185805b159e269459a85eb0bde020403385e5023e35ac62a86d319e2049c13a87210db229c45c087e1177e34fc72d8747142e20c463b8121009e002c4d28cdb07ce17cc7898eed0cb2040c392851516a21c6c064404f9c8e013c0a282a10b99013e03b83e515a22b2c72d805b0aae002c59a85eb0bde02045678e870be63c4c03e8eed1bf22d440ad84b516c6015c56e8205023a013c03981a10082313a094cb5102b62b2c3d28811082a06840cb411f858e1e9c59285e10e8a042203bc0d9001617cc03e889900ee019c5678c3110c20ee43754077801603642f98acb0616226450b807d10622b440c38acf1862218446283110ab61bac31e826f058a017403b41178e360d1206cc00b15a22cd42f585ef159203640404103821222d443c40c99d0e315432c832d0fbe31ac5028bbb06d21acc08f4081932a2b2c040828f0616061c2ab805b080a03240428415063e0f0c1bf8341069a270c0fe836f182e113419540f1868e2c5c278853f15960204185817f087a2f9a06ccacb159e002c5648ad111320e542238a810102095c26280d881bb21b432c811681b30d1c29f87f0814724fc374407d8016017c568800b132a04a456580f100162b3c08c8ad10aae265403e8d2b159631543698cf1024e34cc69f8d49001603c456485f31e260c2c5688acf0232396c02d899507ce38347438cdb0f4209cc0818eed04ca1db43b78769012a10546b5899d11ee09b45c0822f0e421f845df80d907ce38345658c550da633c40938d2b04e62b243b68d6b04da1c840818b811a6634fc6a48cdb0f4208bc3f08bbf00160c2c1328ad1132a025447b83c705ee1dbc3b4899d1cb6000c776865901461c9438d80dd125e1a2c228835d02e903667238035124a223c0848df916a2078c0ad80490f4901f603e840511c6025420a88f70836012406c8bd080fb34ac5658c550da633c40938d331a7e35240788ac900160c2c2f785eb0be62cd45688acf0232155c4ca83e71c1a336c3d08003142e09cc08185b100fa2b2c185800b0bde17ac2f98b35159e03c408c805b15a2155c56485b100060b1c15980e9104a105416d80bd06fe11942cb84d9025e305c54788c915a904be565805b15a2155c16d8ac90016171426c8c17151e113445186cb138e2024375407d9ad609b45c0822f0e421f845df807d07ce38345658c550da633c40938d2b04e609b43908103170234cc69f8d4919b61e84564822f0fc22efc7898e5b1dda196405188b50e4a1c6c06e888f10f101f609781e311c6025420a88f70836012460a83c717a2010417b809100fa094a097ce471e262b2c1858ad11cb6016c2ab8e871592285c00585b11dda04bc451888f021237e45a8873d02b6242c4de84b516c60134109837f03de119454784d90b2d04be568800b132a1bac0ee8395088e0d1c2908c34825307ac20285c6806b2b2c2288951006a0ca206ece870cb21f7c5028369023e3994728832d18d634fc7068cdb159231546fc872d01ba091c002411980062b2450b800b1862218444c88c5062217cc50186eb11622602078cacf02322b3c0058ad104ae0ccc078411995a2002c4ca8acb030a2cd418582df030e0a3c47b840505aa03a407840dd9d0e196419687df01ba28147288e65028d03c6565805b0aae26542d88b350bd617bc18582df030e0a3c05e81290a0a022c1a089c3084503a6565830b00b6155c45a893b065a00241638b3b082a0e0c40588a3146624241a840a3916a2d444478878813b297c1fc89cc8113315411c405787fa015a02fcacd060a2b4456589eb106601d40cc805e8017315436980891a560fcc139800300162b3c5698eed15a23a1c61e88c7159a350407f850b013a2b1c6348889131a290c1968951041237e44518e4712d234cc38c8d490f761be426d8acb041e059455086fd01a203a43f3886116a2155c72780f301462b445658ad3118e155c61e8acd0fce07c40b28a431146263446b82e70606311c20980590bbe2c540d485130f99028e78980a304320c0c0ac8b9b06fe396c73285870f0200ac3d240e995a6231c489409d959e0224001800b187a2b3456988c715a225b443080e90fce2b2c4f58a2702ca0c4c2ab805b033e2b2418b84cd0432302c04e88a3014e0622074cacf15a6231c4308089000625b40058c3d159a2b443e287c7122604242288ab1159627ac51381650626016c60b8ac9099a0d3c1a68c0b03360dcc297809d003231ca053cacb0aae0f940298c47034e238a052c4e3025e107a044c00b011202945648acf15a2029c56580f105522b32053cad3159e2b1c334823515962b44567800b158e06dc566816501122b4c16082c70f660adc4638aa90eaa20d45cd81ba814b03a4568815f15a22b2c052814b08fe0a44569800b01d2029c0448acf036e002415b80810232231c56a832882bf289c566414b81d22b440a5822d159d052e5138acc81d3029c4518ad3159e290c56340a781d22b440538a27159903a6565834715a6002c3d980a7159a0c0c56881650a7e)) (q (ReplayFast.packedGroup 6 0x13c2c285890ade2b44565805b0aae0c2c0038983130a08d415e8311021218f4294839513ae305c038862f0b7a13042f080a703de0b0c0328100800f2b2c02d807d0016012456789a5118e02741a385890ade001c03f844703ae01c42288968800f2b2c1858ad1009e155c02d800b00fa2b3c4d280491506231c2b785790b0a02642048081159226541bf81ad000e228c44f810907b20c440f2840b06a623dc0b48679013d001e62a86d30102336c19886d919e21e8463b8b6d0c6e2b440278acb0aae026402b812100fa01243d6800b159e254c52c8e5b0be62694463809d1c8e2a0c32d849b0ade15e42c284091dae17b45648e870bde17ac7068f131dda14a40be89251a7e1aa44a8894f1a920d644658c6b09b61b3455087e1160202845b18c7b000e160c508829481431f7c502818d1cca393c0868b50813301f40058049159e08ec02f40818092002c56880990b1216144ca8acd0b8e020204ccad100922b3c03e823b06d502265278a75149902060c98143039501f6001800b0bde17ac568804f132a01242f9858b0b1215bc5658acf00be02041858ac90112000c50b8acb0616155c02d896d05660b1c07487bf0eda310405e882f05b627bc451837f02d2140403e408983822d7c0448095012202f421282af0876028403c81a5020d02564638acb0616155c02d837f012a09943b787690c3a23dc01a8925114601f204aca1712da302c4f788a3142e2b2c2ab805b06fe03d403e801d0a021cf40b4804681132b2c20a82ab11c6022c05c407d918e2a3c3bf835304d626a203bcc7b051a0c92039c43d02a9013e024827d159d01260248225001501260058ad10092119402785ad0b32100c20284d3068e000c565830b11c601cc03e805b012a002456488210bc230543b684bd02510126005805f00160894044804915962b24568800b132a013c2d88599080a0034471876d14de002404a8362809301dc565805b15a2155c18580891592285c567800b009e26542d88599080a0034471876d0012209420a85e1012a012401a8937083630544d981dd01ea010444f867b090a05444d685f513910226005804f00ee2b44042cbb305d22b2c0c5808080fb2b2c185899511c60b2c04a88f680ef013c0058ad10b62089412b8598805f26c4005840515a225444dd896911461cd401783ae80e70d1c2d6853f1656064c1c3404f95a2013c567800b08ca16b403e80d9106217bc2f58b3515960c2c0398081132a017c02d89a500ee15dc20289b10812238c04a85e1070e23dc20d816903ba261c01a8041124a227c084831116961cec1e689e90cf501de6788c5515a2002c59a85eb0bde01cc0408cdb0f42017c3698acb024e1b6406c807d175604cc03b8b810d5235ac078834a80ef2b4403e80d9009e002c2d6834708ca2b3c039808500162cd4568804f175634fc62a86d3159633c409386d9026617ac2f780730102336c3d0807d00be196c1f38e0d0bda396c567849b1dae036474385f31e263bb463b812116da1aa46a483591196028c6fc8ad9177e047c074832d1ad631ac55e8bbb16a201da042c09907ce383462a86d3159633c409386d9026617b459a80a31bf21c643908bab0bd617bc0408cdb1cb63b5c74385f31e262b645df80850e4a02a467880e9065a35ac6358089110102a64368e47031d02663d2812f04ca1052042ce0d1bf22b64568849b1dae3bb45a880990e36391c06880dc80ef1cb408b407398aa1b4c5658cf1024e1b642f68ad1009e396c567800b08ca0d1c2d68ed701b23a1c2f98f130bde17ac59a807d04ae0ccc6188861129a2eac09984551c8e23145668d3f0b8a0c4403b8cdb01921aa41ac81231bf21be426d80851596002c03e8ad1009e2b3c2f585ef0b5a119412b8333166a115403b81231bf2016c2ab8e4718aa1b4c67881270db204cc2f68bab01b2171466d80c90d520d6437c84db1a7e3524566865b1862218446283110616396c1a38ed710623a1c2f98f1318ee04841f2805701522b2c23285ad096a081432f81ef023a12f4094807281531c9443680a9140a1f7c08186fc810b04bc392886d015228143ef80850df904be41889bd102216f432189d6825301044eb4123929a145444882be810b02146b58880823f34fc6a48acd0cb6391c568849b18ee164c0908bad04ba2d1c70a8e01020722045508d6b0d9a03c65838c6a819333c462a87a104ae2b2c3698127068e16b45b6834b041a31ac472807e810b196c6788acb068e16b462a8b07163e31ac2238089085213146a487bd041a2a8429c812280ef0d1c58b84bd096e03c2027cacf15a2002c03b899500fa036441885ef0bd62cd4565808100be0c2c02d8067134a013c20288e3012a105447b8c15006a01044d4876911f9013e03e8ad100162cd42f585ef00ee02040338acf00be26942f28cf118aa336c3d08acb0da6049c02d85570616265406c8747142e17cc02780670bca336c2ab8c5516da0d2c63b8c7518d625444d4817703ca1da438a88f7189e228c0208bd1010a3052027c04f13d605940f581a1058621740f780850572228c108804d17a1013e568800b00fa17cc06c807700be2b2c185805b159e269459a85eb0bde020403385e5023e35ac440807707ce3834568800b00fa17cc06c805f15960c2c02d8acf134a2cd42f585ef0102019c2f2811f1ad6) (ReplayFast.packedGroup 6 0xc8c2b38a7f09c22a6c43d816906da1ab40d5891d087620b41bf8bdc806f00340038ac71486228c0eb844712622544548832d0016000c02683471652131436e8c1b07a60dfc4d4854115921e0439d87691062192201ac20905c900ce04c809f01020ce404a82b11e0d00be56386a50cf2254453240258342302c564400d804a003456882771595009600582250066001c563802500062c1c6b5865b18d23154444805519b60034568800b08ca1b9469f81e7157a1b4c10486d900e22e0472d849b0b5a3b5c6788acb159e26547768599080a26c4743832d11c62e5c723893f1bf200ec37e8037005d00960058225000e2b1c5678033006a2c1c5658ad1001600342d6859913622e5c49f8447000e2b1c568800d001616b42cc89b1159e119463c867906a6265420288e309a617142e5855704961c5c3c982d310ea106c178878107b20094457848c806f2b44565855719e2001c563895107ce22246348c550fbe03cc7388e73137a2d9c48d850f07ae18644028b571c1a34fc03d886f0606059440880370bc100d602a8cdb19e22b2c5678007158e254401986a515a2002c4ca800d07ce22246348eed18aa16c411285991d0e0cb420289b11c8e238c5cb86d51cb6250449f8447008637e401a8d6b05a602c401d8065140a0da439880850672139404e890508ca092c32b87170f26169463c85cb083619e443a8049115e1e04012848c80cb1b4c10486d900e22e0437e87df01e639c473989bd16ce246c2878b410c3100d6420867f006a1d244b789be80ab002c1128007158e2b3c565800d15a2002c2d881850b3210144d8838708362e5c49f84470ebd010e5638f011e0615b4474880113c2010c09e403395922b2c006800b15a216c411282df030a16641c38033039d00be43687310141003600685f30015004e37b86fd0392391c402893b12aa3832006c00d0006002c0038ac700262b245838d6b19b6196c56884650b5a2b2c4448c6918aa1c5c517805500163a1c0068ed71dda2b4424d8c55000e31a4563888919e22b3c72d832d1c8e028c6fc80131592336c0018b071ad600ec4368731010a0a4c272809d1136281436982090db201c45c089a5068e2cd41f386fd0fbe03cc7388e73137a1e945b3891b06fe143c30c802f16ae2eac69f403b8da6082436c85ed00e21c645c086f9143e01cc7388e73137a1bf448d82588027002c568800d08ca319a006cc550da6001c563888918d2082436c801319b601c4564800b159e028c6fc832d1c8e00347068ad119e23a1c59a899507ce16c401d8d6b17022b645d68065140a03cc5b3880507ae31d43cb8c7b1cb61f7a032c007158e002c567832d1c8e0f9c0518df9001a383462a86d3111231a410486d90026336c0388ad1132a2cd42d8803b1ad62e0456c8bad0bda1c643908ac9142e25445658e870bd617bc7768e5b00e6131c05480490cb626940338831135217940bb81e50f52160c42a837d0b0e39942328b67100a015655e81e71a7e0c0c2e788331259012666d8df91c1a33c4565829d100a2d9c08d8e650e5a161c5a08e71137a075201dcac90d4a2b2c42082b3058e0adc5838035104a1934304896f03da07740b880970395004e0038ac700162b445658557159e1a944a88187007a00ec0068e0d07ce028c6fc8c550da6222463482090db217b467883b50ffa019438c8721065a391c74385eb0bde2cd477685b1030a0b7c72d8049159606142d881870d4a155c2f585ef132a210416482b70c9a275409583c301161014009820103fa109403c826900a901266b58b8115b22eb403f87df140a0da405480490b0e196c7328b67100a0f5c55e8cdd16b634fc1818c7108f220cc1148201036a0e1c045825b084a2a5c21681be80772b2c5638c7b0f4a05e4095803b06121c4c33340499bf2383467883b507ce2b1c4448c6918aa34ac058880516ce399408d85870e5a31ec3d2828d0a3e2bac69f8048806b210436d400d8016001c563895512762b3c61889b9118a00d449f8ac915a2239412b853f098a003201dc9bd10220dfc01d40a9920a1cdc042829309ca0ac404e40a1810a281419c889b013a139204fcf0d018d027678580c681333b8477a40959e262da2042cf1309f5020e789859e81033c4c378407f977e185a03ec71d0c2d01ce26d861680e30a6c31b406596da18da02fc47b1595015e17d8ad2809f04dc569404d88122b42025c10b1595012640d8aca806b07642f28214800f002c003805e801b0d1c60c87f0800f001c0068ad104ee2b2a006c00b15a2001c0268049159e08ec2328347118e269404e85ad1596062c4ca82250e2e23dc0068ad100162654003804d00922b3c11d8acb0e2e23dc1258225118e16b42328a2f068e09f40428ac9134a0274185855700b6062c3b68bef006a1014041876306fe2a9c027403591c60494025803504920b64194892512d22e0c119400d801a16743b1824905b201ca027c77f12d10136024800312da002c0038ad1132a2b2c02d855706162b3c13e80851592285c020800d0c1e07040f1826510ba042439e890b080a020c026809480832b2450b88c712da002c56880090f7e0f6c412876d1882163c33f80890daa227c41d884315be071415c88c30bf61cf4020877903020ab2003c00b00be01f40058049159e2694463809d013202045648831068e)))) (q (q (ReplayFast.packedGroup 6 0xf423980b880cf16bc2328a2f06fe213c5e8405195962b444c280af005d005605480b3158e089403f8a5b0006005423a880700ce2b346178aca802b02a44b680a701662b1c112807f0006009c17085af002a022c2a08b3f0a72259c25085fd140221945d089a101422b3454e828505160dfc028844f089a25ac4e2408b8006111405480a701662b1c112807f161a000c17085af0116228c050821d159a2ff404f83e5116d022e4b6800304162804434808b086d005605480a70006228c20d820b002a2b2203fc003159601fc45e40b3865a2b3a058c1091626236c34f40af8e2e000c451810900661002026c04d159102a656585f308da26ba053c00f0005028e451835311522a3a050ca3d16bd027e2d7800f0116292c54e8b92813b003c52585bc8133100c20e4097914a10d434a409595a625b4031408b85c2128c253833d0fda2e7c0e54089833e06840c3820b159102161c388ba809b005456484430099020e1128ad3044e08640f8805f1599020656885570fd501fe3b6826500ed01f64638ad280f7089c10c81f9159901de170814080e719c40318b10808b0b8402287d680e30dfc45b403d807a0534256406792da2ccc105406395a6017c6004047959a142c6a08d2b046e09cc07f80468017003c17080931232017c00580630172170c3c188c7159d018e007809305c2089c005891900be06e44638ace8017003c170809300be05342df81df049e010c0698065044e0a7c03182230b7e2b2c23f833f15a21fb447185570015018e031800f05c2077c1138acb00be01640ce81f70616295c56386a5159d019605980af049d018e04980b90e9a1fb453d85f713ed01860078002808702dc021405f95062b3a02acdf907ce0304390404f8fda24e40e5404d85c22b2409681488097030c438404984323202023c2431671010e066824e8083088458740158b5e005201ec0bb0af500d609a816b006900ee20d88b6800b287c5d68004806f14e45f5403582622b72007c00f159500ce201833d0ae5001643687df140a2b44776849b000900be1fc893b0a7500ae4fc8a42804f112c29e85eb032100960ab8956802726ac17a400d830e0092005c05903e5001644d869d01060274103400395a2002c0018477000a13da003c34d0271000e001800500162b341188ad108ca2b2c2e78bab1526101447180e080072b3c005800d000600140038ac700262b2c568855712da19a446389510b16161456681650b9e0c0c030892503ae2a4436a827f0c4e0d8444f810912822a340d0818700a61cfc0448c1f12162b240f78a7d0ac5004e005856f0b0a2b440028acd0b9e01345658ad10aae001c5638931118e2544005858b0b0a001456681650b9e0c0c030892503ae18b41bf88a3088e00ac3c0400d959e2b2c5688557001616b45688465000a2b3456581650b9e08c4181806104fe09f40064003959e0014566850b18aa001c6348ac711122b2c6a08cf1076a00d4695804b1542004c005832d1c8e1b4c10486d911b22f0c0518df90dfa1bdc10f8ad102ca173c181827f051617ac17f85ef017e3a1c03080030bda0d6437f8eed0aae080c4198e5b00fe009c08c825711ca061c02f40279bf233c45658e0d100a2d9c0798e65140a0da40548587023639c425a872d03aa2f9c3124013800a000c0058acb159a2b441818833043e173c25f8405009d000e5678003001616140038ac71262231c4a88005159a087c5688acb02ca173c18180610bde17ac49281d704fe0a6445184470aae0d8401587808007001c56388c712a225a400585b115a200145668acb060620cc10185570b9e087c0ac816504fe01840018007158e09f4548832d001a16343ad805f03c6022c0d08187135203e407d8ac90e7a014c50b8046801b2b2c1818ad102ca20ac1b08405014d001600580050be62b44565819f02dd0016006800b159e231c0038ac7148616b413e83e7113e228c4988df9065a391c70681d7088e254401b8e8718aa1b4c4448c6904121b642f68eed15a22b2c67883b500260034567827d15a22b2c2ab800b118e2a0c0038ac7148628f44ca889f044a228c0eb893512a20cb4352803712da022401181c3104e0d4c191887b06da00142bf858d080a29fc01784e11536238c0b48161136a1ab41c3802703560f6448e843b06fd00160068acf118e001c5638951001600dc0eb827d065a290c4518225150628f42d68acb0476209c1a980231cb634ac49a89410d4a010c4b6808919e22b444ca83e7126237e47238e0d088e3a1c4448c691dda31540028acb0aae15840c3803d06fe2bdc03183d8800b2b2466d80411ad602c401d8065100a28145b383691cca1cc40248905006611941838b29098a001469f8435101e28fc133400599b62b246958cf1159637e47068c69158e3bb453f802f1a7e0014423872d081a046c3768905006601dc4db40139dae000c1a3849b08ca196c36e863f1cb6008c4138d6b06a6124453f87211a7e29c401a8b81157a2b64402801300fa2d9c43680f31cca1cc4502889b013a020419c80951e0e1fec2c3811b1ce226f439684350bba203c5ab853f19b501262c3811b1ce226f4396843518ad00de0068007158e002c2bc85850ade162456781d704fa0cb45218935114628f444f803715962b442ab88c712a22a0c352896d0112008c0e1882706a6) (q (ReplayFast.packedGroup 6 0x98c138400d85c20102000c02b0096007c5648025142e28043b7876900022b2c567808d01060032012c88f0003000c04982e1008200ac001804500c2007c02c8083018a0b842228ac90b6e106c000833b114e011c025802500aa1c52023c04715990166015807d159d0116015804500fa2b3a022c01f1592285c02282650056012c565808918c22c9c00182e1088a024c02a8acd00b200e40768a6102ca2b4202cc083159600ac04488a300c2000c170804680ab227c01280d0808f024c2df898909422272022cacf008a000c1708acb005601ec0238acf1596011403d802b00fa000c61e81f900ee028456389511249011e566830300320b52022cacb0056011405d8ace808b000c1708789159a012c039401b8006007400d403d88a225444a5400d911e007c564800d049a2b1a015c003159609e404982e100820e1c507401f959e007c447822a804b05cc0b680f2803f01a4001401b9596006c00c8ad108ca30ca00dc019014e0b8410f8b0280332b2c01e800f19b63a1c0128e0d003e000c00c805d00b62bf402c8053158e31a4567807d103a254405983a11bf2015404f8445065e0f9c1708acd008e0c0c56c801b0cb21d4472d8ed7000a1374475806d1819006e5668ad102ca0f9c03e8003012616fc00d81b90fce021406380750bbe034c4fb80e30131006e00180931c8e2b6476b8c5d1cb6001410c841080332b3c086802b004a01f400d8acd15a2155c031803f08fe116442b85c31872017c0018a2f003202545688557000611444908951008a013204ac9250e9226a4451809b0d46239c1a38677114e229421d80f480332b4461c806308fe003c51782e11256249c1d0845111462b1c3408019095e0c2c194895912ee02b43ce402b888a000a00dc21900fa000c00780250036114456a85f112560b842238ad10aae0254049865c803700945688557001e000c17080450056006c00c88a3017e013204ac289050e0dfc42780f4808b0d341ef83d4805716fc5fe401f8006003c00f8acf00fa00ac1138459013e2b342a883730efe1d741bf402b959e01f400f800f01d6024c2a882e10b7e2b44015810d159d00ae22280f9187a06e456685d50606059410c80850172031c01c85a10a2e011200fc00f159e01f400f80bf00562544059889f0912027c56682e10ef60864330401f959e025403e8021003e018c4fc804c812b28e4566403d800600f4113806105e502165688341069a029203ac44504c2074c2ef8c5b0676107a01ec03d010a000a01ec003159601d4566805f00c602543368ad108fe170c29f814f09560cf438b803d10f90216030814f103101d603e8ace804b2b3c44c8074801b2c940064017804a000a008c011002e021207dc2e1001e1d32039c05f00e500ce019800281ab0354001404f801e013a063c05f018d03e635d800281e7017c302407b966a01ea068c05f01a1011610c804481e3173c4fd400b8006002c5694041801e0102074c00f139d038600789d281bb003c43240d9801e292a06acad1013a13aa007c00f000501360268ad28113022456940d185c62b4a02fc05f15a501b60368ad2805700ac569402380462b4a066c27d15a503265218ad2818f2c5456940bf94862b4a05ec54315a502ee4638ad2816f14a456940b395222b4a057ca4315a502a651a8ad2814328f4569409f92262b4a04cc63315a502362408ad2801300242cd408b93062b4a03ac31b15a5014645f8ad2809725b4569403f930a2b4a01ec003001e088c602403b8b7e23b2006c003001a01da014c0b91781005605c8c528013029c001801501260024170874d008200a40bd80a7002a0024054800305c21d340498041005208941798393159100a600182e1044a024c5078445068e02642c48387114a16dc16680310052284c0764009801200fc0018015141e234448b4009807e029c0548003002a16bc5078445068e100c2c68591080a2b3c45282f314862b245638c41007a000c222809305c200243278041009e174407e803a807f029c0018015012616bc451888f141e11141a382250806101445282e10e9a193c038804e802b00545654033821e04444ab40158096000c0538acf002a00cc2a080b304f200fc026805108ca2b42028c021003a184c568404d958e030c1cc852909a9012e00180a7159e00540268033143615040598ac701860b8411285af11460874565827900b600fc1cc85030f3a074c1bf8039088a1e0201fc2e1044a16bc0454033814e02cc56382250006030c17085af0066105c3ce810706162b2a019c0a9014e02cc563822500fe014450088a318c217f40018acf002a0134122808d007e02a400180a701662b1c112807f159e005402885fd1402228c63080c305c216bc579839101462a3c01985af000600f42c2804a80672b44019834d0bce03541e88acb00062b1c0618717061630546158074811b019c568404b91162b2a01fc0a9014e16bc2aa822501662b1c03f8acf00060054026805118c22804451889f13de122c01f893d05c2030c025839112561dfc565404b882e1e7408383090cfd00fe05480a701662b1c112807f00a2280444f8acf0006030c17085af013e292c04684171342012c566891f0bae054401f8a351515027e05480a701662b1c112807f00a228044518c610bfa000c5678015009a09140338ad08117) (ReplayFast.packedGroup 5 0xb600181a30059014e0488a548033001c00c404d800e013201fc007007d01460038054809f001c068404b800e017a017c007005e2b4a011c00700450126003830115a5011e00380cc808b001c02b4041800e02f201dc007148900d600380ae8067001c3364031800e237a015c0070151009e00380a0804b001c426401f800e19b200dc00717ad0046003807c801b001c028400b800e19c2004c66f000f2b2c003835f0001001e0018009158e2b2c5e2800715a100261968ace800f0894053801f0006030c23285af0012009400d802705c218845678001012611141a38995001a2e9c003800b007200c41c3801108560e941c5833300ce155c56540078066044c08a83990a72001c56e401f959e00041968ac6801308942f785cb0011006e015822500060b8400d888f1146029c2d7801f004a04fc014825080570004567832d158d00a607380e50f01009601385af052e03744b980e0803f0c3c2f785cb066d005e2ab81a7002d006e0008acf116a2cea00bc71710f900461a38445012616c430a8387099e1ef4047400b81261114076400591c601da000c003014e024c2df802b088a0d1c452800100221d8c002822505c20034327804f083601c2002c00101f6000a000c0a7000600040058acd04321d72000c0010006283c4d88005044e19c402f82191599001600b80a7000600ac1a38445000a229c01b8001114a16fc04982e101d2193c014813b06fe116c3e686c1086a14f40118acd152e0be4067802b000611143e68541003e2b241a388a501de0b8402489670bfa0f7400d81670e71005e053800300560d1c2228005000222942df8093158e0b84061807f0c9e00541bf87cd01de15044b385fd151d00164518acf015e2b1c00180930b7e00ac5078445068e00044518375168a0dc4170800d0b6e013c03f806b140215041d38acb158e016c00180db0a0500060018acf141e024c0068acb0002228c20d80c9018a01ac05b8aaa8003000423f80a70b7e00ac5688a2f000611141a388a505c20014327801706fe2b2c2ab802500be022c5678a0f1362024c453877f005210d404b80230a3a2b1c3518bd1014622b4424402580060b84000847f014e16fc0158ad1145e2b3c2228347114a024c566821901b2077c12a8017093214e429e8acb050a03645688347088a0c0c0408165004a074c13888a700a600d445180af12b1001600c800108fe007c05385bf00562b445178e870006024c0068d6b1cb62b3c6fc80c107ce0d1c2228cdb11f634ac1398ed71c8e088c10c841b1a7e229c3d2803b0de62e0437c8005019a0f1201dcd55116608f401d402b821a2b3a012cad102ca))) (q (q (ReplayFast.packedGroup 4 0x5401f8acf004600d400380b115a500560028ac700aa2b340288035159d002e0028ac7001600d4567400b80aa2b344fc8050800b000c00a8055001e0b84566804b000a00040498ad10b7e02e40328043044e020c020802500162a944fc89f111de14444914005802a005c566803b00aa2b4400e8227000a170c0178030800b000c00782e1003202e4517808708ce2b2c0028002803b0054566803b15a213d40a680550096007c00585c308fe12b200bcacd0076053402a804b004e0144568801f08fe13d42e184ac802b0124565805b002a015400e837f002e24ec493401780060154566804f15a2078c00b401d80062b2c00a8055159a0084567832d0056013c026401580060054000801901860154170808305a20c2c56540158006003c02b8033073e0e3c1cd802d088a024c00080c305c22b342df8a0f159e0c6445280150002007456840158732174400a8053038e10bc03c87ed0046037c023800301862a3c083854f0a8a0bf202bc003088a024c00080c305c2292407685d106820dcc0018445012600042df853301ee0eca016c02d000100ce565800300321114049800101860154566804b033e0c2c1bc80771722089c041804106760ddc01985c315d214cc45280f7126610ec03c8023020d01560088ace803b008400e83430195) (ReplayFast.packedGroup 3 0x2284003889f111e228c0018005159e006c0228009001e086417084450b7e0d1c0ef875d114e0ec4130848f0fd5001e0018445000e01440058009800600141f083df07c60f94007821905c203645fe837f0b8616ec2da800905f217542fc8ad08017001c44788a303c6000c0028ad104320b8400780d9116e1e043c280390fd62ff400985c301e1001e0028003111e228c23f87eb000e00a4002800301b21fac568800f04320b841f283e307c20dfc5fe809d01aa004c0a685bb02ba0d4c1db83bb0baa174c28380d70ab22a640824007800a000c007821905c22bbc01c83e5088a1e02002cacd00aa0014563800b0002)) (q (ReplayFast.packedGroup 2 0x2c006845112a229cc0a9400d8002003400389248017000c0028acf000200240068007007a2492004c003001a030c0048ac712a22b3a004c925000f001c0088ace800f000c002800f0126001c451821905c2223c22285bf03be1d7432e834700de0a1401b88a701562bbc29e849915a22d0c2a980b4800f) (ReplayFast.packedGroup 1 0x600140038019000221fc5638035159d0006001800500322b2c181800f0126086417080010cba00241e5819d159e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080000000000400024000000000000200460a0000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080000000000400024000000000000200460a0000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080000000000400024000000000000200460a0000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 79, 85, 86, 90, 101, 154, 157, 174, 219, 230, 235, 250] 0x4000840080000000000400024000000000000200460a0000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)

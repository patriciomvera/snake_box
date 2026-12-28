import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21642b849) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0xe61ac33863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcad8e240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10716f) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768d1)) (.fork (leaf 0x20220430841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a22c448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb2d5e2ba)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x720dc1a833)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43a869) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19623445883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x109159) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xced96242)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1a23346284d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbfd782ee)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd219c32849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e3346584b)) (.fork (leaf 0xc21742d81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021f43683d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758723e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b21642b819) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3346584d)) (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021c43786d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbdd742e6)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14624c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1a625449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb4d62234)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d239c54869)) (.fork (leaf 0xf21d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe0dba24c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2981b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16224447889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xea19431845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd0d9a244)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1422644b889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12681c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7)) (.fork (leaf 0x16a2744a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xb8d6a236)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469853)) (.fork (leaf 0xde1a433827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xd619431823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d638c5586b)) (.fork (leaf 0xf21d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe3dc024e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21642b819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xd619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x10a16f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbcd722e2)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4688b1)) (.fork (leaf 0x14622c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x12e25449883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11a804)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233464851)) (.fork (leaf 0xea1b432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e434859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba15422815) (leaf 0x123816)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a3144684d)) (.fork (leaf 0x1021842f85d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x19222424809)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c69857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19231c62889)) (.fork (leaf 0xba16c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122814)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x5)) (.fork (leaf 0x16a2644a893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124818)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc7d8830e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe35bf24e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61cc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcdd94242)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2644b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x18628c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b124a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742d855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16626c49883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738af)) (.fork (leaf 0x104a07) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd55a3246)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4e89b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12781e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0xb614c2581b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c66851)) (.fork (leaf 0xea1b434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd1d9c244)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da374668c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x11e23445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d81d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb9d6c236)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c31847) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de39c6786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc9d8c240)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe45c124e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de39c678c7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcb58f240)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x108a0f) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340580a012223846010) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1b432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd2d9e33a)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3346284d)) (.fork (leaf 0x10aa13) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15222414809)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d21a432829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe1742d81b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcf597242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe17c2d857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6334658c3)) (.fork (leaf 0xba16c2a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b414))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f42e83d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63bc758ab)) (.fork (leaf 0xea1cc32835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758730c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe2dbe37a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcd593242)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x10e195) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021c437869) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625c49883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd4da2246)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe0dba372)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2581b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224447889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xca18c22825) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee19c2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd159b244)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23344684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x87)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1a233c668cb)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374668cb)) (.fork (leaf 0x10815d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x72064)) (.fork (leaf 0x1aa2744a815) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10c16f) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbd5732e4)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4561234)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0xda19422825) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e434839) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102169) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0xba16c2581b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678cd)) (.fork (leaf 0xda19431845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122894)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1be17c2d857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d63346584b)) (.fork (leaf 0xba16c2a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x85)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d639c71863)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xde1a433863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x124898)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe35bf37c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x104159) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1a432863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1dc39857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xce595242)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da344668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c436831) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1cc32863)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f63d4798e3)) (.fork (leaf 0x10ea1b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742d84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1a62cc49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021f43a85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4246)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d81b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x15229c52889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe25bd24e)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16228448889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb255d2b8)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432845) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x106a0b) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c336)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21e434865) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10116f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c31827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x20220438861) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd95ab248)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xe619431823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba354668c5)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe45c1380)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f42fa87630e690d3e0c5878d0dc21b6a1a6ca3f0dd61d421a5c18b0dc21c1c36d434983a2099a1a3c3f707e6060a1a2c9bb137a0d0e0cf8a3e8683222c581888e867f24e449d81808677226c44a81848673290c41e89ab110d0cae478832a866f0e541cb817e86630bcc468832b91ea0612192c6eb12761b6a183ca3f0eb62bbc3aa42ff95561e8217ec5970ab50bee45688b103010be61c9839102fd0bde5208231152a08b217ac88d14850bce52288cd02e22342178c38106fa05fa177c30d04810bb61c3838502fd0bae1b0836303050b9677a8f0483e707cc69c42d783e634da160c1f31a690af60f98d32857707cc69841a98352313215cc1a918950ade0d48c48856b06a462342b3835231120d8c1b1187d0ac60d88c3c855f06c461d42ad836230e2155c1b1186d070e0e18c208553070c60f42a783863072152c1c318350a8e0e18c18850f002c6084285839a2efa141c1cd17790a060e68bba84ff07345dc427d81d62e720e3c1c7171909ee0e38b8a839307245bf41cf83922df20d7cb6f039e06bc5b04279839e2d7213bca3b0ca509c651b8648816728e4059404b946a012a137ca1d04db20444a642539172115420f42418866108211fc38d02fd08a63748758844b290c290822385d20d4a110c75f0dc61cca104c6bf0d822952100cd4b1a9a07de40982eb148507ce69680011a5d07c645388a914a907be0cd8a3e826728e40988132839724f449f8180838b2e545cb80978c8e025c52240b1816229020e1cc150316305a0d8cc33186a04c63768a3f026229020d6cc4f18a206ae0b48a3d0e0628fa0d4cc41031e310a07ccc0318022a145ec40ef81f22fb2005c00b17fa2fb40d3800b038207345fe80ef175e2efc5e8800b039a03ac5fe80ef17fe2f945f38bd9179a2ef40f78bac834f2f0c5418bc481df2fb45d28a77174d002e0f880ef039a2f040e08bb303962e8c0e38b93035606a40d681b10386069c0058f031e022c8a005c00b1661069e0d38b3e8387070c5a441b183622d5a0d6c1ad16cd06a60d48b76835707145c240ef839a070407581c703922f545eb8bc5177e2ebc5d88ba7173e2e345bf81f3035e06ac5af8b6116b62d3c0778b4c83e72dbc34c8b6a83e307340e080eb17d22fac5ec81ed17a22efc5d881ef973a2e545388b9683db2f645e18a7d1789073e0e78b4b030e2d320e7c1ab169d07365da818d176d070607581cb174103ae0e681cf038206bc0d58b7116e62dac5af8b6116b62d3c0758b4c839f07245c041cd838e2e3a0e5c1cb039207145c141cb838e2e420e4cb7900062dea0e3cb8703122e220e2c1a903822dd20d4c1ad03522d920d6c1b1035a2d520d8c1c303622d1a0e1c1c3038a3c0477f8b20838b002c59741c3834e2cf20e0c1a9035e2d8a0d4c1ad03522d4a0d6c1b1035a2d120d8c1b103823bfc77e8b1e8383002c59641b1834e2cea0d7c1a903562d420d4c1ad03522d0a0d6c1ad035e3bf477d8b1c835f002c59541ad834e2ce20d5c1a9168206ac0d68ef91dee2c620d6c00b164d06ae0d38b34835306a40d58efb1df22c6a0d5c00b165106a659b81a794722cca005ca35164900260048ad7001506760048ad5001506560048ad30015064e0048ad1001506460048ac90015001e0048aad001500160028a65000d063e0028a63000d06360028a61000d000e0028a5f000d00060008a5d0005062e0008a5b000506260008a590005061e0008a570005061651d8a3714a1060e51c8a35149d060651b8a3b149905fe51a8a39149505f6510800a82f727140054179904e001a0bbc825000d05d6411800682e720840034171903e001a0afc81d000d057640d800682b720640034159902e001a0abc815000d055637c800682a71bdc00341518dea001a0a7c6f3000d0536378800682971bbc00341478db2000a0a2c6d70005050e36a800282831b4c001413f8da2000a09ec6cf000504ee33280068273198c00341378cc2001a092c65f000d047632e80068233196c00341178cb2001a089c657000d04463178002821718b400141098c56000a083c6270005041631280028207188400341018c36001a079c5e3000503be2ef800281d7177400140e3800e176c00240d7800e176400240d5800e175c00240c9800e175400240c5800e174c00240c3800e174400240c18006173400040bf8006172c00040bd8006172400040bb8006171c00040b98006171400040b78006170c00040a38b760022050c5b30011027e2d88008813b169c004409b8a9e002204cc469001102462338008810f0bec002408585ee0012040c2f5000901fe177800480fb0bb4002407b8576000203cc2b9000101de15b800080eb0acc0004073855e0022038c2a9001101be0a2800480db04fc002406b827a0012034c13b0009019e09c800480ab042c0004051820e0002027c0c5000901360618004809303040024047817e0012022c0bd0009010e05c8004808302dc002403f80f2001201ec075000900de0398004806301bc002402f80da0012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ae4497421f947e04bc14781a4843b1f2414783cc801f00ac007803d004a08741ad8027079e107a10ec21d004e00ec10f800f147a00e4001802b030e26641ed8385070e2912284c3790ac10e1623d8a3d0c8218ec1c287fd0a1206140c0875f0df61cc2284c47b0c8218ec1c287fd03021b740c2438788462b0420f421d804e00ac0148035007628f4007838707b6142410e8a408a1f1c044c4450d9b8637621f2c701136a20b424b421d843a0f9412f450b9c72064471d44579d9e115a284c027005600d401d8a3d001e0f6c22144e78abe15cc523421f843e2924007802b004e0e2c20f44b78716107a227c4750ab90a6e51e87c908f60e143fe86410c7612da10fc1870006009c012802b005200d401d8037007a00e40078a3f147a087c14d838709ce28fc14d8a3d068a0f2422784dc89cf0d6c1e7841e843f009c012802b005200ec01b803d0072003c51e84e713320f6c0c3841f06ea29141c284d9043e2902273c35b079e107a26ec999126213fa227ca3f05360d0c28d852709520694549834502620f6c51e87c903ea049434b86930746201c0c284dd07b607d434b8705089e29141ba841e89bb26640a844d98f9219b4517870b08ca1f0225bc181030a1c140a8421f947e0a3c0d2821f04b9121e3208487148912d61ba8a44889f07d435b850b0c76113c1c28180891b290c2948356890f0dd420f4481917e107a234c13507ae254a230c4691db1115e2348ed6889f267c4ce89170c7607d419f86b9089e144a226c4b514891046495846114850d3e37d86eb069d03ee50c8a1514a9003e0078029004e03ec3f187ed079103ee00780b101f6139c2288a4287b3113427387ed0791006600c86aa87af05cc0bb886a87930984551825c83eb1f243368680826b055c0ac886a8267113427387ed1482074412e401995be1ab2007c457004e009401480370792003c0998135147a266451f882d00320a3c520413588a2290a099ca4907b2077c2b0855b159e291a05aca3d0f921432059c2d1148d00660d28343136e24c44c68a2f04ba087c520400f87920f642878a49001e12042ad8aa50ac9003e001803903ea0f041e4850f149200ec012802b007a0f5c51f84d9004e135c0148a3d133211ec28a84dd07b214240c280fb016200dc00d8017001e003425b851d08220a3c14d846702a602cc23180b5090e006409a8133034214b42468952896f000c01c81f507820f242878a4900760094015803d07ae28fc26c802709ae00a451e899908f6145426e83d90a12061407d80b1006e006c00b8187001e00340d283450a2e12da28eca3d0f921fa4233815308c6121c2468953110a21f443744b7883212da28bc131149228f43e4815302a21c142468953101a060431d8a45148215dc10f8560891b2924246855b154a1592284ca490c8229142bb85090ac914563ff87fd148e29142b883b28a1f143c51f828f1481144e3e4866d0a161a0409286b70d72061452a8807142a25844ab4511867620b4437450f804a00ac01e83d7147e13641e48037005200d4013803b01f6137405880390036005c007800d034a0d0c291852d0a1e135c51e87c90cda1a040928999147a1f2409884d7000611ec283850d0309143e12e821f096f12dc059450d8e160542285ca2b14321f9c519444f8a162954227896312a9142e280894d12c6286452a450988ea291a0a8ca3d0e5e0544396415382a628f2283c80702e614064a78b1512a505c609b817089ff1c2c517898a82e305c40c2446788ce28f227ac4511485139e495860f08c51396334863089bb0f2451e8035007600a4015802709aa135c1ee87db04be098410e8a4082a705540a9872a89b3290c294835889af247c21044d58886247c21044c1874a110c20883dc897f15dc25ec1d70ac105c60b8817510d512e62bb8560896f04cc05a8543026912d61da8ab1076d05c609b8170896328f43af86dd0e6912a651f85290685125e4c48b17130d12563b0876514a912466e88d7d1b7e364c6d4448f9cfa135473f448b9d861614762448790f221fc437448583ae159a23dc86d160e21aa235c8ff14a911a676981951da9119e0a5814d0e551136307844c88cb1e4c3c88180889f28544a0840d14aa26743bb89c683eb07d42288a42882b22f420a43ad945228ca0fac3ad125602c451e8035007600a4015802703ea183c226844f0fda118a0fac035147a00ec014802b004e28fc0fa828f1481118e3528ae90d4d113e04b82610fb60f7448f83c9084111363f1866d0d4907d604b81f50882110e3e4866d0cfd110648f84279586108220dc93104dd10660f5825c87f71c044c7413d827a1cb21c3c3db07f61f241c34415917606020d2c1a5147d10463ed81df04bd103e3a88af10ea5103644b889914a90fee13083e58fb60f7633f8ae90cf90f6e48f842283eb09740fa8260879b1f6c1a443bb947a1cb4578872a875b02bc52043a9942e286c52a43a5922e247c522837f084105c60b881848747290c4448b07110d0e861ba842686630cc4522439f94860d6c55a835686b70d6c521439b832a16a21ccc45b1485047e08f8a46872b11d423d826f14910e4e51e87c90e160dba1c3c4230cda247c33f438590560dc63fd886c86df28f42fb89990e590c26184830302fd0d86521818506762014447435f947e04bc29181ee86a3) (ReplayFast.packedGroup 6 0x17bc43643598e0e1c340c04295852a2902143ca3f135a0d32141c11f091509f620588f7148907b63078611039b0d6452141c38e361c740c041c1830e17920d8c7170e2206020d4c3e11bb903be1fa83f114a503ae6cf83731b41002e2cf85a1035206c40e38c3103860a0c13e800b01d607040e68c111802304c5e181ed01de2f14601867b172d03be5ce8bb101de2f14601868b174d03be5df8bad177a2f4c5f280ef17f109f613e8bcd050e03e45f04283850e03e41418be517f6002c60945a1835a316a2cfcc6d18b90aa60d68c58838f0aa42cf828117f6071c1418be68b3f303c1408bf517da30346018a8718010a060e38be317c207b40e4c1af1791071e0d7827d179d06be140859f0b42071c0e48591035d16860e28b9a8b3f15f45d545918b222da43098b6a8b23290c2c88b6b0c222da22c8ca3f16d601945b440079a3e001c690458b9ab200146ad45899ace16246b383191ad1162652188311ad1161671584111c5914ee74c899b1d35068652381a11d8a14ec76141a1834229222c0cee5033a3b9a142ceed00123bba141c27d17a60a142be81c1175d09f61418581038a09f22c0c57d175915fe1138a408afb2e940588ba68af3300460186cd0d8e06120cfcd991b5a36bc6cf8da11b262af46c4419b811a020a033ca3f0336019c0cf4575831a060a2b7c2dd06260afa2b6c6e90ead15ae3fe88748ad3000418582c7057d15964c58b0b130915864b3895689b739f426d8e7e8abf19ac2f485e48aaf22dc31d86308aa71a3c3414551822e153e334866b030115361a681808a9729142a58b0f11a5047608e813b0d4d152e4658a44829b28fc243814d0ea91526520859b0a82151e52080690a8b029c0c145419482049c26a453f9be237cc28a890d148914f652489f5161e27f211fc389047d08c61188a408a7715d4523439f8ac2292202cca4305d6060c02c839e8a73292450e893113e914d63978a3c80bf290c22f805f06a5045e35481170a671ad40c2452f81c2116c211452d83a607540bf451f825a089a28ec1d50105145e41c883b0301134e26884d30305141e45288ab0309045e35481170d4913764668a4489b315c423a856689ab08dc1174069844e08b403484b18472060a246c909121e0612245c20d14de0842243c751147d12162cb8484888318ec33f43db8efe1dec52a407f947e290c246852909520d4c0cd807f070b019c0c14143828606021abcecb0b3a3b320d0cec31d8a122c5068a44828728f437d86eb0d0212c4359821f0285050648088fd030900f63f184d8805720cc49e89848053160c1d8402795220682007c0270056003c0148a490716107a01dc641070e291201cc9351266060201bc33b10dd00a60148a40806b0d5c5214029806e009c012800f005600a401d8a3d007a04cc1c28a4306b60e7c1ab89bf03ee00d437485011332054a01aca3d133200ac007803d004a00dc1c2835b073e07dc5218357137e00d401d802700720f6c0148a3d0266000c0c383bb090e06140a085070052009c0128035007600ac0018039001e00dc1c28a43007a0e7c1ab8187147a04cc1ed83bb06b607dc4df8487030a0f5c0a085191262255c26a87010e5e1d8426e819d144a28c450384408a23322c650423d99ae08f466c450787ae28f438089310e5e262c4ab87610eca289426eca151432087c52a8681114219a44378833030113563b288a3138d121e24383dc870b00d401d8027001e00ac01c83db005228f409983dd0006061c4cc8385070e29121ecc6fb069900de51e8999006d087e35b86b901f500de0078039007a00dc01d8035000600a40158025004e061c1ec821f148111061c38a4485371a4434d8684843f28fc51e8133043e119c0a9844107b628fc51e813307ba0a6c1c38a448883290c1ad83570a6e07dc280429b85360a3c1e443d9804e0094007802b006a00e451e80370076000c0148a41147e04cc1ec8a4309ba0a3c1e443d987b60f7423d8387090e29143fe8184879f235452241418dd605044d68468879b041c09f8180868b20444dd83a2801f003c52042d1947a1d7c37d86dd0e610416407810484ef15ec108427189be294a0a1c955129a05740c2413d828604f2007c00f08a2290a10ec6eb1299064e45083ce820b287419f895081fb3ab40c98eae801f009c0148a3d026608740078039007600ac0c38345147a000c07e8a3d133228f4208860f0fc619b422086fd02a22b0c26b851081fb26642088097147a0eec22a8ac309ae0e1423d8a4501fa035437183d9148e0414168858304e20ecc32583c30b9e195413b40fd9586135c07e8510868b28f40148027068a13543ed83a5079913560138035007600ac1ee8ac309ad04ce3e487db074a0f3207ec411022604cc07e83c88883044c09286b08833065452943a5954e097a1a2ca3d006a00ec01580271586135210ec039006a00dc01d8029005600940138187043a147451e8003074a28fc20c8a3f00060a3c51e821f034a0d14098844103ea04944cc847b0a0e02d40c24419851e0f221d2ca4913320e9451f828f1492106414d8a4506fe165c28b451d88a2290a10ec027005200d451e8a3f043a00ec01583dd1586135a28dc28f0831137651f828f147e0d0c254853709b9145e14d8a45097e292228acdf107f237ca289ce7d1cfe259c4b48184879f))) (q (ReplayFast.packedGroup 6 0x328a0c9c191056632320c8c0d1055631e2068c1a1035a3192045c9130322064a041c18901a2022c0f48082854722f431c81890f1e194427240538a86014a0d7c1af0571073e0d78bf1039e160460441a1835e0a8c29d8bf281fb03f40d046a581fa1a92350c6a10d491c0e73d8e8a8df739e474546f99cf63a2237bce791d111bd672a8e688de7395473346f19c2e0b5a377cdef1c091bb66f68e048dcb37bc70146dd9bda380a36dcdc31bb51b666e28dda8daf37146ec46d59b3636c2369cd9d1b611b466ce8db28d9f0adc6c241f399fa07ca366ccff03e51b1e6698ce88d83335467546bf995232f235eccab197d002e0058c9885732fc415141af857206bc5e542b9978e2f7a142cedd05090ac676d828485533b7477042799db63b82067c0cf1901002e067800b1905071e13c8c66819f1af415482b90562033c0e38c2e8d7b09e463546b184f231a2142cedf05091186768846083433b040d046a59d7e06822e2cebd0b891a8e75d85c481fb3a5c07e46a19d2a03f22c8ce930b211a6e74885908afb3a3c2be46999cb2161634a8e4a85af38a416b42c19c4e0b02285ce250a161614719450b8a16390234ac6930d2a387c2c28e2e8d2b142c71e46939c121a466fa868d9bbe1a2e6e5867b9b72199e6d185b39b1a162e1008d76856f352415b42b59a8e0ad2157cd45055d16266a082ac8403001c2c4858b1a7e08046a7458b8b1635722c4c5891ad507ce68781f2854b3434152427f9a1609fa15dcd0704f5001e33282bb000e34142d98d14800f001c691466599de198e66d8661998a197e657865d993e196e64482b398ea0aae0d68c608547301c0e741ad8b0206b415982ab184e301415141ad835a314a2c0cbef0a772f1c5ed41c596b60712172cb5903890a1617282850b023baa142c2851de50b96172853b0b023ba229dc2851de103f607e8eab0a763a8207ec0fd1d6916462c88ea90a763a7a2c8c0fd1d6515f62be8ea70a763a722bec0fd1d610b5e16b85851c6d0b5e2858e4485830b042c28e348583142c72142bd857a161471842bd8a1638fa15bc2b7057a08046ab42bd8b16359215bc5891ae50ad615a82b70402355215bc58b1ac50ad62c48d70855f0abc15a82011aa50ad62c58d60855f16246b742ad855a0abc1008d50855f162c6af42ad8b1235b20f9c1f3055a16cc68e42ad800e34aa152c2d7054a16cc68d42a5800e34a213fc2c104fe16cc68c427f800e349a13dc2bd04f616cc68b427b800e349213cc279056e033c61582ae84f306b462b41cf839e0ad415682a51851073e0d68c54838b09fc2be81c504f6073c13c85908cb3290c19d818510e6055c17a403b80760f722afc3590a2e0604304855e873320dc4168399083d01a60348a408a3b0624054851c821b062c0b18129021916b66f88df30a7e16b22b0c8070ac115b651f875f0ad906760ce8a251461195e21985a48adf00042b745578312155a32ac1870abd13560c480ad010513260c4851c875b290409184d4857f00041638471057d04ae0c5816102560432004c009075911063388440868b0d1452143d987b228fa263c18909c90e5623683948443088451e42279482131c2648226869309cc1a4432583160c920cdc0db031202ac1bd81dd0335194e3408ae50d0d192e12f8a9b04c504f609e8a3c869f24ec1a740c7831a031a324c755147d158e2b18a488ab7156c52446478eae28fa31bc759147d18c639a8a3c87630ec4522462f80021fd2316c195144518ae00288288c53221c521462791a62912312c8cf1489188e00082be8c432344522461f8006188a1a0c341148518764488a428c37222452146199116290a255c4ab148d185e0c5810c875f0ebc52243b3876629121dac3b514890ee61dc8a44876f0edc52246158312020a019c18700650c060028300896712cc52344af895e291a256c4ad148d05260c781488bfb062c36d422b84562902116c22d148108be1178a4086ab0d5452145f98e6228f22f6c72d147917960ce8a3086bb0d74521435386a6290a2f1c9f9149117864fe8a488bbf002451945dd93ea29222e1c9ff149116f64fd8a488abb27dc52442a78aba2922140c1890c61072600485bc834f28f438089990e61033e15380cf1816300435d8c02819f170c1408bed034e0a045f685c3019e07245ef8bc704fe15f40e2827b039e164413c8b5914d22d6a0d3cbd917ba069c0e440cf9786033c5e245db9be205046f9431b86260c6c0bf443f887e108a2ecca3f02c604a40f745d78bee07d22eacc850ece321a2e9c47902fd17460c3882f0c1a17922e7ca3f0ebe08a22e6ca3f060e05343b181848b97240c4858a548b9326b42e3c98b1612260a2c8c59116d90a061408bf48343068476445c583423b1a2e1c28117ed07160e28b988afb15f45d445c19342262a2dfca41015e0a7c2bf45bb81ca07742db4213841e2a3c10945b99d4626bc75243659b3e0d946d045b783120e040cd45b59be223dc6f945b39a260a5468845b199ce330c66545af9b3e22746d045ad920a29522d5c41f14f610a2295c52b137a290a2d4ca4506ea10cc1dc456b867615ac0c241a3834628fa2d3ca09140a29522d2c3750849168e2128ab7083d0166521830508b601622d0ca47059e160c255459f948e0b2c26884ae889722bc52243f5885a112c21443f1906a) (q (ReplayFast.packedGroup 6 0x71417282b319e1064e17281c50325064617281c50321068617281c5034103e617281c501f106b617281c5035a333235fc00b0d7d1af600586bc85730b943e681c505711a862dc86a081fb16e407e46a58b721a922c8c5b90b211a6e2dc869a8deb1f3c37a46f38f9e1bca160c88905810b5e4448e1905ad23a63e78e5091c31f3c7294801923a1792059c80101662912096c12d0c2d237e3e388cc91bb05840b2817e8e2f039c2e941c18cd61c5c0e048db948a060446587fb09b9236633587170ea123560b6816f02fd234e11e8ce4822f0324300811691a313e474648cf88a2107a466c7e30e2a1f023f2c80d0fc918863128aff0c41232e45a88b703010ff61fe808503052316521860f137618a2202ccd7048a33621fec3fd080a294a460ca2f0c9522fe185830f02fd169621b85a4917309cc32544bd9492165c25e48b398061aec60048b1978619bc5e241af948a372428a81ae9157059c147826491531f542f640cb8522032c13145ff838a0b940c885110326175463945e78bfe179c0e048a7947e0a3c451c12f034522866c58a431b5a36bc44fc3651b2622766ba8d7c874310dc1d048919b5236ac1b28d750cc5221e23086a308ae221a447c82b105e06023d3c9990f4d223606c82730c95222e4168988910b0c3421d8427884e108a005c2e518ba221400547cf9c8e24dc72442e59846047c61241c5838a17ec17247cd8f9a1f3c52248899c3a247c70d48879dc60a12442c1c7019d220e29084fa80af03643d4400f80ae003c019487f9b16364a43ec16702d226123fbc7f710f7200c3174825904a255243cc4370855069e38081a685cf188c20782e7148626d431448698d6a17cc3ba886795c61a02432c6b70d7229521e7cae5079d218e04b8645089921760ba815f0c491f0e2288a4308220cec3e1872e90b7148c27d440d933217dc1ee886f0fa6103242cc7d50bee0f7242bc451148626d43dd485393320fea427c16710970a5c1e44847947a17dc4cc835902a120f6164840e906f290c4da860f0c5120a6437815f10d9209e51e87010c61103e16f862287b7103c51f42099252082449183db0c3d20960ae894c90470c54410c4510b5515ae19d856a8f4b36fc6eb8de90f49207e1b58182903b16542b34631947a1d7c371822115ba18c23d7c219041d1a9e27e8a5282730a3c3d74119823204e4353481b8ebe061240cc7610c91205e7428e87091e39ac73848158ff218ba089c12502261a9a409cc85037a321a0e7c5d518e616020d7cdd11bca37ea07cc1af01f2073a3ffcd7d1b251de66428779190d10266f884091be51e763ce8a428ef7290c44d877a82ab28fc374895502aa18da3face5f1ce11fce13c82b08fe315cc2b3479591361e523f7c93d0fc912366f8848d1be51fb64cc89848fd30f3c09b84dc8fcb1fec31747dd862e0c440bf41e783ce07a40bf47d183b607740bf43e593320f923e7cd3b016634f23e6cd3b100234f23ccc4cf0f31178e2de8b170bc51f0e52184110c060d023d2c6ef0d261bc470986f305821e922b5c1850ad61ff456e88728f77290c208860f0c311ede6f48dfe8f630a5c3d7c16704b90b8617086228f5310dc21047a786b226123bdc77b1485069e0d38aed0a691e9637b8e530f361e8e73187a19cea3a123cec8111356187213ec27d03051e6e350869b08c21a8c13c845705611e662668a528f2f0a64529478b884a2ae4210477b8ef62c043c547958bea1dfa3c5ca430c0a26d417a477f933221bc57f88708ef7290c30289b50c310d1630783448eef036421b8424820717d443781030a691dd62f986b50d091aae359864f0d551dce28c84fa8edb245c2fb86450faa19fa3abc7c90ead161e2c38a468eb71acc31f86828a5714ac2948628845b08ac548822c8eb31f143abc6fd0f811d5652282cd07e60ee239cc7930e721cd4232475382da05bc11f45539492165c25f44c78c76154c26347518bd607023a5ca41046e048c39447478e261c3c0c047458be2194a39dca3f134e1d943244269851e09a239cc7090e0a060239ac5ef0381034e239847102fd02261c680d301111cce5208239014e08aa398c6410d661a0a397c1850676201c30e41b98b2e16742ee41b3836606e41a3472d83ce0432395c27301b207441344729948208bc53c8230804f28fc01383428ba711dc2e94727858a188a392c2e30c4512fe25f8a488e430b24311471d8252185a2b2c70b13321592388c47f099315c42b34089815a022426446998cea0a0234ac31d063e05fa349cdff1c0214546f28dc71ba11a4672d8e728d1b396c73642bd9c9a388415e468b9bee382a15cc2b91bcd19ee6e68de68ccf37346f046659b4a36ea003c0071b1d198e6bc8d8e8b1335e46ca427b84f6162215dc2bb0b11198666e8cf08cbf337467b465d835a331a32dccb1198d16ce6588ccc8327064c65040d181a231f22c5cc6318f916160688c768b03318c63b45438a861a6473745438b02150c34a8e4e8b03161472e45438a860af43498e228a8714ec3488e0c8a7713943468df889cb0ae43458de285730ae433d8dce85730ab43338dbc855b08042d98da68403001c2c58d90800f080413d82ad000e350a100c2011af509ee15c827b0cca342215cc2b30cc633ca159c2ab0cc2337a155c1ad0cbe33220d6c1ad0cba32ca0d6c1930cb6) (ReplayFast.packedGroup 6 0x29760fb82dd1189296e09784ca94b3010c30381ee94af08fc0bf86950e4910ae2198375085529464cd8829149f17dc51e4a4d827229023d1c9170bee19fa36bcd7d1b32067c3688dc10dae375436e8de900ca37fc37b89c30f461e6a0cfcd99033d292e33687c70f81280606080bd147e183c50045938ae6164c1c581df0acd28ee2c1820a947332143c08c86946f08f46704a359d06395c3464a179cfa39fc4b48a169467367c6d080eb103d181630287630c91243e1178282846b08d45224613800a0612198c7890c2508ee108820d0fb6025c33f4235921e0cc2034c0a500d108be11d823514a5049e5208237024e08ba3c6c78d0f1e0602518cd9f0a0e3682511c38f0bb9213e51f828f02ce0d7a398c84f15b21cc2364c5f7133221da361c6c30d92144a470cd030fb63402067c8e1019e288463d40cf819e324a510cc85190e31cc54f8c70943736dc1c78db4942f39f43108e7e8a6f14dc4d58a428ce719cc3a84a138216051c0c04a1183ee0b7c31446778cea19dc0c040c79486018c22d835280930c642104045830612c40498041808a012402080c6941f323c2ea8a3c941b0dd422889b2874b28fc14a860f0c9109861d28260940b116c3ee838693670c144d94a01947e06c4243426983a209a24ffc66d0f8109c67038423070e10bc5228dc704e219ec37b8e01138624a473a8e850d4a11843f984570d4616447408e711cbe27f602788fb9bf637f42da8ddd0ccd0fee4da83fa88d723ec23547458e8a061232ac0bb0ca9182e305860906a500d63058609006927ee13980d904bd26ce2198428910b0364442484f8c821acc34241bb81c2213a0dac1b503760d1a32ac3590ca926c666b824319b10ede52283b714e60ee249ec25f14fe0992481ca490ae6158a360c6c11986333a092c681024a19fa47fca3f13760f62474c011002a08fc16e845107c504ae08a812a903b2fb445880f88deb0e2446746f3903a2922104c60304110b5e16b86f4855f0b5c379427f84fe0aba470c0cf19291bd647086f48a17238473242b78a1637dc70842b5856a1f3415b8d8690a70ad46c14771856a3602285c50b11d10b0670a82c08edf03944d845ad8a2a291424687710ede16b229bc9ad0a6e28fa3edc7db14791cbe3978a4280ff240c03f47cf818224f43e746ff935a24c4429431b863605fc2e986fe91bf19b446f483d84e603640b3826890570c441be883c801326cc0044117818a045a3f2c82b0fc92366238883c8fdf20cc3f747bb88a21eea171c47105c61c82207c313081d217641a88d88a3f181c28f45d18bde1742310c4e311fd0f3e23b8377059215ba0f4c621148905d60f480e5071a13520afc15f148a05d41e7885c93f311c41c482e30ad11e1e3c3864d0c6a1a624fbc1e103561ee412e458b8d62162a4d1c9a3148127d650e85c293e3266441449ef81c210924f1ca3d0bee26641dd49d98f1215724e5c5190a4a26e24e3c0e70841271603083528907039c0f3440f8906103a4e1ce13058127063078486937f05944dec061006526e613a826b14a526de2fb886c9363039c0bf49af915e29224d3c9311491236630388d88383181c0e049a5904a06122f1c5e31491268e14882f6903b0a9c30a84c88de312b4259811f133617b2308c1eb1039132623e847f02fd083e264871108fa05fa032c6f10de5010e0328611147d01060208043041d08b66fd804f91d2383c285404d845a2902024c049009e083a022c045009a083a034c021002e2904148806892f71a0c56c868490371d8c40d49798b5e290a418cd9f157a3682345c68b0579158e52482a7158a158a30cc60f0c3109b64d5826c86330c644188a42870736dc1c18db492d728f42fb87db0bd9258e0438182808f082c023821092bb332c67048a9947a17dc454494b81ca1a523d1c8e10f45067e0cf88a080131fac00444b1846e12c24a0c37f0aee159a497c0d911711a9e28186a689b30de42cb84d8925b290c0e68ab300691bfe16e83770e41174637f85d08a3f1bfc32a40db9482166c28f40ab81b602aa138ce7d1cfe136c138492b880e0e6a055c0ab0c2923fe270818312ce23fa494c8e11cc5243e3208184921b04c430b490b87d22acc1f34909859a060a483c95715de2542481ca43147e016c2948035007e12a2201c0030806060a47fc0030309203e407862e845f29041178a75045523f608a84aa91ef26644c748f3937609ba40cca430b5e36a23f0ca3f0fc220623b9c4fd0ee50bf652481eb05f923be48b891f148a0dd4214487986ea036422888788eb302bc1f145338d6614ca036c20b00da083a309c7e30eb1113e5248571089d01960328613148507fe52385050b4107f60ff81fd095523ae17887a88e1319dc38486090e690ebe52283af157e0ec2444c913123a29523e7c0b3111e18ba3d2ca45079e18922dcc5b911121f3c6d78dc11b521e923cdc5b90f35150e44487cf038a1f3417285428de3222437842bd8f9e222415e457d8b7215f2285c8890a151ac617286b085771f3415d42af8f9a0aba15ac7cd05691b3e3e686ce838f0b940e340d1838a0b9406840cf85ca033a100c2e50f9a0714100427b838a1f34172827a800f071417287cd000d197617281c50cb90aae17281c5055513960e287cd05ca1392156c1c505ca1f341568dba8b0b071417285848567)))) (q (q (ReplayFast.packedGroup 6 0x12452289ad104a0514083885d1195041e024815b02ae1e92024c15902ae0dd40248109020e10cc48f841f063221cc2fb8a3c820f0424212404995120122068c59714dd01260848048818f1cf43a088248093031c0ab81d914921e4457e804902161ee452185c9062a23bc17e8110818f22c40f08c9b02ae33b406c80e701c203945448bd917da20740ec88b30d62292475b80d1141e329408481070216290c6c580c7062a23bc0888a470636062c3a640c793ce0e0c7038e8d0b9221740a38701082a317c6ee878d1986395c063411182ae0564439887515ba28f2085c157151207645248109009205644dd88070c1e20940a2888f05ea042c18a88ef10e621d456e8a3c82170f9451e410988a20d8c3078a42820f01240ab89ad10ba20940a282fd10f501264588e0702b236840ad8df31482078464d81570222041c0848db70c4a0dd453e8cad047a1afc024815b02ae0444083862506ea29043c98552809333b466186c703e62a246ba81d90d9e3adc2e188d71b9201246ee880911da10443bb8bd903421ac40678ca71972333c6728cf9054a1dc4369850d021603845f688b3124a03445218d8b141e27ac6cb8ca51d1a36b44ad8dc119ea375413f86e5092229d2085c425083e247c18c887310ea2b7451e404982b6055c08881070c4a2a0c0ae8049135a2a1a024c157022202f40ac81d90b8601243a6896d10ea2b6c43840498222055c0ad81070c4a0dd40ac89ad021610dc06c877700921eea085ce8d0222055c0ec8eb71482056c083862514fa29fc3c98ced047a078464d8cad0d7e330c36381f31aea1b3c06b80c91506395c0ae8db71c0e37cc76685131cd62f6436b8907021605dc5248157135a20940a2874f0e921d3417a8315150a04442e1885712da23bc43a4a85950a279c4f9898e950b1fdc42e81808daf068463886b118f6033c5078ca7194a32e44ad8ccf19ea339413f8cf9150a1b5a46bc15702b6245c46b4a89941a290c4dd8807150f10cc1ba8159141a290c30782f506c60c642144a85854a1dc2541ca4102b6055c08881070c4a29f453f879319da08f40f08c9b195a1afc66186c703e60dd46db8e0702b236846f98ecd01ae03242898e6b120e201c5218d8b08a22a0c0ab81d895073adc2e18a0d0eee35d45ec86cf03421b54358850d019e1b746538cb9199e339467c82a50ee2365c6d68dc11baa37a46ff89c305ae1bdc4f58e8d0f363a1473a8e57125127ae1ba8451141a0c5451b897d13d529fe1ba855294fb055c3c781d9149129ee4948e7490f721ec0c0450f9332143a53cc347076516e638a85c8818f32b452081e11936071c0678ca719721afc11e81591b423b3406b80c90a2639ac36381f3199e339467c82a5056a1b544ad80c719ea196c13f866110a60aec6cb8d7f1b5a16e253bc661057529d60ad8df31d9a035c06485131cd637ac6ff89c305ae1bdc3cd8e851cea395c4944083815a0dec0414a738cce1a2a4f5c87510e62b7451e4961900e0bd21f5c3eb14f20fb20acc15902ee241a4adccad047a32d44ae40c783c2326c06385110baa28f20adc15b02f2241a1b1c41108a2290c4dd8807053f241c0bb861a818f0a7c0638a49034216046388a410322055c1b181f7100e056c521806308be29c44d688250e9217244f387a501c20dd41cc89ea86c706842c08c71021629240c88a4103c225843c8879315fa170c17e838f120e05dc0ab895b062a116c51b88730bee28f214fc191034216046388a4103c226b441281310b2e16fa063c19108aa29040d0858118e20644063890702f2055c1b181a10b0231c40c8830514822924063890702f2055c070829e86c7256c18c83628857045408643639492038414fc42b148a094c3d240c7853e078400281f7100e290c2288063060a031c1ad819906c612c43944a71948614a418a8352946f247c214496181c204e20c8c8b117da22cc0c84231896208c24adc90702ee290c4dd88250e9e0bd23a6c97d05fa04442e1410b920e256c0bc89611492055c4d68825028a1d3c3a4874d0b92279c3d289f31312222c17e831914860424085837508a2107c0708a610d5d27ce4cc8a3c834322c40d0478d935a20940a2878f05fa1e344f386ff14791e363fb885d0f1905ce65b8ccb146d055e0ab8173120d224e3078925112527ae4d6829113ee26244cc8a3c8a13165c28444bf8ee2365a066c0cd08490bf641988350301076652081d914e2241c523817905fa165c0ec8a6e85fb12fc52282fd13e627ac0f487ef0b92041c0d844bf8b2e0de453989eb097d29ce2e48701147929c6520815b03b229cc4f989eb14ea29c43d24a758b921c0451e4a739482076417e8a4694e3136452343e382fe02b41f14a6f88ea0e2c3f847b5959e0e7a17ec59705fa2b3c1c5839e85fb0e2c17e46d988ea240a0d0c8b3034116e66e08d930db216e238dc2950f6a0f222fec71b0bf924264a98b0512a9167e21884228597291c165859f151e12ca3acc59b0eb10c0648483470306134c1804a6b84fe338467a4a6580a215fa2eeca650bb929a60d7804e84ff238413f42bb91c20aea152c8e105491b3647086cc83e723840f9420191c20802003c8e1000d0ab647082ac94cf291450584dc94cb2bec2e142d585aa188a531c93113562632530ca251452219252fc28f04b9017606f805d0065) (q (ReplayFast.packedGroup 6 0x14dc0f0826504be27ec14a80e501ce1cc40a288b7116a2c3c4f089ed06b21fdc024852114ae20545214145950a24c40a28a3d02861f240f084f30fb609942b08a3f0e0214dc4bb897d0d9225dc51e81430f92078427987db04ca097c07387d513f603942778a410ba2291a364c7451485051651e8a8502861f240f084f30fb6099412f89fb0e62158451f8701052a13bc29b8145147a050c3e481e109e61f6c132825f01ce1f544fd80e509de29042e88a46828b290c307864907b61c8c40d8131131e274c4ee8a470d92051240ac18b0abd012651f80490b991fde1478a408d9317a446b45d18ba2025c10982170bd218da2e8c537147a2a140a187c903c213cc3ed82650e62158451f8701052a13bc27884eb110617343ec897b0d7217444e682ff02ae056c08a831b0c4d174627984ef09e213ac4418a3f0e02078429b804905e6285450c831b092a04542e8463791c21dba2f4c1150c2d174648686368ac30a3c520451f8522038412e414393ce2a140a18a3d0ac21c04279851f145e25f44b689fb10121cc4543833b030a1ff4364451f950a050c51e85610e0213cc29b85d1119a27ec28f45d1950a050c51e85610e0213cc29b85e913f61e4c2e881cb0e8917a60a18a3d0ac21c0454285370a3f17443a287a30c76072a0a1c561150a28f438084ef09d613c42798537148614a4441893113b6050c1c788b7116a2c3c2b78823119e1dbc0c58a41030217a428f86070ca625f44b7856d0fc21ae4299819d148e14d40688765048a087c024414393b62a1427984ef09e213ac5218883126228f42b087010a6e20544fd87310be2216c4be8a2512da147c2fb8a870f4614d40c2863b0eca1fdc0a14a8388ca23324edc1d11481216e51e84f3102a27ec54285610e0213bc2758931148217dc4cc885d06de1bfc3d185350ca6291c08f88330ec21d9435c80d105fe0f3412245f18be21ad432948158ac22a1451e8a2f119a1e4c3c8880385fa1bfa3f9c803102915864f38a850fe622dc51e88b506b213ac2778a3f021614a452184f109e6216c49885370ac22a143f988b7147a22d41ac8a3f0a52290c4988537145e1d122b0c5610a52290c498853713b61d124f3c1d114811fce27584ef147e042c2948a4309e213cc42d8a85126228f429b87f3147a1c2c5428a2f148e13ac2778931148203444f38a3f150a28f43858a2f0a52290c49885370f261e4428b8999131d279e2ae82ff023e0dba3f9ca8b0fe6158247bca8903011d1641688f68ac3158454387448fe72a2c51e8a8309e627ec54285291486291c4988537148220b44cc87f30fca0dbc54387a301a2263c19d8745079a27244f34a8b89e627ec5428529148624c451e87e515161e8a3a2c5330e892a2e31d83589513061c2af474593f62a0c3a24a87947a17dc4cc81508217042c52345cd8b9e28fc0c286010b9914ee743853a8f6303843d84a859492077c2778903148d2a0e4978730950314cc3294a7f8dd225a44844809947a1d8c2f885348c5720244b3862a94fb247c2104a758c761a12537c91f0845249e2c8874c9157039c3e845c583a222aa22bc0fd0b8a115a448cd8b148635fc6c988908bbf249c2ef44039be237cc204840309191abe30b8217042105760ae88a48487335c1218cd8822f14cc08b860115ce1aba51ac5330d05286e0c68184941f25dc4be855c93d70dd417749e7948624c4403855d12fa2292483c23f083d233e1c788ce91c308fc2b748d781ce03942778a56903b20740c242e7924a0b9a469c8870cc91a8e73a86a29163257c4b28a54914b290c17a8ae10c391fce30487508f9b14546e346a39cc2124440b853b8b221a94351845788c2115c3f944919cd639c451a43578d46115a17fc58709550b961c58822857b0bfc0844007892222c45ec8bed1166001a138c35704e1071650d88b10922238415e87cd038a0b9429d8e0a8bff124445885fe8f370d5c3cd4543892222c450d88e10a85199650d86648db7286c36d450d9436143213dc491116209ea443c8b10922001a32ec8b109221972155c8b109220aaa272ca1b092222c447084e48b0b22c42c242b3916212441594193916212440c940f9916203e2288c4910a2106b624888b103591afe24886be801712440058ca9197d0ae650d84911162238415c446186ae118222bc35708ad21ee50d8dbe90eb124465348718922329242bca1b1b8120de2c385730ab9207652188070e5e2b8417a47bb9486249430486288f7320444ab47b58a661a223c6c421150210a23bbc45b01c2107a3a7c925106d0cde0908616855b0cdc15342018922286c45882010cca1af4156474d86ae1a944434749847a33023a0c491116231740c945c992621722324ca3f0c1e26d4324465f8cbe09fa243c131090d1cf608a8a3a88bb11740e446d7948204bc39446bd9b1220c46c5435786ae2902312c491194e1af22d8ccd10b61156e19d85071486148418a82e908a20d7227fca49145e24c42f041b5933213fa0d9c1b3036a03ba259c68315b61a1a122ca490bc2179407d4243848a090c0c144af83be240a248cc9b03c23272227ca411986333c4694383949215c41bf82a686c729241c5859702210766524837f089d051e6cf88a51b4105160248a4902ae0762088ca490f6a156a085c4b3151e12ba084c1310e51041e25882128093) (ReplayFast.packedGroup 6 0x314064472f94860cec3978603068129be6fd82c094af1dbc28d4a51835e0b02509c8531b2d25de4bb8a3090f7190443d47b98aee0de4242476b9b16290c6bf86cd1b2635d41b288148973077c25c42b1943a1ee213cc279056112e61bc84b88ed31da43b58a54941f22fc4394a0581f216024fecd9713db36b443a49e79aea1b3243fc67b13f9215e40583768f0b37ac6ff474990fe2052366c589102a20042d78d8b0cc50aae65682ab14ee1d2415944b788a212da278c9350f0a13c2095c47303b604aa15ac6cd056907ce0f982b48d9f1b34367446183e61b3a154c461055109e623082788db7215c36d49b190ae375a43ac8571ba9033e0678874854b33ec1524871992221c22cec59d148118160eb8604932b28bc541493d927a29220aec15d148515f62be8a488a7726ac29d45098a122922068c1d701a1164e2378592907b14145284655816e1952415c3f70b360dd422880a705d20fba1d2c28f07491f3e05f87ce8fdf074441e470988e220aa32ec82f0e110dde45a87ee85c70ddc1714561936229020d7c561035d05ce0b98a4081e703cc50942bb8cba0aea484c039132923f647e8908916322c473f40a9815228124f0c573054d0b4e16986228a3b023428e42b385660aea2e8c5d11cf9257e4af8e7e9363330c0b940a9815216da08bc6eb08350326064811690e70dfc12046e790e62c244354665866219944d886e693bb15cc4edc4c9054d01265218811009109ee2cb827a932b0bf40a3818090f723d431345118a2216ca330c3050a5d197632e823d0cc115f65128a070b85115e34d857d08ad1d3e52185170e9d006632880188e9f290c408874e900336ac43d47d7944a26543eb880093b314cc2a7868493a71ff444a8872934b00e42e3498d949228bc03844f5905a0c6427a4977831e28ca4b7c8650965243648682ba8aeb39f473f851309c613842ba415d900e05744ab4111949207ac08840cd88aa03324b1c50b1ce924f62648382921b1d3433048ff901a231247ec9690c41235e14788318fb6099240cc87b10622062448cd93102912be41683191042290a203ca4908de05da1ffcdf11be60ffc2038a5282ef12bc524415d82ee0572443ccf90549208e073823f104513d627a84b690b700fc4b1484b991e21c2411c0e50ede22fc39243e3847e0f8a119c0a7046520566d4887a8fef2924505878f0ab91f364c48af9131916fe52081d3025216fa2e8c5d11cfd1eee2888cb68f43025c1ee479b8fc627023a6c5110cb51c8e10f86528dcf101451946058b2e181236fc0ad0b75153651f81b10a99121e1ba84288457121c11546c98cb629da351cda910f637421b5cd9f06d6368231bc89110f515164948eb90c6d0fb61f683e905b2151213fccf504fd18de73a8e850d361d32273c9371262139a312c2dd0c45181626487f082ab05544d245fd8dee24a43d0879a8ba3138427181828b3f0384425456f8c0a28fa2b0cdd31bca23ec3e68dfa8a7724c451785218e161d12278c6df0dce17f225dca470ae623f2198c88704021994138c3651ae9097e3318664828f1fec40740a38892167a038ca4914162762024c5170f7500ee12e807104bd001e0038a4909de12bc5234007800e13ac27784bb0215001e00381d11481001e00380490cde19b409c8a40800f012427884f30a6e28f44988a3f066219bc336866b13b633b44fd825d04be0a541358275000e183c1ec854f11961f92003ca4308a212dc75b83871b8e29bc52188cf1b1631740e380cf0c4a21d46388c7b147a28fc2ea8c8f10e232ec36081f317b206842c08511196e16c467c82a5056a028c14a85370e0222cc5208cc3047a0a440b98bed19ea197413f866110a60aec6cb88910da2228443d850d10ae375c6e88deb0dde00ec2e680070a4232b2003cbed17b228f451f85d518e2317400383871b8e28f451f87010b9e381c45985d518e239ac62e85cd0192051c2468a470a2619946ff867b138637ec16b804f0dee142c73a8287038a35d472b82708a43191450582f2807717dc01d43318cde04cc520429f945e0cc214dca7d158629ba024c917009107160e284e51bba16d434542879cd639842488e710a7509ee3a58546814b02940c14145942a170a0a1c1d11481012602481d1148101265428049116a22dc51e81430f921f6c279826504be0a54073827b071e13bc27985370a5215bc51f876f0316232c5238607028909ee521855f148217140d6ca3f0c1e23fa0a2c5e902620f6a024ca85126201240e88a40809328f40a28a3f0e0201240a187c919da1f5465687d915b21f6c54284ef09e614dc132893d04be27ec14a80e501ce1cc445981ad0c1e192439d83db103604c452385e914ae1dbc11f80010ade0a1c403855f0c76155c4bd829b043e0a7a0d6cc5d038e033c43a8cb918e231ec51e8a3f0baa323c4388cb50b6233e41528bed17b206b41558ce319ea09fc42980e70c4a1b040f982b50e0213bc27584f109e614dc5218d8b1106365c36888a10b9e17345208cc310ae03240a3823d000e09ec36d848d0a26291c332889101a221ec6eb8dd30dca37ac6ff852105fe045431b45219d6e39ac2f18a0f0aba28744b68ddd1c0e20a46f289c3141a37ec16b8dc7009e1bdc333850b0d161a8a0a2ca3d02861f243ed85c51481012651e81430f921f6c54284ef09e6))) (q (ReplayFast.packedGroup 6 0xd644cc85f70792171407487db108e14d43c0836101ae2aa2473cb11148624c41368a41147e1ab41478e8d02ce22f445d83c90b8a28f407387db133217dc09e855e8a573a3451f8167034606940218925102214aa356ca430a7628f220dce8d026204bc20d897104d916562ca8940858b22ec45e82c5115e06045228a0d009109f66f9840904f9116622c842885df238c47386ac858b22bc5228e8d071e0bbc0c5876f058a0c34219842907860eda554c533030a193c356468183020bf42a785eb105214cc3404aa592960394073876f0ba61c82550ca3d11531b8445447a991a21ea254ec3150eed1f66049820c8ce720d40e186728093290c4d58048824717dc3ec8680804f009c0d1805b02452a360d1802f03dd24e649c8986951724dc23a89ab1115220604983f70769058e0b18a3c846308c452042df83ee22041a942bf85be0afa088ca4907160442112ca4308a20892541ca2f11991fb638587ec950337ac37780650dee1a8414283570d363a1473a8929138614546ff45778b0e15dc2f049cf8ca61a1c3408097123e0ec249ac1d102c2045438e421d926a26b410e43e783ee20441f343258f220c922b0c56104fd27260e5899907f526766fe804e870b049440d403f807e0e121b3c367045d01b604b806c92732c4c4c24767826215fa0dbc767036e28fa48ac319070d2426337841e9187166c1f7456183421ac463d884b0ac103361ba80cc8567330c15948b1916239f240fc9250c9e23b2409c917088114b62e9852c901b35d454547ef8c8205ea3e7c9cf1392255a3e5ca2f0dfd1d0e521835515760d6a30ac08d0c291b266428c87147a175451f88130e8519f608f839283bb077445c45e587d2104431441bd837a14d2290c76f03ce297a0b5c5a702d5067613981d1019501fe6568a41198608f43644059802e006c00e805880eb0c542f2807500fe19dc0ce85e500ea01fc33b8679119d067649c876c82f7245c2fb867c81d7072c29040758e16179403a807f0f961f2433685f70ca614a43d1845114921e4431d89171332067417e87ef071e232c461842907e20ca407540758e161f2c2f28a4900fe01d449b853d0f9219b42fb8653148e11e423b87a3150616f4503821f133a20dc0b38097148207440ba876f072601dc2e9811f000a003c2588a9e80eb1794524817b00fe1f2c33687c90bee245c329819d0bca05ec03a807f0cda1f2c5208a4708561f243d185f70ca61f3c3f7419d939a2c543c987910f921c2c4cc819d05fa263c4d0821e8fdf29243c987910e1624c44cc857d05fa170c4c78a03134226a443247cf8936025c52487911196061c0ba817e82f71794524807f0a52291c33687cb0f9224c429e8a4100ea126c21587a30bee245c4cc865302a2087c54185bd118e1c2c48a85050a6a05ec43547cb8fde29023cbc11b00811dae3f187568e7317dc29a473586e6207a17dc2fb121119760eb8a408bf3128404e848a8bcb291c0688a4089370e2454644998a1a1b721b6c63b12f5048e091818286d712c41b6822e82a31f2c2f2414b85161e5a075c65d0e69021640a876b06d603ac1218a7680ff01fc5178a488103052c2fc407f945e0e2c0408a4680ef19b43e481510f922a0203ac315010a291c23c845100ee01d40b3876f083e109c11f832d137901d652087cf0cda1f240428a470936126423c873908a22a7452480b30a521db448b85f70f46025c14781d102ea266454f85d308f601d4466823900c201fa3e7c7ef14811ce654e8a2f149111762cc845c8cef29243c48a0b0b7901062588041030502162948085148e2abc513462d901a1f3a153c59b0c59021654e8a49010a1e4c3c880b3054d01d63c9879105fa19dc0fb807506ee2a8233bc353008601840bf80010cee1ce2550c17f030e1192042c70b14822a8454e8a49016614a452380850b7a281c5018a270fde24c44cd8aaf0a7a1f2448b85f7143214d42eb886b02f62192215c1d3085518b61748a5a810b291c54e8a49016614a445b8085144e2abc153452d82fe14b42154085948e14a40428aaf144d021654e8aa11492290449d853d0b3a0e3c4578a4708a214a41478a270852266449c88cf094e128c48c867901ca093c12c87c913fe17dc3b68047010a016c3164aa3922e17dc23d49ff8f9227fa550ca9d145e292254fc48b041a025c3d14a2782ce13ea48ac16709f51d0e0db81828bcb24542f2462d816611ec29a874300fd17965138a070bc90a9e48b8a9882d718b452a4163839e317203fc16b02c601fa040c57308ea077c153407d80fa02040e64041811e01021e5c3d107960d4a39ac735008624b24aec1f71022073213dc27b14810fb665a895d04fd073e2c5884b039e21c219fc33f101d046e11b811a82d705ac1a94085875a151c04283ec92bf257c73e4a9d948203445234a998bee266417e886c8237046c245416b80ea05fc0b5807e92730e3c41047e592721f922dec5bd162a157254bcce10549269641a81c313491d1e3a3860c86470c8c199842093fb1dc44fe4a938ede168a548c5f30d6a1a02547cdad0db527de070829713ed2a3618886249517290c6c485af04bd2a26519818d14612a162b981df054d2a0e3b788ce85530aa411a4a7d9486362c1b2889085531ff43d2428585520a124a0c1d712810d1652189250689183630686728193) (q (ReplayFast.packedGroup 6 0x20546e88a808237074408d4177949211d40bb45618d8622c22aec7fd10ed09ee32e827a839728bc0e587ec87c7166c1f1452b80ea28f2043ca4305b201fc04383eb1481131e45b84c68a3b28fc29188a280e3292446580708997292420a8538850318d4326828089732904010801703a2152224ec5830fb112262ff8a3c890327845244463847a2902222c66d0c82245c35985f70f921a22215c0cf038e317220dca4512321112025c5fb009505565538154804f009c51f4419905a2722075ca2f01d501de03b8a3c8553291448b82a88327064c2b04103820628f2042c0851485103e4ee8a48867f02fc19f409b8f12026a1dbc7c90d590d86060852a809302dc024435b816e19ca1a6c475126e26b4287434391022912192c49d0bf10a9e29882a6860719b43b542eb8e261832173c4b914910b8643d8a44828f22b40a342df94921784588855c85a30c6416f42bf86060afa162c70f064905464cf815084fb11e42154225916a1f9210eca090fad07be13e8df0839f186452141c193ea29220dfc01d002e1b220d8c023003e1b220cfc73309a6060c16d84ca832b2664380849680630d74018835280ab01545324155848e0944357411786a607bc03c80510edd027e175807f94860d6c536835c80fb16f45244073948a0b3c014403f915e29145238583148207447468a3d117622f401f81b1071e01cc54e80e1052214745218399136a11641b7807d145e1d1c075407d823e0a440708e8d04ba13b427b88d5059212aa039ca47032a28f401f8a41115e2914588838f11763a3442e8415031600f4039807f0fb6062c0e88e8d105a2494307807d08da045c3b7813304c6235414a83b70b6d01fe521807f0ede2a94164840f013d01fe74683150fb6160c0e8813304c613dc20c88d50592103c1704073915e0b145208a3d117600fc42e803d071e29140e885f71332105452385831d1a22f40d8836f027a047c039866f027201fc4da839514020a5412e88d109da135c1b084aa80ff290c18a8451121101ce51e803f058a217420a88bb117a06c472b8e07115e37246ba8a41032a08f46618c5d038e033c6568cb9199e33945f680f9039e256c1528771007a33b413f8d7d033e21d4459838f148a07440df8bd90bfe01fc3668dd11bd617dc4cc82d11012176c6ff89c31252002c36386cf1b321b4428686ef00ca04f429a818b0396291c74685d5162201cc4f4897d12ea3adc1a18a431b160c5420d866318e2199433d8dfb009e397c73b88170e061a9413c83570b2205545ec848f0e120b9c7404155843a20940e088e30d56206a039c8bd007e21740e58a3d117606c41778a3d007e0b1442e8415117622f40d88e571c0e22bc6e48d751482065411e8cc318ba071c0678cad1972333c6728bed01f2073c4ad82a50ee200f4676827f1afa067c43a88b3071e29140e881bf17b217fc03f86cd1ba237ac2fb899905a220242ed8dff138624a400586c70d9e3664368850d0dde019429a818b0396291c74685d51622290c6c583150836198c63886650cf637ec0278e5f1cee205c381815503821c24173807282ab00fc74689ad147a217420a88bb117a06c42fb8999101204f40e58b11069a010c0aa8a43062a08920aac21d02aa238c35544598fb61f2413142e185c2087220cc08d0f5e16da1dbc0b108c50d86059847a868724943078aa9100a225444942ef936a1d12173c76f0d22135c3458125146213920e0c73f043a031c29982ee811723e4490808a837f03643d489fa832b00fc51e8999117622f40d88aa10bee060417e81c0822f3a3418e82c905cd02d60f8861e813f07dc10e409b945e237a03ec9b5022d01ce236848f0b2a019e7408eb7124d015e51e89990bee02d2023ce6b1cc212447388e87124d00fe1628a3d133222f445d803f03863a341b08315115e2914588838f00ae1f242fb80b500ce01cc12782590726047c51e85f7133202d43e4866d145e3a3418a818b127e1e44550813d0ede291c46c8577059211dc02389cf05c212b4359862112a101ce3408451146d019e2288480807f28fc74683610a520c541628a41115e291445e838f1176059c147805707ea17b40c082fd0bd628f41ac89990caa010c1a189310d5a211c29a8681007e1e0c0df877d123e244c48e89d108b2263c4d48a55032a1e0201fce8d14820e3c4578a4506c20c5402b88bd058a17b417e88bb030228f432a8043109e24c451f8167030e14a414785d90a422964098806706860d642a785e70abe26642f583f5162200fc4988a3d13320d640c085eb05fa3a341c7831513d207ac244898f04ca13ec4d089a90fb601cc04f809b0a6a1a043be891f1112116420c403f915225d4412894d030a25740c6885b0e6a00fc437807d123e0eda454ca3d13320d640c085eb05fa3a340b38315131e17844d089a903c209943ed85350d0206fc3be891f111211640ca89b88f0326e42e246ad8fb617122f6ce8d071e22bc5228361062a015c51f8a41117a2c4445d893f083514ae51e8359133222a220dc18b051e3a340b383150792171451e80e901ce03943b787db06b226642fb88470bda04f408f8a470ba60b242c188d905c2273c256895112ce14ca1b0ca3f148222f458888bb1d1a290c416841b0d5a0a3c29588e7109e010c492836103763a321b0c28f1d1a059c521882d147a) (ReplayFast.packedGroup 6 0x203a2b7ca3f137615bc2e781848beb0bf43f644bb88fe12ea2e0c9930b81150e4cd8a4f08f5149e2a18e828393149c0e440cd886e0332047c021002e09cc258808f03a2084a19fc0c1082a0cfa1a8ca3d10361bf43e28631030a17d41a88535023e266c2554087810e18a2092c5f702491aa653e881910291a66521836906b90906524838b073d0036009800d05e20902331c81510021af43314691858e12aa344c531044500a6522808d00511a16208842885c70c74171467d8f221f8c4ff467990ce1a1232fc9a11322263a32ecdf1120a37ca2bfc91706811316262857e84e3362c52185810daa09c43b8422394861144111461988aa0e2420f460d8f32042a1a9c7930d310c4e52182dd06260d4a278ca3f18e21754278460b889e221a1c2c3850a69180e46e8a5e8bbf23d440f45c78f3628fa2dcc91f0f15169e00e8a468b031b4436986bd1b2d15de0d085808a7318e41ee44ff91fe290a278cc7b1095124e73e8493148d093e524837f073d042608483da8457290c0108023049d0136026822a896b11bc3084481945e24c42dc441385120a4c52943a983a209cc13142cb859612c21adc9511626253a1a0c5f713e10b7e3b1861e859b333c67242a593321ce212dca431b1216bc4484259936a19ca12aca390c19093e228809e8387145452241b3862a12a20b9ca43105a1cba0b1c6030681045e1d488ec80d301a452041018d9a3742045ca2f1491021e080861c80f3290c492879c80e314dc3054051943e1f9c4d485de803b01c400e8a4908fa11fc3b7401d81ca0074038893701ce174c5178051117a22ec0e180791356171a03cc01d049e19e412a825900e2039c06c80e100a222bc6e48a450ba622ec45e81c31c0e2f640d08bed02c628bc2648eb701a639ac746893704b6290c2dc85c7147e197429b89a9134205cc20b891f082610cc08b8d750086016c1ad841508ca290416f8079010e28bc3e384f10eb6292c43481850fbe022c2d34087995a06cc11e8093012e17444728bd903421ac4067800b02c632ec3608cb70b621b3c15287711b16365c368850d1486330c32d865f1afa22846c98875010e1acc4bb8e570aed05ce03880e7003a0144521838f02e6062c3ee8451085105ce03880e70ba628bc49b801d00a222f417e87ed1479021e25987ab0d5101e6661817280a3174c2648937145e14e43c8879305fa1fb451e401d81ca01c400e847d08fe1dba00ec01d0f7a01c449b8a490f221e4c07385d305fa1fb451e401d803a1c2c51e402d8d6a17cc4e7401d947a095412c807101b2039407385d3099212045248a2f126e19e4016801d00a229245178303147e01e429d8a4880f3290c22887ed0b8e0c644d08681096a021a028c53d09fe288c5228587068e0b341dc83b3123e025c221402d81ce01c407284c91492095412c825b0ba6120449b868900a21dbc016823f00f2186429d8a4308a219f40184619948229245178183014e186429d8a428d132924517830314821ca43448537151a12c2344c1b51491110e2fb84428d0317dc3e481510e45027e5218305013d19f629b81b48c33114447483eb0b3a0d1c29e8a44890329245178a3d06061d2c51f407b8e1627fa016c07b005a05fa038c07104b2107424080710c32290c18a8319145e24c43f68a3c86e3245c1b84673938228fa30cc071083a0964240853b1479159e2c3857300f90cde31f84b2816f040c0c2407180e2291412c80b7149215c42b140b7816e290c29d8a3c816f01c452280b7066e096433c824f01b206cc04b84b30f9228f20d9c5830cfa082a0d1c1b3004d01be2b8837900dd02de03881a3013628fc12c825b0726047c05b41a38c322912037c5970acd01ae037806b03450cde19b8999147918662af876e8c0b0b3c2d4455f8592126a254c45111dd0d2e52283750ea90cde51e8a410f9228bc0388a4504b6096433c839300ae17dc08f8533000a0cdc3858a2f00e2291412d825904aa093c3c487930f220bf42c1821109620d2c17e87ca869728fc49a805b037a1dbc254800112621e9a19bc8cd147e1c743b782c909350b4e282800709f50b0e16182d280e301c407380e514820af61c58604816f1c745204071949219e451e87c900e22a0c3c9879105fa1f2a038c0b7149228f43e48a2f04b20954498833714161e24322807106961b8415e4337949228fc06c8a3d148219e40738259049e24d43b7823f066e186429d8a42816f292451e8a2f01ce02e405b80bb0abe290c51e8a3f00ea1c2c4cc883512710b5616182d4866f245c3e489990bee14ec3d18a43012e126c22882dd042602cc161807f09620dcc43541c1949224c40e0410f821e0cda332c115025919766398bd911661d02326c181111e0baa31ac7b914811886208842485f313240bf82f90c330b1c312411d8c1e0472225c11f077508d606b80c301aa161c2b98583046a112c524430781b203a43b6425381c2094a0bdc76d0faa1914574817a834b28fc3008763060d051e4998146834728fc0d18a6d034918363bc8a1b0d9117fe0ef888c8bf31c2c38081ab14be28fa2edc701126226b44c542678e0206ac3858a3f051e099a0f7c5db000607ba2f6c69511d517ae1868a268683226c1a045e78716288a2f0c1f70745176651f89ad0b9d16f646e851a8b6f24c44d589828b2b29141ba83428aef))))) (q (q (q (ReplayFast.packedGroup 6 0x4b637e8315135a16fc23b84790ede233c49b84510a32266429d8a2f131e0dac40188330ace19d44ca404785e627340ad81570c4d010602083cf08a20c5423c876f070d01062df831500620f3c02086df11aa160c0e886e106ea114401d8883147e26b41c3801d0ede17a408a8155026210a44d9891f13320242020c3cf08a20c5402084790ede0e1a020c999141a16fc018803b147e0d3c37087d5062a12a42fb804101d219e433f86390e020bf4414860b0a6501062288315070d00ee18a8529144d00c62df83150a0a2b344cd8503147a00ec07380e901b203942548031079e0dd418d88d503ce0104183885910d2025c31f8047147a1f542fb89ad13c6047c3718617025a061409883d7026a1402023ca3f0a520a3c396845d0346129425383b2808300ec0738031079e079c07288d5063628f428280d9062a12a400e899b159a16fc2c1852d03a617a408a8155147e04c44d680908063141401d801d01b228f418a84a901ca039c28184fd13362b342df81d1008e01040cf824b038e0c542548acd08a20b7424d838905aa02cc258854309d600c20e3c76f0a5a074c2f48a3f026226b4048419f83a20c5401d84a901ca007428184fd159a114413284e911aa117416e849b06ce02cc2a1835c808328f401d8a45060e07440748acd033e126c25384a303ea01020cfc3150a0a2b344cd84fd0a0628f401d8047003a03640e884a901ca039c2df876f11aa14b40e985e9147e04c44d6809081470acc12f409183a209943ed85f712621c0423483c901d20e12023ca45060e03640e884a901d21cc42df8295051e09441238a3f135a011c128829303a2039c22882170432086c11785e9047e1dbc16e83ef012210a2023c213012e010424d876f031617a408a81550262161c1ed860711960bcc38085cc8083129c25182108077114418a841f070e1d4c522803b051e14ac1e4403b83a2114418a841f0ea628fc4d68387148a0e3c211891f096e16fc051863b0c8209dc2288315083e1d4c2df850513360e1c211891f071e28fc4d68215147a04cc0518a450c8a010408d825d052613f4281803b07fe35d465685d518ba31c45ec8577038e13c465a8ced0e4635f4459829117da0aac2c4823d0cb6113c2888a970dd61b343828dc71ba237ac6ff858b0d821b3c358850d0dca381c4e182d70c82025c2fb83bb023e0e3425b8eb70dea2b342c388c7041a395c2a1886d046e08e410b821b1252362c5198a17198617a437c833109ca071415c817f09d625f447d82b71cc2003c0cf8e77008d09de51e8a3f133604cc2fb83bb042a09dc2fc897d107a173213bca3f00fa04fc4014171947e1f8c37e85cc823729143208a3d0bee28fc33686fd1522173c03b853502e21ff409a83d70eca1e9443586810ab605643e789d70605028e2288315083e1d4c51e81330bee108c48f83dd00830c540518451083e1d4c1c686f5147a140c27e89fb0e56046c144829308261f140204215852a1f8c12e411b862a028c228841f0ea628fc4d68387148a0e341c78423123e1bd425b8a3d0a0613f44cd8acd0b7e27ec39582730fc61bf41448293082608bc2c6857b023617bc0208a0b04ee025c32182150b9a12843fe892b0f4909de48f8a45147a282c533845f05e602cc3c383508237291451e81510dfa0eec29a82830ec21d9450586770f3e137417981e9145602cc2e58350808315ec2c684fd0a0608bc139811b04ee0c9408a839b02fe100400780408beb18ec1ee45e7852a17321f4c59707160fa22dfca490b2e044222fc91f0d320d3c5228a0b11b5003e0b7800e859707ac26c41f58fb62a7a0dbc23909a60b2a07fc26511560f22076ca4708da042a02ec38d07120a5c02e81e101da23740a440ed947a0e2c1ba8a45052e01745248a2f12621e443c980750be9018e18c87ec80bb0e341c488dd01c20e2c5248931071a018c22f859f145e179c520859d015e16fc07f87dd047e017435d829b01da17ec0fa8a3c81f303e44258871144215da0a4c0e1052e0972090c1b7024205220d1c1a3147d1c8e2888a6b04fe08f439143f398ba02f20d1c3f707e6068a34cc437123e21621b5ca4305b21a621b3c36706d51ce62e5881a8e6f16cc227472399821d3213bca53045e09da38eca41198608f46658a968acf09cc0e887c50f5a159c3cb40bd817a212c4388a2114091c4e0d08c5c83e71afc0f9470f9b5e21d2382cdaf13611b6e6d786da8de336b44d8458190a61602375c8531b311ac63b885808d5b1dc46cc427f99c609fa215c42b1971196e2158cba801710ac00540cf819e32e22d9c0cf1975162e067800a891312242d9454d8912196a0d0c489196d03e60d0858a8183068435840bd81f2162a05cca3f0172030405e89ad0a99182e06a860a8cfb24dc35643098e0a19f217cc30905f10ce6521880706711aae49d86aa8c5324cc31445438a0a150a370c31510f1199652080af1345074e0e986648db31b64524433f81760cfa2eec5dd149101465168050828f20cc0a34049817201221b0c0bd06c10bae41782ea8c17206c371873683e71b0430581f28cab2904661823d0d8d182641d860884b3096451f46098c121952166ca41198608f416646d382c209a2368c6eb149a28fa357ca3d024a015c1a081848d5b11b41ca814f05611aae37588f28c63293c37846299072) (q (ReplayFast.packedGroup 6 0x29040038a4305aa14ec51e430b948a0b2439083bd07710b6628285ea85ab018c0bb8a46814311b42cd82db09a20282104c89b0411002e0058654849335d45218d890b5e27f210bcd7d04b5010e021860f06bd04b61248217025907262cc81c885830b0452140998ef228e404c42c59bba0b12153c4d3054d0b16349803d1bd10a4e6ee86ed0dba37a428a8dc7008100f6378803d0e09044629f865d0525018e52080631492165c0888a4685830cec4b08184853f138c20142938ed216b2144c45513dd0a1e6c48a4314260942031ca47147a28bc144893100c60a1c522837508a206e2143ca2f08a20a1c0dc422b85b208aa144ca2f148624c42b28a3c850f0e2c1c786768507290c1f385e484ef11441d042619afe364c35440c58b5e234a011c02300420242061c0c3018a28c2071c0d701c628c200dc01700360242128c5af13d9092662e80f88133184c364404f8132013a123c80d14e508de4e18eb90bf908c63448a42808f28f462e8779008d084e2378212845f114418a83868437198c6e842198a6e14a430e414f902226ac4ab814f04d9085e0d08c5c825b332c096421386fe15c430842119226225c43740b9923e10dc05c41f58e162664517898683db0c2c39341e7942605c20e6c255056501066be8040839722cc0d041c7812e05d20e2c31500c506e600e841e835f11f42af40418dd601020d1ca45059e15c41dc419f948a0b3c2b883b0830f2904661823d121905e636185130d9622c20b8c9ed113e1c3a0adc23d07d904b611e8a6a823732b439141098d52279a07fcd7f1b1618dc6c98dd10e0a37ac37782af1bfe380407bc5b51bba379207aca3d0afe02da078cd7d0d5903a651e89991011031e226891f136d02fe48f84228173049401b40a59afe1622050c52314b5027652080a5046102666ee81ae812328cc4bc4053951e00f436d404d81f213c462f404b8baa011e502874c808327b4387803d8d7a364a019c1cd15720d52018c2fd0395009625584ad013a1a9a007c0ad06f61852003ca3d000e00f40198041148a1acc48b87ef0e6203a40994007806600c4012803d0082291418a84fb000e02cc01d8a3f0e02220c4d685bf1262003c22880470082291448b8031004a00ec0198a3f001e00f40208a45062a13ec0038883135a16fc4988451009603840198031004a00f40208a45062a13ec00380b3007628fc3808883135a16fc5ec800f05ba0e242b48d75060e17dc4cc8cad08f6034475b8cc3009a1ba42e78295012101366e38ced018213c42d98a3f0baa31c44598bed0b0a1eec2d888871b1612fc3918d7d1b261c3c00586c1056a1ac4286874d010a37446f586ef047a29dc7038315110639ac5228a3104be19ec47d8e010582013c16b850b1cea1c0c14381c518b9012e07280e702fe062c0f380e9016628fc3808a450bee26642f4813100960c9c026829515be03fc32387db0eca206c06387a30ca6285431d8a61100501365228a3f10ba232c38085cd07b60964021874303ee0ddc4a9818102f218ec313404b947e1c0404884690bcd011e14d813303a20f2414a85cd008e17dc4cc83dd08d218ec3688a98808f0cbc211403d806600c4012803b147e01045228451062a1c640b68753007a03a43b782dd093615a405989170bee1cc42798999135a1b9c23d835d0626141c021856c807b1d4c2288315083d00ce007831501b2114420f875304e60982007c3150b4e109c2df8041148a0c542d388cf0062009401d8a3f0dfa11443f1800f087a10c401983150b4e11443a9841e806724c44d684fb0ee628bc3e58525096e107c4198835131a119441b81b903a209cc117848b121e084c08a82c5012e03c411f880300660d4c02180b10099003e18a85a708a2003c3a9841e801f02643368041148a247c0298031004a00ec51f87e30b7e0c542d388cf030e05bc0078931135a13ec4418171145e0a7c01e807b000e001418480bf0ff2078402384b11532025c109832d0492012c01940998cda0104522891f00a600c4012803b147e1f8c2df83150b4e233c49889ad09f6220c3b98171145e0a7c03d8525000e0c240f08793008e02cc54c8097085e10e41638175045e05fc1098115139615ec106404b80860422012c47708f21dbc18a80f502ea174c0078041148a23540ad819f147e00943f189ad123e061c4678475126e012c0e880990082291423b84790ede03d40ba88d50ba6056c0cf83150b7e24dc23a88cf001e28fc4d680250fc6012c0e88005020e12c43ed824904e604240218033123e17ec1ee8a45033e28fc3f18315119e0cd44cc811a813305c4029843d08621cac13982930426041c11782d90a3204b41b481ed0171014e33687308097263452240258082291423b84790ede03d40ba88d50ba6056c0cf81a3147e0c54467891f135a0a540fa81c7148a003c46a826101ee02843ed8187126e17dc1ee863b042e291401283350096014c223841b013208444e981ad111d085e019804307b2060441987f2842313bc49641f5947e1c042e741c784c203dc3ed8a450a66071c51f87010349071e3f78184834711dc23c876f01ea05d446a83c8833f0a3c03a83c882b711dc23c876f062a109a07ac31508ee11e43b78427062a11dc23c876f08a203d420f4157940e03ea07ac0f5123e025c23b84790ede1d4c09985f707b9) (ReplayFast.packedGroup 6 0x290a00cc93114861aac50e814f003219a43a740259486009451f89bb0c1e04ca0cdc239093904ce52389eb06ea0c3421980e501ce1a142e981ff022a2a940fb83a2804b381c0998e6b17b2030465680cf009a113c67688871b1235d425f81f30802290c2d78a8f0a2a28fc01283451bba1b7472b8cb518e22fb44598585148228f42ea87231afa085c16282af030e20345288a7b0df6374c6f28a47059608b472f8210804b01540cd8a470b0607940ac845501c20eac1d3842d05aa0f241c3828d053a0c7c34a87d10ba60454012820c826704cc523846d0a0a168408a82cf104627aa099c055122e290c52382e3148207b40e9876f147a04cc2fb83dd1332232455143bf93322a8a033ce8500cd0e06459820085d71d342318a768513061c12f41ed82da23543b7800e818b36240628a4283cb03840cd82d511a903f6730839b102e1a6c22b80fd092209e42c9835682b30dd414440eb8d6612ca02ac055149229141bc84dd1481015651f8a4301d60bac02a879315fa106451e40eb947e28f452180eb07c90066521860f126226d43558a1d102224943a7861b0032056429940eb947e03ac0f680eb13d62912075ca43147e03ac1f28a3c81d7291c52280eb08ea18d2075c1e5147a381c07080e701ca19bc07541e39afa395c6ee8293058a14546f28065138608b40f141e5948228f402a8a47148a290c277800f05c6135c46a871a80ab291402a81e51492077c523833981ca039c49e41e580aa291c00e81e4864b10941ab41e5947a290c51f805503ca0f940f6ca430c1e291421980e701ca291c282830d0ba616844da81150ede0bc40f686850bc107965218a3f03ca0c9452380d114810c9651e805501c2039c0728e070cde03aa0f2c3e51479078e72b8a471cbe0e6c40b869b06ae10f413c40eb933228fc3808a43136a37246568bd9009a32d46388bed1166161467685d50e46085c6e885f70c1e0304067844f110e35d412481f30802143472b8a47148a3174159880d0cf60df44e1808101d60a4c28a8065045a397c0f1839b1cd61bec10841e3948e0b8c46a817f03a62902075ca43105a26d43078925064a1dec4028aa8810328fc3af80810c8d015652280eb00aa2924523833903ca078c507433994922914167887308660dfc187802908dd015627580eb147a291c52282cf148628fc4da8701086600a42c18657084e16a42088455077e0c6445f83c1092e062c08a860f09fe266c255856d0672154414a8054805329141c0802889d703ac4f58a4481d7291c275817701d6290427584ef147a14ec52144ef947e290c7358d751b1208f45ec80c1195a033c026844f18e231742bb8cb5147a17542888a97097e37242d783690d9e1b542868e57148e29146768a6b042e35f46e883451bba0a4c1628515059637941578a6f14f61bec1088e5f1c0e08b2108ca3d0bee205c738835f04f20d5c2c88e81105a1c044cc8e7d1cfe1bfc10889651452289445884950fa60a92075c4ef147a290c51f87e305d626d451780eb0ce21d5a277ca3d1482291c2758a4509de0a541e4800f05c62352277ca471486135e0078a3f137607442fb882d0e0217641ba82e311aa074c099851f0d2a0e1c26b860f08221f0c08983dc87771b941168065077513ae5228a47148213ac0e885830a1113ae5218a3f07ca28f2274c51508b913762a98a44809b030402642db85b6060a033c38f00cd13164cc8a49130a177438384dc8987130c262434988e614c406987dd13890c0618b823e83bb018c06c81dd14820a3c1a4416b944a05aa16dc2db060107360e6880c88d3098410b43bd8df60ef41b38e7d1cfe09e4271846906ad137645e88bb05fa1e9a268cd7d05260b141f344a194de0abc1ec41dd82ca058411f84af00c603640b08165047e128441081dd0fb9128651e899902d2059c2508a49092e26ac52143b986ce0ee225dc5550c95128e20885a48943018c2ff449b935a143a245cc5d01f112264d5849688f73a3434d446f8ae2276a223c16702d224e21aac82d0f290d4e2238e7d1cfe138c1bd80651bca0df44e18a7b0df6111c1aa8e7f050a25a41a9846983de109222fc51507df1b943c282af07dd0ee61dc828488bb1b943c283e6888f0dec6f2806506fa111a226cde501861a8a223c6f71386151211bc6dd0f6e019411b43bd8df60ef21ddce5f07420e3440b83670775011e0238a76887b03f4218c6fb071e123c7354425845a1a6c72f88168837397c1c644019b12290c2d786d487ff0dec6f2806506ee0fbe37b89c306ce29ec1428e8507710fb63db83e780ca270c1ecc6f714f60ef61b38e85077709e41dcc69b06ad0ade6fd82b687631a3474143a18a161be21cdc50b1ced0e3e49486f8871b24a473b437d9bd638021bdcde90dd90dde6f48e0086d71afc36343698b161b021b3ceb70d410d7e75b86a486af3adc1ab43559d721a821a9ceb906ad0a8648f8424817310cc05c428392160a0a0dbc1b7148d072e3028a4483930a840e4416382c6290a05ec0bd03950bbe38082ee845708ac52141ed86fa07b20eac4bb148d003e0ea800e8343068424441d388e6074a0f3c1e7050d068607c81a0854b0a9451e43518a460b62196c9ab1115021e043815d03090c9e28686e4842f35d410b4325948624941d141798ac21b140bc42d5863a1862031c063148e))) (q (ReplayFast.packedGroup 6 0x48609089e68193245c39885f71cfa39fc28989650ec61ad430085f10192048c30f87d30fd607c2090c8b3056501a65ec8068815f395c3728785055e291c5ec89c308ba29ec73e8e7f12ce138c4b48a890af207dc1de404d9bba3744162813a80330064523804d000e290204eca03028901365208a47009a29240eb836281030bf40ca4069995a097c011801b0486027202cc7010fa61d84152404f93da05c4011801b048629aa026ccad17b2013465a8cc31996290411e804f14d633b45178a3f0e2a1722027c019147e26b40278a3d14820974523404f803232b45ec804d196a0304067844f0e3a0da415a8581147a28fc1f28d8b1426014c2fb899903fa33b42ea804f1d1a31c411381871afe18dc01e8121147e1754656818707ca362c2fb89990e02290411e8cc3148e00646388bd902aa01646e88dd31b8e31740348d75060a10cc2978bed11660cc202cca47091e395c703804f0b6a1b940328a3f07ca29040e885d51d1a00646388785138611441c78931135a0d9c287827906320d5c34d8e85071a397c11681c31482166c6c5823d198632b45ec81271aea22cc0e98a4103a20a4402c8661015e1994199808083a72fb41988c5c838719ec6e3870906ea0834214876f075604540e9824b1475055602788af147e0f946c587010baa00646388931143a26b42e4850f0afa28a418c81551ba2374c6e381c3141a35d20e1ca41047a330c6568bd918ba0dd43bb825282ab28fc4d6850f063239ac72b8e07009e16d43728065122e1754520823d19863a345238019195a31c45ec878508ba270c73e8e7f02f229ec53f84e318060ef454481551cfe39f44b385f71082211450682e10a26206c300861e82ab35d412f867b1b8e0dd43bb8bed05723172090ca451b9237440548931135a143c18c8121141a35d2090ca3f0e0217545238019195a31c40348a3f1c0e26b433d837d1386291c00c8709091e160c7038a4103a228fc2ea823d19863a3472b8cad18e22f642cd851510560dd410686e5045a1ddc07280e70ede01941d080fd17da034c08a81550d1622cc62e854101221392054ce071cae291c7358931135a13a473e8e7f14fe138c54481ef0dca019410081c30cf501a662e8a4103a208f4661825f0046006c25882890522038403480a908b202442698115024214d2144cbd904a5049e65681871482074411e8cc317b2097c0938c5d04a72fb41c0420186fa270c72b8a471cd60804274422990ca25ea113cbd90aee3172100ce7d14f629fc1de41fd945e28fc51e87010b910276459820080d3290414881d1003e00840348a950139044651f848d022208a206dc05f04bd013e0278a47149215cc1c584bd1481017e6568575037e0baa027c04f148101564f683ec809f094c6768cad17b2013465a8c71147e28f42ea828917b200640fe88b304a6015451e8a470b26123c6568ced1cae317463885770182033c0f9844f110e09c46c58a1300a628fc2ea81d1047a0ba42288e071bba3a3466181870c6e35fc01e82c506f6270c03289ad071e0d9c13c83570d363a141c68e5f009e0cc40ca8bed06320a440578759044e036c02f40a38d9225dc051405580aa2902144c7230aee3172029ca8f00a60d9444e4055847a28fc4d68e6b17b2030465680cf009a094c67681f303fa113c44382711c0e362c6ee8e8d1cae291c00c8cb518e2330c6658a6b142628f42ea825d18ba15dc0c386371afe0b1401e805300aa0dec73e8e7f12d2138c54480251bca37446e98dc70387097c5068d74804b395c5238e6b138629ec16b86fb06ce09e41ab869b102e397c01281c3045909760e8838b0b2e1fc423e847f0ede12dc18c819480631f8c517807b0f260c2442e803084a728bc51f87150b91083622883870632143a02fc05f047d07f652381fd149215cc1c584bd148107f651f83e5147906de7358ddd1cae06dc52340198032291c5208a4903be0d8a093c12700d202420fbc585051219ea0dbc2c51ba2379401241ad88d2374202acddd058a0dec1f34019947e290c00c8055035a28bc1818a3c835b1e443c982250c9904ee6f284a081db05bc07383c8818b29040e8826304ba23540ba80ad03f20bda040c4c3036d009603289c314f61bec1f383671cfa39fc13c84e312d20d5c2018424803328fc521801907ca28f200cc019148619bc02a8a3f147a1c0430789b5122e17dc4cc882d0e62020419d81e50d6a0b7a00cca3f148626d47038e57148e2f640608cad019e013467681f3089e221c20080251b8e143402a8d89196a31c40768e6b1482330c11e8ccb14d628f462e8a13050e17543808577030e35fc6c981091ba200640128a4103a228fc51e870100aa290c148851f08b213e427b84ed04a604ea00ccbed0032183c4598ddd058a15b406280d106f637944e1866700ca29ec4ce86fb1cbe205c738835f04f20d5c2c88e81076239f473f829f0d1503b651f8a4103a228f43808a430c1e291c23689b500aa17dc4cc8081035a1414186842713f20cbc21c842f05a603b43a988d5099e133405684d5082607f417b41ad948620b44cc85f700aa245c51f860f136a0d5441483710cb214cc32087ef13b2116414a81ac827728f448b85f7133220b454380e90896079432087ef027607a431380b305fd079619d855d030904ce19582a8804b009451e8a3f07ca) (q (ReplayFast.packedGroup 6 0x112064c1c50371011600786028037291c00c801b1492077c2b98a3d0bee266402280b5018f20cc1b840b5947a29242b1824108fa11fc3b784f501561f6c3e484ba8157245c51e85f707ba18ec320835901f901165228a3d148e0064521801b149226646ba8bd9018232b40e980cf18ba03e422786cf196a17dc0ef85731cd6395c28483791982332c0228ddd08a20ce427a85b910da02ac7038a49148a0b9c2c781771d1a0de428a8dc903be15cc6c58a4319da192c44387db04ea09ac13884bf07ba14340278127046e136c07740ab8cda1ecc3df81f6808b291452482e7148e15cc0ef856308fe11f41bc8a3d003226642fb81f1078a0ce42dd84f50b7223743ee886d024e130200fc917147a26642fb8021003e005c2c1804501561f6c2fa83588157008400f80170b06066c022811f12d502166c5827f0ffe021200dca2f00360744520406981ce1dbc2e988e080bf01743bb405991662f645f6819100bd006e521801b1d1a02dc520401b99da00645218a3d01562fb400d840500d210240c68021002e381c5128a2900b200645218a47147a17dc0928a4080b3330c62e8bd9195a22cc0d080c103a635d423080cf089e221c1388a3d0bee39ac72b854d007a04ec6398e7d1cfe05e428980590ec618044b280b48037290c00d8e8d016e290200dc0691bba00645218e0718ba2f6465688b3147a02ac5f681a10322362c6ba8ced0182033c2278887097e074c2308271003600645218a47147a17dc0928a408037017c660823d051e29ac0298d7d0526364c06386b30036245c064401b9cd6362c5218e57148e29146e48515009e1edc1f380250ba2379400d86a280bf377465681a11b160304067844f110e12fc0e9846104e239ac5218e57148e153413f813b00a635f414985d11b26000c00d808500be097c1628dd31bca0092063cd751cd6395c5238a1712ee20542684069998601a2049ca4501ea024c1fb83750166031a05bca3d003226644be81b312fe030c1db8341150e02da092c28f08a215cc1c5848508fa11fc3b782a108b207bc0e383dc81931fbc398866f08b102a67358e57148e285c4bb86a308b901a651e80191486291c4cc85f700d23a344be81b312fe21b405980c3015203d407e83b7148102a65218a3d00d23a3406185f7003225f44cc81b310da02cc4bf816712ea24c40548a4514820edc06440fd947a266406440f5948a160c04983f706ea0eca064ca8701e9030e0d98019148e1acc061820d1489030e0d9822f079e19bc3b7812512f61f6c04b873c8153291c2c1822f079e0394073876f0ba604542f484ad026223f2034ca1d0032290c703893108a228f40558bed18ba33b46ba80a9002e007c010818d08121014520828f0472151c13d872907be00f40988c73135a065c0cc894d14e20b440ca403d995a22cc5ec854d14ee362c06080cf089e221c25f81a104fe35f46c98085007a290c0e9846104e2014c7358e57148e032406180e30aea0954034845c8193153453b80c1019e113c44384bf034209fc6be803d0dca39ac72b825f1ba611743c28513004a28e415c40a9947a00645218999015617dc62e8ced01fa04cc07e8d8b1aea33b45ec80c1195a033c62e844f110e12fc4598a470032290c51e80ab17da06842a6827f1afa364c042803d03a6118413880531c0e28945148451032239ac72b831911de089c6398a21030e2904147874b0122097c6e980a90b6a11740648179142e19bc22c87ee826704cc63989ad0e0206540d9834114820edc09c866f070904ce6c58d7517b2030465680cf089e221c25f88b317da06842a6827f1afa364c042803d1486074c230827100a6381c0998917044d02a66c58a43148a372405442279b1635d45ec80c1195a033c2278887097e22cc5f681a10a9a09fc6be8d93010a00f452181d308c209c40298e07003204cc2da82010d66083639887ef0cde1f6c46042019b162f640608cad019e113c44384bf116606842a6827f1afa364c042803d1486074c230827100a639ac72b8a47142e026422e82ab00d104ce7358e57148e32b45228dc90a2a3744372878508ba00942e8867b037e118c14440fd99da31745ec8cad1166291c00c8a43147a02ac5f681a10a9a09fc6c58d751afa364c04280c103a61184067844f110e09c425f80531c0e26642288e6b0ae627544f4838b0402290411e8597051e121453b83ad08fa11fc1a680910ede31cc12f82a10bf216f4007845901fa2a1c081813281fb33b40608cad019e113c44384bf0342153413f8d7d007a395c5238a451b9214546e886e50f0a01944e18a7b0df619ec1168e5f01fa39c440b868b08ae3a042e881bf00361392100ca4709ea039407382bd148104ee6c584bf148609fc0298d7d02761342055c5f7052e017407085b903de11643d080aa83fb28f438587c90726245c2fb8999027e110417e893881bb037420e840e83ef0e4c51e82a50e3e0dfc48a82a102061aba0f8c3e107aa0e7a0aaca7b056e05520f7c3c902c223743ee86f483a7033c1b440db8036036a0e1cdc9148a395c523845f1cfe25a427181ef0dca01940b8ce57148e1e1433d89c3045a29ec0aace5f0df6205c1dc414594f639f473f86fb09c625a41b38403064a0a1209dcd93010904866ba8d7d024101a60348dd2824f02cc04b88c90765048e52481df03b1) (ReplayFast.packedGroup 6 0x2a3c1158e8d060a292472b89990bb6017c5068c7317da371c2a681e714ee18dc07f8dd102e20fbc4698e7d1cfe259c12a40359486005c1b28bd9018232b40678c5d01f2113c0e98cb50e3a0ad41388d8b1986332c520823d148e00640108a49147a015c5178ced14d6284c5478e07145201647468931143a22bc2be85b5060a22cc7358e57141a011402f8dc717da079c2a68a770c6e374422e817909520db401a405983a214a416c807508ee00aa02bc017148a10cc521830508a2121a029ce5706f601945238de507fe0df44e18144804f32b462e81a1004d013e22883050a520b640b3847908ee1dbc213841f066a26f411f40458cde290c00b8019060a1144213890907a20ca403f4035948611441828999028e0d6401a838907a201fc19484230ede062c17d82fd0ea201c44c440359486114418284290b460ca403f82dd0ede062c17d82fd0ea2262429b8034807b290c228841f047e01841e5401f803e29ca01cc7db0c9500865218021002d009e2318a6a8047156449a8391072e1dbc2de4021860a291c25b838b08a20394073842905f20ccc19781d4803f000c06d401b948a0dd42c183430696060a00bc01703a2290200bc0170cda006c5218019148e28f42fb87c9003e245c03a84451026194c2f881fd0d721adc3578057133220d441982fd134a061400e8039027a268409a83d7148213d4122835b02ae0d8a00fca3d002e006c5218a47148a007c5228a3d002e006c5218a47126211441ba80c8803f1b6448189370fda114419c8914802f00645238a3d0bee266401180c7004e007c51e85f71332008c063801b0032005c521801f08a20064523852902ce0c54520827d0b8a04e414781c9005609d413580e50e9611dc18982dd071201a43b9805b07fa0faa00bce8d0bb631cc00b89311332006c00c8a470ae60e2c0228a40802f2904661823d051e013c62e8a3d19da35d452180190632017c7038bed00b2005c010818d081200f2027c447106202aa013ca490ae602d2011ca47148a160c03d801f1bba291428a8bd9018232b40e98d7519da11840678c5d01f2113c44382711b92143436e8d8b097e32d451e8999003622cc7358a430032395c5238931004e008c013801f12623774522851517b2030465681d31aea33b423080cf18ba113c44382711b92143436e8a470b06362c25f8a3d133217dc00d88b31cd6290c00c8e5702ce0f3c1ba845101c60c545f681a1009e1edc157802b198215340428dd11bca29bc53d8e07045e24241fa842914d2039407384351cbe174c738803b0ee603bc03340239d1a176c63980e30aee2fb40d0804f0f6e0abc0118e7d1cfe259c4b484e109c62a2412a87230566048412f805280f7142452040539ba2199c5288de502a9008e6ee8a450a2a2f640608cad03a635d423080cf18ba113c44382711b92143436e8a431b1612fc5f681a1009e1edc1578a3d14820f6411e8a6f14d637946be8dd11b26008a015c27d0ede04e2013ca451486006452381af1482003e1bc85970e221dbc00785bc803f00ac3368a470032290c00d801f149215cc51e83930bee1f244cc870b023e014c0a380750156204c3d18077153e07f44d28097000a233403d8a410a6e082c14a8239096209340134053947a291c00d801f00561c2c4cc8a4503b224e400e84f51491009e0de8026805700ac00c801f148e29242b98147016900ae5ec80c1195a074c6ba8ced08c2006c52380191486007c52485731166362c0678a451b9207641c1824f06fe0ce451e8c5d1d1a24dc32585b90bee26643ed80e3089e0f745f68887012e068413884bf009e14340158dd1010a330c2a6402b949239ac72b8a471c0e0d4c0d484b7062e1bca00fc01b143a00ac48b801f1262014c00f801b1486291c4988a3d038a007425b40538a7a1e443c982fd015d007e00d8019005622bc05181c10b0e2874498857d013a14f470381470b6a28f44cc80f51482330c14780fd1d1a176c639801f0cde153c0798459027e0dba00fcd8b1aea32b45ec8c5d01f232d46658ced047a29ac6be8d93148603040e98461019e113c4438271097e014c00c828f147a17dc48b8731015200645218a47147a266462e8ced003635d4071801f17da0802054cdc7009e02a400b8021047208ec08f810917da00f2084ca3d01c227dc22c836e81fb28f44cc85f7122e0edc2e283dd01560f344c0896a81eb266448b866b106a1c341f8898f0cbe231c4d482288147291c2b98019003624c451e899914820e2c022c48508fa11fc3b78a5709ea21f2015c045014624c400d8a1d1486291c51e8999038a1c2c0158a411486001c523402b8fda00ac41a8465144611440dc40af947a1f243368a910d5d028e0228dc9148a006c6ba88b31cd6362c52180191cae291c5ec80c1195a074c0678ced08c224c47038a41047a28f462e899901c6113c5f68887034209c425f8a6b0a1a013c6be8d930146290400c8a43148a291c13e8139079e1dba051ce8d0bb631cc0118dd109d239f473f81c312ce13840518255015d038e2cf845b01c2245443e40a39aea362c5218df11be6102420589010145008e40a81090046038c12a82aa81df39f473f84df093e259c4b4814b0a6609943ed89ce808b006c522837f1486291c2288931008a032451e4045948e291452181af003229043dc847f0ede)))) (q (q (ReplayFast.packedGroup 6 0x40422e400f83be291400c8a47148201bc23e800e802f005c0bb8a46802f00640028017147a20b41128a41076e02aa00bca45002e292452381df03b1005e00b80050a7628f200bca45148e048c4988005105a26ac5228515006a37246ba8bd9018232b40e980cf116600c45f6844f0d9e33b444386b10a1a39ac2d78e57148e28f462e80270c12266402080930dca005c37f874518e61c1c703801d00ca07840e881db0996330401c8ddd1b12085c3db8a691386397c4b188171ce21bec1af806704f217441ab8463037e149c2c8401d800a28f400b8e07105a1bfc6398dc91aea2f640608cad03a6033c00c88b300622fb422786cf19da221c358850d148a145401380410dca291c4cc809318ba0dd401a8e6b1cae007400c8a47079e00ac520401d842e37443c282af138629ec37d801d135624c42fb882d02ce160c50e814f02ba14cc520802b14be0edc1648020803b37745348e5f102e39c41af806704f217441ab81bf0b220aac12383b0802f37246ba8bd9018232b40e980cf116600c45f6844f0d9e33b444386b10a1a291428a802700821b946be86eb148e00144168a3d1332024c62e8191006a39ac72b8e0700ca005c0e881db198200e46c48217003a0b146ee89c314d229ec72f86fb102e39c41af827906ae164474083b1003e174200bce571b9235d45ec80c1195a074c06788b300622fb422786cf19da221c358850d148a145401380410dca381c0328a47000a20b451e89990126317401a8e6b002e28f44cc85f717b222cc0188bed19da009c4988005105a00d46e48d75018232b40e980cf089e1b3c44386b10a1a28740a7801d0366030c01b40179bba1edc4e18a7b0df6005c05b8a40802f085c5348e5f102e39c4108835f18e609e41ab85911d020ec42e8868b037e005c333401d943a24c40a789ab056209bc40889251c0e28945148a3d133217dc62e882d11662f643ce815d0e5e007444c85330c9e00fc476846b02fa04dc3e9840d096604f4426833f0a9d00e61e7876f045d007652285151b92092410b8dd10f0a1b946ba8d89097e39ac72b8a4707ce078c00e8e7d1cfe0d1433d84e112ce31cc0e64035948e03445204031800a00640188a49007226ac4168931006a06d451e4039803206ec0188a49000a14ec51e4033806628f2018c005148e006401880390716115441680af123e0a840ef878d01be0372018ca47000a00641c580311482075c068859709ce26ac41689f30f9900c60dd882d135600c201cca490ae6077c51e859f133205a40b2816115160ab201aca3d006726642cf8169092d00c62cf8a3d02d2266424b40218cde273a00ec5150dca009200bc2ab101900160028019002e291c521812b008e114411f82bf1525001600c8a43000a016c01080170a620ba4118803306320dcc51e85f70efd00165238017000a164c5244005948e005c00c8a43003a059454d800508a20ba40958a4109720f8c23882a6800b0064523801d147a26642fb81690042245c0188443049a095c03b8a41012e001408340318032291c0108017006204ac01a4031803200745238165002e03940698a431536291c52084b9054d00765238017003204ac521801d05d21144023823f1482074414783e30a9211c418882c2803b006400e8021002e22bc5178917148614c451e839300ea17dc4cc81510f921c2c0638535015e00c4221866d0bae01dc41a8a41114e0f343e086b90d6e23c409a87830d1e1a5c08b401d8032291c0108017147a00741e4828f148100760958047047e290c22882e90bee245c298866f01ca1dbc39887dd069218941ae80b30dce141c0c78735003a290201aca3d0bee26640638a430a62011c01e8319062202ac3e880388043005c5228021148e0b3c521801902561c242198029008e05fa010c045003228f45238017006a0082023ca430a62018418b8222808b00645228a4308a2291c00b82e902561c243b78387062e0f8c52040218256291452187090ede160c298822306ea1f7404680210b7500d600c8a43148e28f400b812b148a1c243b7858300c20bc40bf808d0b7600864cc85f7148a11441e383b3076a02cc48f891510d900762cd81d1051e04bc11c8232802f006400b801d148600845248a47147a015c498830517b2030465680cf18ba03e42278cb50e3a330c520823d116601647468035008a33b438585c1147a292448b815103fa175c10f853c808b2f6465680191166005c0108c5d198603e465a80c1019e113c38e8a41047a290c1828057148e292451e801d00b23a3401a81d1051e1d2c2288ddd03a60ad41388ccb06ca39ac6c58a6b14262a3c70380691b8e079c0298999008a37442ed805f080618dc6398bed008d00d66ee80c1019e03e422781d3056a09c465a8ccb1492362c5218a2f00be28347038ced17da371c535854d0a1a079c5098a7706f618dc6bf81b6803b00845248a470032290c51e8057126200d4457809d002e290402c828f03a228742be830508a21d2c038866d0f92007438580510b82219432985fb137e168c521845114820f441e9823f013e04a43994071948600d45238019002e28f4520805700b216d40108bd9018232b40678c5d01f2113c65a871d198608f44598e6b19da0112034c433090d01167038a4306ca030406780f9089e074c15a82711b1632d46658a6b1426) (q (ReplayFast.packedGroup 6 0x27940028a3d0faa17dc4cc8827150e291c2338153147e25cc00f8954806b291c01a80d1148100d6018804513ca28f44cc803d035601540028045009e28f41b08057007a06ac0028045009e291c01a816502c22914176836105460bf402385b901ca1dbc264855e80af28fc4d6819505460bf202ac32d1485011e51e89990faa040c013403d800a011401889e5009e0d8451e82a305fa011c0028a41007a291a029c175015a0e74461404f808a00c452089e50b2e0e2c51e8a47009e28f40bd8004809f29140378711009e11f4521876f0bf2008a028c84310c2125a027c4510716165c38881af0ede1e2c25b87dd02ea02b41ce83e8807b0e2c2cb8a5f007a039c072820e809b18fc07540278bee1f541a08026808f126c51f4045948e16fc5204037923e0562018c0370062290c0028a41008a291c1658a4502f628f2022c029133228f201fc895067614cc19b403d948a05ec51e4039947a0d8447b4037948e16fc5204031947a00c40bd8004806b00140bd8a3c806329040188a4509b2291a019c66f0cda04e2018ca451482165c51e899906f2291c0d7871100de1dbc49b84f50bf22612014c82d14c5009e0c2863f07b9009618c882d0952290a002c0051492077c520800506c6291a011c9990659007e2b980230969007624686dd0033395c2898a3100a9005e3168180801f0a3c0764005947a001429d8a3d133200144168017001e0064523801d14c6059c01a847708f21dbc520814314bd007651e8999000a20b400b800f14c6291c52282cf086600a44f58717003d005e00288b3001e00645238bd9147a317400b8937145e33b400e8ddd004e3a341f28c73004a266419682250e0e06ac1ac854f0c7629043d1828f03a220c2012c577018232b406780f9089e221c0f98e07196a291c5228dc90b060b3c2198a0d0a2a165401481590696362420086c917da143408d82b30dba0a1c13087b71ba2270c6f28031004300942478020806311f423f876f141d009e51784f708ee11e43b783c9051e290200eca2f147a2664304882d126e17dc523801d122e215c01b832d115e249449b897508da013c33e8395056205cc4a189450bbd007649b8a45003a0b3c219830f0052034c45f818b1356287420a814f00610076522858308660dd40e583c30851005e0078019148e28bc00b812b13f200cc3b787d1047e23042d1832304d609d422484530f32042c1978321084d005e00e8ddd147a291c00c8005001e266458b8a2f19da17dc4598bd9002e2fb40138917044a00d4196870703560d642a7863b0cfe29043ed828f03a20992013c0c1195a033c62e844f110e07cc01385811c0e28f45238a451b92160c2198a0d0a2a0a1c2868595069636241bd87b70d92007c74683e518e60acc1308dd11bca00943dc8a40806b0c340b382d3058e0cbc2138a4104fa1dba00fca4506ea10cc5238583061a07fc4f58069022a0c2c3b7401d947a291c00c8005001e2c5c00f801d10ae00d201bc70703560d642a7863b0ca2155c52083dd03c2235a01aca47145e0d440958999162e27e4019817f03120d641964033948e04ac4fc876f061e059421383c9085e10e4197833305320a2c306401d800a00640078a47162e007c0958a450b060b3c2198029117e007200fca3d1332182441685f71356204450e814f006628740a78811135624944168505061a0b6401d8219010e215411a801f003900ce1968707082a00c448b88570bbe079417d854f0d6a29d2018ca450b0629144088925039628341fc881f010d007e45785de803b29140e583c300d1005e0dd882d135600ca007ca47001e101c00b80050a7628f200bc019000a007400f8a3d105a005c4cc8a410b8a298a00fc01f148a291c00780190256059c171876f07920a3c520401f800a28f400e882d1332298a00ec01d000a006451e801f000a007400c80170b8a290200fc82d002e2664520828f03a209940d58488803b007c6ee8dc917b2030465681d31aea33b423080cf003222cc00e8bed089e221c358850d148a291c007812b000a28f462e80271afa010401882e30ede290414780c48063291428a87b7148e164c6e4848f195a3a341f2882d133231cc7038093138600846f28dd104b6279c384845105661dbc1c381bf03620cf416d402b8e1211443ee876f070d007e00c8a47148a160c007812b000a28f458b8999003e290414781d1065a06ac2fc826501ca039c3b780d305e20b2436b872503f2105c1d740219cae0eec523401f800a0064007882d124a2914523812b08da059c4ba8a41051e010c0e880ed079200ac178894b05922844311401d803200140dd8a3d1332167c0d58b170659003e523800f149215cc1c584bd1481005e41687db015628f43fd83be801f0014416800f122e02bc0028017001e089441689ab0032290414781d1147a02ac4cc87db04ca06ac24b400f800a005c41689ab001e07d451e400f801e37246ba8bd9018232b40e980cf003222cc0188bed089e1b3c67688870d6214345238a450b06001400b882d13563a347358e5706ea1454520828f03a228f462e80270bee0f944cc8d7d0082381c639849701261bac37281ab0bf2099433780e501ce1f6c00e80d501ae1acc05c84b3139e1d5431980b3059209541ac817f05560cfc49a86cd0926013200ecd751cae291c04c8a170556) (ReplayFast.packedGroup 6 0xc3432289bb008a005c0b68001053607a401e8020802f28f44dd8701008a291400d8a4914160d3c30488cb0076002c001830d0c8a291c00b8215053600840f4400194920d3c52288cb0faa282c322866f0ede011c00080390301008632482f30049007e30487010c1e26ec5248a0b0c8a1f54005802100fa170c013803f03c2264c4cb892301f6087c3f080330965005e30487d50006002c1868a491416191433780e701ca011c2e98039002e0b4a00dca4700160344520400b800a018c005801b149228f4151804f000628344988003148601244d58811105a008c452870706b2214420a86288037013c0058a41148e28f43ea82130ae2000c167843306fe01640bd81a3033e025c42c884910be215403c83050f16003402f866f09920a8c19f802d009a00bc1ac8185028218ac318400b809e14546ee8cc3148233b45ec80c10006381c506843306ea290c6c4806118e6122c0058737110e00ac51e815900b22fb4459817b025a3724509849904a2007c4e182d718ba291c02a822d1bca010c00d82ba80ab29040298a4300ba008c0b4805b00aa291a02dca4100ba013c28d80e500b6291a030c003009e283452189ab1482014c416850f1479017e52481eb06fe0ce4210405d947e28f43808a41009e000c50680530046290a02dc1eb099201ba010c0211491016618789c680af029410d40559cae00da029c9310b7e291a027ca4502f628f2021cd89035900f6322803d007e1a7434b8682807b19a43c784c68073291448d891912222924505834f148618244658a410076183c38089ad0cd21e3c01e85570bc60a04058859d142a061424a815f0086201c1d2861b07120bd434f83190eba0a6c2418766806f106c218803704f200e41ab404785e628d201dca49126228a450c85c2807300e401d848f1cd61fd2022c56d15be173a021ca4302be201c30d88a506321a1201fca430302145c27f403d8faa17c201dce8708f500e6742847a806f3a341b340318a1a0dea015c2b50801009e28b83fa801b039400640258ec21d9439c4021916e1fda001c00303a2290200fcddd0a2a1eda001c003000a018a001c0030009006622889068007000c00f89311491000e0018a3d0e020064521882d0faa209c0748361136a183c0bd8047148a247c1ba82c1009a19bc2a7862109fd00764d6834f010100660018a47148228f400f8a4906c2001c2fb87d5135a065417e80250a71000e00c8003003e29241b08a3d1486182420a82a30072202c416862f124a26642fb87d5143a26ac0b1879d109a009c233815312b100665208a3f148e28f40bd80191d1a04e407380e5005500660018a41003e292400e8a3d0faa0d8451f82a305fa00bc00c81690042011c18884a8803328f43ea8a41147e297c337804d01ca039c0a48bed051e09941b0801f1492000c15182fd02f6287400e8e57148e33b4518802b003228a42624019947a1f54026817b148a007c524821d06ea00c473e8e7f12be144c50b896512de00644344031947a05ec6e48d7517b2030424585b306d2118462e80bd0b62221c358850d148a22cc735801f149228747038cc3025a35f4020803109d204c46e8826d0e9100c60fd8728805f28f44cc85f708ce211c0a980bb0209007651e8a4702f600745224021947a05ec52287d502d22a1c0b4816502c2011c3b782f10b71006648f83f710c5000e00f8a49043a37746768d7517b2030451f8c73091616cc1b484611cae381c5238a41147a31743ea85f7000604e43d8866f01ce03941838bed009a29146e488b3017a14542d888870d62143436e80650056290c124882d0f6e270c4d580190326085c5348e5f0736205c0108375147e04e407380e50ba6059c147884f0b36028428e804305c600bc290810f006100867358e710df60d7c13c83570b223a0473e8e7f12be144c4b2820902c5000e0018a43105a290451e87d518ba28fc7038a4719da05ec522802117da147c01b8169150e011a010c17b148a14546ee8d7517b20304639848b0b660da42308a430b5e362436a8dc90a1a1b74459882d1d1a007c38985b1110e09243db89c31356008c2fc866f0032064c10b8dd1004100c60c18347014e0a0a015ca4506ea174c51f8167051e14a40d9831b00762164094810d021e025c54684a5094e29e200cc7d5009a290c3bc8a39007e2072001ce8d17b2290451e89990faa37746768d75018228fc24585b306d211847038a47003e11440188bed116605ec3898a451b9216c428a8375110e1ac428686dd003a39ac001816902c22a1c0118d8b097e00ac33780e5009a1f7400c84a910d1000e5238a3d02f6291400e8e6b1b9233b46ba8bd9018228fc24585b306d2118445987130b62221c358850d051e007c52f866f0006330c0964003947a05ec52285151bba1b746e485f70faa395c7038d751afa010437587b707ce39f473f806b02a6000a015ca3d0faa2a1c0bd8a45122a16e4023401d947e0a3c0978531005620ac2398161151a0a9a001c04d1bba381c00e851506ea006400185f30d6a21a41a38687123e218a010cde5004100c651e87d501c201741cc81490b7205a45438046803b29146e38645122e1dd400e402b8e121dbc1ba845105d200ac029878a803706fc0d8801a803f290400f8031145e0d8c5234035948626ac160401f806a2904018804513be))) (q (ReplayFast.packedGroup 5 0x28f44cc8028803b002c0168a45086e00743c5402d86ea291200ec0d90015002600d800b04e6291c5228095003a036421b8a3d0012022c02081d11481002651f802d0012290a020c92f0015008e0058319105a008a01bc01b006e291a01fc045147d0076002801c807b0014047402f905a2664017403b91aa27ea002c0050001006600c8a4880730064524403589022922014c029149100ce2e48a48805f125c524402d87ca2922015c54b1491009e5128a48804b28a45244019804a28bc3858019105a16da00cca43000203640128a41126228bc13981c5090228fc369826902ca0062012c0250a76290a012ca47000e2902011c2771485006e51e801b0046000406c870b09ea26645238939145e16fc520401b8716006c00080230bfe28fc4d68a3d095e065200dc001148e17fc51f801b147a12bc1a64023948e03445204021948a25dc04888f50fd2189c2c3806c803f0744133401d83b61cf200bc1e70d7a27b2007cc71001e28fa004c78b0602109a002c1dd147a00140ee8a3f135a002451e870101b229040298017133213d41728988802f0024520801f148a077451f89ad08a228f438080d91492282c00b8009000e291a00bc01d0b92065445b863d144a28a418c81e9087e0bcc533802500a2005a00fc45101b2169200bca3d1332069a004ca43105a29040e88a4100a6077451e8a3f14861c0401180091482034452340099482014c0ee8a3d147e290c3808023001228f45218a4903ba28fc1a7860f110a0d54112803501ae190c3ea85f7122e153c3da40099482014c0ee8a3f148628f43808a450012007c01140099486077451f80d9148a290425188c5100e28f43808a49001229140ee8a3d147e290452180d9094623144da8701129209642e38295075100260108017001208542b740219492077451e8a3f07ca290a00fc4d9148d002606680d91486128c0ee8a3f001223144da81cf0c1e1c043f08053002e085408c83db0e7604744a2889702d60bba00dca851491005e0b6816f01b2020c2f6400f947a3174025400d9b8e01043ff8dc7148a1edc1bb844d0919001651f8701135a0112001c78501ee0df2000c0030002290c5068a3d000a05ec5224001948e00040058007148100060008a3f14820a3c0e8800b02ce000c52380050a0a09f4031800f04ca1484101820508ee1a42000c0050002002c001830d06ea10cc0068059002e291c28285d300e6081c2d0401782f628f2000c0051482074400d8a49147a0d3c3ea800b148e2914498809b0e021824465801f12da289400b827d027208840004017948a006c5248a0b147a0d3c30488cb00761c043ea800b0006) (q (ReplayFast.packedGroup 4 0x174c00080070b56104451f860f0e7629142138919136a20b41aa800b001205343f0856b14ba172c08986230166003200ec9bb0ce60e8c4a387448007006c0018a3e8037290400081d101b222e200cc9ab000f290c002ca47000e2904000800503a2036445c4007948228fc0038002802b290400081d1011200ea009c001002600540ed803a802300040088015063a23aa00bc01b005d003e00d8038801b006c015400b8036009a004c01b0049001600d80191479000e00d8a41000a0744001400584e6002a001c0350006002c4d389ad01b210ec21383190a1e28f2001c9a7135a002c06c8003147a008c28740039482002c01480d907520a540658bed008235d46768009001a26bc0028029001629046768d750082032c5f680d91b8e32b421582cd110e0fcc00e80f1002e330c11e836b08c216047038a47007a395c4d389ad001216d41a2832708a201940018a41000a08f46568cc314ee003a001c057147a00bc2878d8b063202fc010800304be270c43f8036801b00145208cad08560b3444383f3003a08f46ee8e570066381c661836b08c216040788dc7002e00c40328025004e26b40048a3d001e00bc0d2803f14ee362c088800d00ae270c6f2822d006d00866d0883f004100a63808a3c803b2904661815a8013007452180090036) (ReplayFast.packedGroup 2 0x28f400780011482001c00180d904e628f400f8019002d000e52080010006074406c89fb002207b2001ca410002001400381d101b209cc044801b147e000c00989fb04c606ac51e86950ea60a5430785ab082200745208001033a221406c827303a2098c14a89fb0ea602240098695147a00540b781ab148e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000400000a000000004000000088000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000400000a000000004000000088000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000400000a000000004000000088000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 91, 122, 157, 159, 182, 205, 218, 228, 231, 235] 0x8900400200000400000a000000004000000088000000820100000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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

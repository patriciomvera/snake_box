import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1887092ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x10615d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x17a2c45688d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c61847)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43d85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18bf102ae)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x104139) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5b036)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be3746d89b)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15787e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6785f)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61d439853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18ff1862e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xee19c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf617c2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1c61cc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2d44a835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x188f0a2ac)) (leaf 0x1722dc598a7)) (.fork (leaf 0x1ae1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10815d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2981b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba1542681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x104169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18c7112ae)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10d1df)) (.fork (leaf 0x15a2744680d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x17a2b44682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x10317b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe619c31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1578fe)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2644a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d632c5586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc5788f) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x85)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xa6e29d829a8543216441f429f9b5e371214ecdfb049637f214dc2e906e90a3e5b58737108d0a1e511828682271cf401fc70d0e0900f67e2815f1f8d00ee78f84231e4100e6147803b007200fc5b3803d16da2af40898b6a85330e942c94125974a0472089cb6516da288c5b388590e6e0494089428f851e2daa14bcef11e0d05567ad81551eb90a4656c8aaa85073f9c141428f807200fc01e8b6d007608b45b3428b96d61b1442142878d8a2324504426384c63fc2141c2631fdd0a062cc8bc50b1d04965b38773024a1dc2108c5a503da1652089c6c511921bbc47d8113042109f62d2859484f31edc3dd8b8084db07b42cd426596da23e461588f684c73fac0b48fec84c31fd43f9814484bf2324120425d8e762aaa12ccb69103230844084257927a24fc5c0425596ce1dc4609876e843308645b44253964a2cac5c04251925e30ac496422d96ca2164116424f96d61d0c422424d913223e2120c975147e283a11fc7eb108908ce4be814484631fac5ba42198fd60862117c59316e908b65b28a230d8a1bb2115c30b060a050a107c317041d08665b48b2f101d085e0a787e50e161c1210ac421083a051a109cb11159a2d12108c94112760522107c30f028508360938129028d082e5b4823f177208ea104c3b30762050a101d00d203906660cc8e6083ff066472f41fd833239720fdc1991cb507e60cc8e5882df05bc6b941e782de35c20f0c16f1add07560b78d6c83a705bc6b5417b82f635920e8c17b1ac5073e0bd8d60839b05ec6af41cb82f635720bfc17f1a8d07260bf8d44838f05fc6a141c582fe35020dbc17f1a7d06d60058d368367064467341b1832233920d7c19119c506b60c88ce08357043c662418b831632d20d4c18b196506360c68ca6832706346524181992e064c0c08c88834f064c64241a596ba0b220d1ca071862282a0ceca29148a282a0cdc975147e28120ccce550002395a017c119005e047a0cbc6c51409063e04b808e83132984531814480ab2db41a7805506ad061e5b3877717fa1dd20c1ccbd197e029e0538b7082ff34ec0a78d3c82f735646ad81778e462da40bb8b7282e335245d98d4a82df359c0a98d6882231b1c5b5410d9a52349c6808baf1a05002e0058d171a49002e0cb810d032233a40c28cdb031e332c0c58cbb022205c40bd817f030605bc005901b2032312a005c00b18b105be0b78c668307061c638417f830631fa0bdc17f191d05c60b88c9e82230624656410d83220614087818b031a33f467f8ceb19da339c66b8cd9199a331c65a8ca7021a06040bd8c871912320c63b811118e9043664b810d1921065e0c88185021e344c68a8d011a06065467c8ce719b2331465e8ba1197d06566818d0119d62eb46764193832631cc0a58c74832705ec63b419199ba054466f4185821e063c664410f8322064c0c2818102f6326464d8c93190e32246418c77021e31d20c9c18d195106460c58cb6831f063c0c681891955063e0c58cb8831b32840018ca2831732bc0a68cb0831305c40c28c9c82e305fc0b88c8c82ff060c0bf8c7c8307061c0c18c6e830f061c0c49019202e31220c4c00b18ad061e0b78c64830b05c40c08c8a82e305fc0b88c7a82ff060c0bf8c6c8307060c0c29017202a311a0c2c00b18a9060e0b78c62830305c40bd8c7882e305fc0b88c6a82ff05fc0c09015202631120c0c00b18a505fe0b78c6082f705c4634817b02fe40448078c4082ff002c627417b82de31720b8c17102f6404c8088c4282f7002c628417198be05be5b08c5a80172d74626400980122fec005416b80122fe4005416980122fdc005415f80122fd4005415580122fb4005400780122f340054005800a2e440034153800a2e3c0034151800a2e340034003800a2e2c003400180022e24001414f80022e1c001414d80022e14001414b80022e0c001414996c62d7c5be414796c22d745bd414596be2d8c5bc414396ba2d845bb413f969a002a09ecb35001504ee528800a827329340054137910e000a092c72b000d045e3808002822b1bf400141138d5e001a088c62b0005043e31480028213001c3128004820f000c30d80008207000c30c800081e3000c30b800081df000c30a800081db000c309800081d3000c308800081b70024306800a81b3175400440d58aba0022066c5590011032e2ab80088193155400440c78aa60022062c4a70011030e17e800481830be400240bf85ee001205ec2f3000902ee178800481530bbc00240a585620002051c2a90001024e150800881230a74004408d85360022045c191000902260c78004810b0634002408383160012040c189000901fe0c3800480fb0614002407b8306001203cc181000901de0a6800080eb05240004073828e0002038c0cd000901be064800480db031c002406b818a0012034c0c30009019e060800480c702fc00240618176001202fc0890001016e042800480af020c002405580fe001201ac07d000900ce03d8004806301e4002402f80ea0012016c073000900ae0198000805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x71671a81c4835b38c40d643219c5a06a20fcc3df03f20c84715833f1c790c861908e4a87bf38541eecdff07b737a41eccdd307af370c192cdad061336640e9c1b71b0d072e6968192836f0c4c18481d30396353469581b686130c246bc43139a320c2e6778d048307320c0c142039902060a0d9c20303660c2c80141b38366402a101c20306260c2c80043138366402201ec03d1f860c4c7dc403d807a3f3217fc2ff1f820c4c7db42ff807a3f2a0ffc1ff062a3d620ffc1551ec907f60fe83151ead07f60aa8f6283f707ec18a8f5283f705547af41e183c207ec1838e8283f70c7c74841e186363a7a0eac1d503c20c1c74041e1863e3a3a0eac31b1d39073e0e781d5060e39fa0eac31f1d19073e18d8e9a839b07340e783071cf9073e18f8e8a839b0c6c74c41998332073419f8e44839b0c8472941c583fe071419f8e42838b0c8472841ad83fa06b419f8e40835b0c8472741a983f606a419f8e3e83530c8472641a7834e07840c68d51039d069e1848d7c8327064c0ea81cd038a353a0c9c3091af5060e0d682ff030606a40c981a706490b56325804f16c90b2652f870f0fca0a9a058c2c916d102560a680b105a9023e0a68095011d0f4e0a680d10162023a16dc24502c20b6c112403f829e00fa004c009169d0c66188831903350a4e0bf829287a3104c5ea8414837b105c5d3841083772d9c0dd8bb1037904960928120819f054406743cd89a62dca1e4c81716d10f1e40a8b68878b0fb45b843c3800222420b4c16916790f060b585f481f303e45b243bb90862daa1dcc83f16d505e60bb8b6102f10ade00082b6876f24045b643b591fe2db20abc14f02ad0ece1f58b7087630fbc5b8439d87e22dc21ccc3f516e10e3e1f98b70871b053404740f381e62d9207ec0fd16c903d607a8b6481ef03dc5b240fb81f62d921a7c34f16d90e260a58036869b0d345b6438589ba2dca1bfc4db16e507060e08b66810f06ec5b340038006021a1bec1bd16cd06fe0df8b66854f053c382423984722da211dc23b16d108de11b8b68800f001c153423d847a2da21abc35716d90d561aa8b6c86a30d445b6437b8eee2d9a1bcc77116cd0dde47c8b6c86eb23f45b6437396022dd21b8cafb16e90dbe4228b6a86db2bfc5ba436b95fa2dd21b4c59116e90d960a6868686c721045b541c7907a2daa0d7c0090bf9014627084e716fd013e028804f16da193c5b3418d838e06bc6988d291a4e0d8c0d78d31021a34cc68b8d1b1a0e0634675811119d90d8e0978b64835f345c0d7436196d620fc60c884285572dac42c82aa837306e45b34323863a0c8c0a1435f81be03740a1435d940a30b4505435b9b521ef46d543598296233432e8636864b0c9464a41af835e347a186c30d1fc10d4e1868fde8307060c66042ff85fe33421a5cb6d0096016c1a8434996d202dc1448234868f37ec4118dfc868b05fc24f811a8687288c1528a0711aa05121a0cb6d069e02fc1a840058f9207940a48005028d0cfe71d817f1c710cf67048e0b1bf637f46f78bcb1bcd0ce676689431d9d0cd64078b68865b0d4c5b6428196ca03d45d580f2836b0d5c5ca8352836305cc4388b6883572c445858b80832b2d9407e8b9501f106465b480b70b8a08d20c2cb69048608f20bfc87716d505ee1408b7482e3043c159416f8eae1d640a2416389ae2dca091c14b0c6d043e0b1871916cd040608e8ba70245038620f841b16fd002e0b8832d02de05ec0c58d5702fe06c40d5800b021e06140c88d371a7206540808ced19d634a46938cbd197e03843688b648203331466c81b519d6349c0808ccc836b339c66a8ce519f6343c68b8d20835706ac67a81b5021a342a0d8c1b5021a06c46878d23001634e2196c3091b0105c66ca8d93065a360c0b88d84865b062c6a981d103ce07261848d7e8317072419681af1a46062c0d88d10865b34d40d78d171a3d06be0c58d0d1a1606540c6c18119e1062e0c081ab19ed06060d7832d066a062c0c6832503010cd60c18cc2865b0bfc66943259922197c64943219c8e001c724431f9d0a0014743431b9d26239c74a43159ea2127c7a7431386263ecc5648fb086272db41898fb115963eca189cb671f6214c47d9430d9fba0bac7ed430b9ffa05ac7ff41b3a00a002480341b1835633ec0d982ff030a335a0d5c1b10616060c0d5430b85fe3352184cd7516d61d6c6bb43079cf22dcc1768e76860b091c1108303813e2dc211ac23516d10c06119814511b2281217fcccd0172333a17ecd271a521bec37c814885f72db446a8a230c7e23e2132cb6d0c92288c13242f9829205440a342f7873e0e540a342f596d217141658b69059202bc0a342cb96d205b416542f39546306c55442f18b2a2dd205ec40d017a104a177ca5714b20512175cb170b4e2dd2171c85d04ee2d9a16fc5210a4a2dfa16ec85310a2215c5b28b67009a03da16dcba304450896122816104490b660b9823485af1ba413d80f885ab07ac04742d391b623840a242d18a46149c5bf42cb848a08f2164c235047601f4163c247028d0b1642c885d16ca11cc15cc0a101e90ad613d883e8567087c5ce8222856313745db84d684db16f413642af92fe1b2c50242ad80f6051a119c97f04650aae5b5873d0fe620fa154cb6b0d8a216439b887710810a964be88cf140d0a8e35f897f140d) (ReplayFast.packedGroup 6 0x2d9c0cf805680ab2dac0a78055014207ec5b2448181422d9423d8214845b2d94324822c88f321c41094357842a11e45b9415982b2085202bcb6705c6015a1a6c6c502522d920cbc8710649015e0ae845880ab1fd457c80a116ca1b141a140318ad216042ba858700aa120428b88e7079e0f542b485810aea161c2418b6d0bca2dac018804b006600b45b3885903f61fac57c8b6906ae065a018c5e516d60d3402d803100ae1214430818d010d12160fd87eb15f22da40cb83570375120e23d8214890302845b2447f90a2215c043447d96d601cc0d8832506f90d5e24f82a9016e046a02ac3cf07aa0d5c02a80c3028e11ec0508b6488f72dac362847b0fc21fac5b4815b048a059411181570ea210fc23e447b96d611ec5b3885906c111f6171836288f72dac0cf815902ae01f41b0885310c2088a23cc167033e055a236c09f07390fce007801308da0fcc0ab44778d9a08ca23ac1e5005e02f40a344719d6e3b5c76c83391d460c1a236cb6b03621d3c1b741e5824e02b408f41dd9b5236ac0ee81e5028d02060dc8081010d11ae10e8083044111a60bb816288cb04ac0968b7e87f30e8c17383f8888b11942398479141e23245b6443f82fe21c411e435596da0d345ed835487672dc41d98be307890d4e5b883a50b4a0f1217cc33f093e10fc507415382a6052216ac3d70801080e569893f088907ee5b586c506c1064e16a819303f505560c9815483ab080c1a941cf87ba0be20e5c3dd039d06a61ee81d48317080c0c5405384060f7402981a8836f014c10183dd03963ba20c7c20300a606da0c1c20300a6063a086c20300a6043201ec18300790bfe0c182fe87db0b541f641fd832607f20ffc1931e8207fa233c2d51ed9117e16a8f6e851b1af43608144835f170429c8497051a178c0d7445d96ca04a402380fc88b705cc0ab4459837200d40df4457853a3822176c2ed16e5115607d8b9301f10b3676682cd1d9d11460bf887116d207b4105424f8fd6093a220cb750fd62cbc1b842378fd62da20bacb690b8a05d411b443380a6080c0c7835b053d0ae651f8a1081ef2d9407b8b9d01f5079e5b2804d08e60ae20d3c4ef16e5063642c80a116c9002e10181e7034e365c219818d0015069e0d3800a8867075c6c142d59ece101c7b442039a92043c6a5418395b23ef2029c05303060b54101405396ce014c0c1845116ca1934101405396da080c029818287bb10cc2208b6c83273d147a183dd03262d920c6c18d03150ed6170841d037903ae44c8a7081cb03ac07283c480cb0194020838885cb0b9415b42bf857e0af45388ab516d9064e5b88a3908ea2db20c0c3b5076d04360c0810d0325114e027864901e91146101804f0305113e07c803301e9075e6d481d71b55112e6e88dd888930b9c1e64445926230a449944439b521f0c6d544419cc622a473243dd9e860f747a2443d841a03da1dacc01076910e61538144886f3c5c79544339cc60b0c73243698b4a0da2217c859085d0d265b485c502ea0d22161c2c316e110c65b68529009a0d3a217c737109110b63fa840b08120982215c751038d10a60e38c150775109631f8122882f0b8c1dd44158e9a1d240a24411833e050a205c7410e7a0512204c6410245101e5328b75097a2dca0bdca5502f616e45b944058e9e2b6455043f186be0fc2200c89907850bae2d282eb06d50ffe3a18ab715550ae65b2827305710fe615e82b687eb0b9c15b421184222dd213fc27f07750fce25d84b902850fc6248845a85630ac45b943df96ce09cc0ae81b887bb11e45b843db97fe2d94027833f01ea0f660508b7087af297452f8144873f297445a83c2867f0cfc23a8b70867f28945b6432596d61cdc428836e84272dac3a686cd038d05ae510816b10ca084a190cb6501fa2e7c07b431f82e60f3218dc09d01f10c4e7ba8f8483f73dac7a381fa861b3c8c79a430b9df63c3a184ced31dd10c1e7538ebc85f30c8418d422b9c02385a0fccdd51bd506de0db8dc483a736246d041cd9b12366a0e5c1a9067e3b520d4c1a9063e3afa0d4c1cb035207340fc8e6a83970c1c75441a9839606a41ef8e2e8397072c1ee8e188397072c1ed8e028397072c1ec8dec8397072c1eb8dd6839706dc1928dc6836f063c1848db0831f06dc0e98d9c829b05340098209031d06de0e581b71b1500de007800d029601941158036859b0e7c4a2894b072a0be2002c7c303ba0012089c14f14be1fcc08942958bda0a52134c5ed04d105f62f6817c83a317a41664181830207420c9c1811a36064c1898d2e839706040e5830b1a3900f601e830c87df3e347d043ed9ee23e021f5cf1d1e5d0fa67648ede87cf3b2c76f43e59d963b820ccce2503310f8e6fc8e0c87c337e4707400b801636f20f3c00b1b75074668d81ca830307440c08cf283a333bc68441b39fea06ca0e4cff51ff1062e0c58da4834f062c6d1400b8316002c6d3418d834e36320c5c3e10392079c0e8818d031635521f0c1a71b210d4e0d38d8e83673fdc0d942639fd2098a186cfd706190c567e98352807b3ebc01e42ff9f560bfa0ffcf4d03fd07f67a581fc82ab3d240aa83151ea905560aa8f60867f3aec18fc3071d49078673981e083ab39c40ea41cf9cda073a18dce6903990c1e0fc831b063e399c1838e7a863f0c7c744431b86363a5a0ccce370331))) (q (q (ReplayFast.packedGroup 6 0x4860ab815d16ce057c090842902fe21c40c2415f81c214cc5b940e396d6038c0af8b6b06c2078c42b8b6707920a520afc07d0429001e0bf800681230d34367809301220d5c016811c82b72dac10082e3047904e658a8b0481c71f8403e821481b3066c51f80c991be0c0203bcb6b16ce077c1dd87e108fe0d8203ac08d006217945b585d90bbe15a42c085750b0e161403a851701922d9c0ad821501c601d403b833706660eca03bc07501922d9c0ad8215083a053c5b5807708ee1b1436786cd0d960d340a7814516ca239c00b800f158e226416a824d01f6013c1ba83b3034a07441958329121501de0648b6702b6085403a88e7029e01dc5b5885909120c7a03bcb65025201d40648b6702b601dc20e88e7002e003c0a78b6501b22d9c5b288e707fa04e403983cc8273107c20e815b002e053c5b5815708121204244821f043a281c502809304520cfc09c8a2101c22da41d9815f0fd622a40d28429059e04fc4368269170220ac13340d981b22b1c5b58073021e0a4c2148af715da2be45388a07067e22a41d940d982ae10242408489043e281c502833f093e0ecc20688a9034a0b3c0e8817d06560ca417483670236089c06c817881c72db402480e316d6216439b81fb06c61fac1498b6902e62dca071cb6b00922d94239812901c61cdc5b583b906c61fac0bf8b69016e08d40b98b72849b0cfc50783b7120d031e366814f0d9605143628b650d9e21741ab844f009e0cfc563824c80ef08545b583fb080601dc024831880ef2db44738b6b00ee1b340cd407792ea053c5b5819b0d9e1b2c03b802f07ae05140bb817f018e093c4e0821880931b14367834d0091050652e80c680ef25d436286cd0d962d940a283d700ee0f0c44f82d5028108f65b5843f06de1fac11ccb69047a2e9411c416596d610fc192415b82ca01f60ad815700fa087a0b2cb6b0fc205941498324819301d447383f301922dac3f0885303f5032621681df16d61f840a780c916ca011c5b587e108fa2dca064c0c908ee1b3c36686cb069a01240a28b6d05aa0bb41e6442d82b2096c0ab43f396d60eec0ae8b65043a0b8c5b581fb0fd62da422d8b7287770574139821c863f1b145118a06852b05640ab427196da11cc218424f91720c7c5b9423785860f12063c8cf080101265b2804908e603ea03bc8b9079901d65b580c700ee08dc0cf807516ce1d440f1821d10ba07d41b14237818e01dc0ab824f02ae2dac138885910a221745b2846b021e085455b829514aa2bb457c812114e2038411b88d31152281c19f8352852b0a4c214427196d61d0c1498362849f05745b341e396d61f84428836083bf077c0f180e081932dac14983bb10a609c423f407796d601dc1278851019101de03b807316d6087c10e807d01260b8c10a80e101922d9c13981e316ca0df40258b6d03f6234c5118294849f2dac3f083c910ae0d82064cb6b0e860d8c0d88b72818f2dac063807300ee03243f58b6908b62dca064cb6b0d8a2d94204807700e60fcc5b940c796d61b340a786cb028a1b1423b80c7033e01d45b3875103ea03245b28af70fc21fac090821f16d203841228215046e233c20082ed07990326192836f10ba0872063c157085a2dac20e80c705262dac3628b65049e2da405b815d021e056c11c821504020d5c55b80c8885b05745b343c980ee01cc1e4440980ee01cc5b582b110a2215c1e4c459037e01ec10a42b184f6087211bcb6d073611cc024835083eb05fc4388236818f1b145b2885110ba07d4366814f0d96051447186c516ca1b3c42e819501f20c845b6833f009e226406341f588d60832064c04f04a9031e55e8376811b00c42f28b6b0bb2177c2b485810aea161c27e84f503ea2d9c0648157083e031c06d8121052610a436286cf16ca1194158808d050a02445b4819704410ac65b581010e6e0dbc42e815b05620c82063c0e1018e0dfa158c02d04290a5657c8a06852705fc438823787922da20a0cb6d08e60f12090c7e10fd62da40c28243011a0882071c85d10b203cc0248b6481b32dac0bf8289019708dc21440c983ea2d9c00b814f16d601cc06481f516ce2dac3f0885102ca08540658b6b029e2b2458a871709061202065cb6d0a42050424284808193087c10e80d900fa0b8c04980c908ee1b1436786cd0d96051421a848716d90326244848b01c2032c06380c90a420d7424f8215083a038c5b5865f11920d8439b87f5085a102424340e383460cfc51183b316ca22a40d2820d059e000c14a80e302020484092829307fa0ac2245cb6d0a420382244cb6b15f208cc3a083b8890f233c16a80e1018e0bb41c2443596ca148416f847308ca10d407d8049028d12163628b6489071b3436580eb828a0f5c075448196d61f84428836084d7233c1e14197832e2daa0b2cb6b02ca065c5b4425b842a059c5b941f584b614a45b6852302ba055c0bb815d16d603840ef826b043a1f845b981b1064a07d40e0828b04e10f2605b823486af1b14367834d01f909c60238b64806313fc018425b82b20d5a0fac0e103be09c40e0804716ca1b1451188530446090c12d8b6910e20f2457881a2828303840a0836100ab2dac36286cf01c201545b5802d0642024c046832510e22da40fa85bd016e08ea02ac10102fe0c92018c5690b0215d42c384810bca2dac0188055031a) (ReplayFast.packedGroup 6 0x33a017c491005d0c361d28b7086032b6412e42f781420872172c3a916e10b8e326837685b32dc41c78ba307310b561f183e11bf637f46f98de717963792163cb1514e107fe06b83b8839707fc16341ad835a072a167c18b1b710b1e22f83ec83c3117c7be41a983520f740f08eb4858706a4758427b83523aba13bc27716ce09ec4358b6485432d94094804901f505ee203817a80cb034c032414d92f60e7a006c00d0299075e18e81d6806300c45b64295861e12cc1fc4153928a0bdc4a58152828325f40a041378c8204da149c42916d5074e0ea81d285170c6c5b242698156047a133cb2f06d9096e3f0836a849f1b140fec8710fd610ba0ebc4b305c9063e79d81fc83072d9402180fa82231c3c15340d781ae04445b240638306063c14f81d71b2d01860308063044109365b2809b0329055679384671e6e0552010cb6b004200641b183b902fe307c05880ab16d101be12681c680db01b4038822080d301a40378220849b1fa43f38144826b34a409a8d26847f23740c842379d9a2f847674193861a064a114cb6b0e6e21c41b7422796d60d8c1dc817f183e08ea0e8cb6703822e5c0df41b596d6071c605836e825f04bc37c8b64834b11545b240c38186051a0cec19b181a09020c8ca0f181a28120c2c245058d05e62d2859a82e725dc3548364825b2dac0a282610d96071a028c12b025a0144106415f9c160cf46f28dee82af12cc1fa41238cba1ce431e8122826f1ce41ac4121867e288c1aa40c996d2171416c409381922812048cb6d065a2f3c1a8405781660e32024c0d101a6050a003c14f16d615d42c3804900e6001c57c81850465001e52a85850b0e15d42b485e516d6001c02b8049012216142ba856916d6001c024814f01261b34365813702b20512049cb6b0fd621c4214815d16cd02465b48091029e1b343658137028a0562048c09101b6032a048c121029e02440bf8b6b02b20984049412196e601cc0c8405586820152049c42902ba2d9a02ac34b028d01262c28569000e053c5b58575009211dc36686cb026e0f5c0a281588093015c02a85810b0e024c28d804881272d9c1398034809301245b9403596ce067c01a405580ae001c2f28b6b0ad215d42c3858516da04840b9805502f205745b3405596da05cc02b8007029e17942b485810aea161c2c2815f16e206740a7823316d62db4090805516ce067c0ab814f0466024c5b9419d81420ac41dd848916cd06160fa821282f301cc5b581f50851057e0bc81730b0a15a42f2800700ae053c0c281730bca2dac2c285750ad2001c02b812102bd06160a288d501de281a0afc35d093e068c51f81650826029c0af417982e616142b485e5000e015c07782a482e72dac365814f0d9a05142c285750ad2001c09b847714ba0562090caf715f203bc07186cd026e09840ac40ef87b20592071c2a5140e235413040778582051a02bc0070bca15a42c085750b0e1614077805715da05cc087815d16ce2adc0ae8b6716d62d9403b86c514e2038c09041738b0a161c2ba85810bca2dac0038b650ad2015c36287eb16d22dcc22d8173033e1d445b3885903ea0d8a071c7410c7a0de203ecbcf0739015e5b58b650d8a03bc0a78179033a01f419f8a2307322db45b8847b01c6015a03ecb6502f22dac362807d02ae06145b586c5029e084c11981a281c721640718489160906765b586c500fa055c575819d16e22dac362833f14460e645b6847b00ae21641b0419d940e061454f81c6830b2dac0d88b7282f32dac5b286c500ee0d820b3c4ed16e503be5b58b650d8a2bdc077807706c103be5b28af715de2bd45b586c500fa055c0a78a5d16e6116c0bc80490126059c0d88b69093e0514145835d14161b745b680ef00ae2dc20bec6cd0d9605120bcc14f16d6055c22d8177012606c45b48145066a02e43548412823304645d5811a82cb0cfc1ce416396d61b3402a415f81720d920adc2ed0379056646c83c3116a22dc0de41378d8a2d9406d80ca82432dac5b28077029e08cc06d8399067e281c09b826106c103be1b280b90d52104c0ce839881c72bcc1b0405796ce067c5b585290582051c02b836081b70b0c4548b6c81972dc41cc8b9f0761031e5b5840b0541015607780e900aa2daa049cb6b0362084a048c0e901b2237c502849f011b02dc2094007800e2dc203ecb6b033e2d9c42c836080ef21640ae8b66806b2d9c294803480eb11e45b5405590a2102c1dc404982ae2dac22d81b1019500d602681b88063030406181b4800f053c5b585d90bbe15a42c085750b0e1614018808d00ea142403b84770d8a1b343658b65028a038c5b586cd029e1b2c0a286c516ca11dc467804900e6096c1a6807d01b6001c36786c50126024417c844e800f087c3f0800704de01545b3400796d60d3422c8357064a00d4003407d81c214cc5b9404996d6055c03e8b6b0d9a053c3658145119e1b3c3628477069a01240638b6b02ba2d9c39b815a818f0d5c22e844f005a2d9c17c8737018e049408e8b6902fe08fa03ec15916ce085403e80830fc20592071cb6d009211cc071823716d9038e1eb88d907860854176825b02ae02140b1407780ea1424046803116d617642ef85690b0215d42c380e302422dac3f081e316ce0d844298b65008e01da090c12116d601cc10e82e306c21fac5b4817316e5)) (q (ReplayFast.packedGroup 6 0xa1c18f82a3093e2be420680b704562da224eca2304be06f20e8cb6b06c209dc42c82db093a0742250cb71000216142b485750b0e2dac2f284a116e2000405182bb057a2db414f8b6b1192128c57c87eb01c60c7c5b4833f095d128e14f84a7095a23245b58019094a066c0de83cb0952288c18f88c916d60064252819b037a25fc25144ad895a051a250c3c507620cfc250829516e512865b684a112fe2be425182e716e512ce0bb81f4895f12a40c244ad80e212ae0de816504bd12a65b28273008e0a02253c29f16d611ac122827704e62da45b287eb03f5129636280d716ca09cc235845d028d128619f81a307ba1b142508b64894725d45b584150946127c4fa840d038e02dc21e44a391920a1c5048b6501ae1286139846b07d912761958b6889332dac3f0836103c609dc040431d84ee2144429831d16cd01f65b8807d076110be5b8807100fa12520afcdd9085e37d40af4497803e0064056821508251256038806b0761033e21080ad024e033a115c41504550df61be8b66871b02641c641dd83ba0d6c5b343718fd60dc21f8c3a107e1124e172841d0195123e5b280a104e60c72246c1a3141e115646c817c8387058422a81c2862707bc14942ff85fe0c4c7cc433990b20ce21c4c0d30711122e5638b6c84932da40f685b1049208ea1c3c185070e0d9a032c065028512261768384851b2164146428985122da2133cb750fd6099a146c28d0771121e55b8a5514e106060c08b6c832b05fc1b7408f84ee216407a405f96ca01240a1808f00be11ac106819488f3214c19cc6c50771071670281c4866f105419b41c986723a8a0d9c1c90365116e41b81a2866f197419b43d385863b120fbc1f707a510e620a843882bb067c0ae426d874a09b2046c5bd011911660408146872f04945b4430796d61f8442981fa82933a8c5b6847d08b63b347678149060d09f61d2827c84df09bc1904315862a2fc41cb43ad9db60a421cbc3ad04f90e460bb82c886ef1694050822086273dcc1894347874a038420942638d9605f420a8346802b09dc07e401386ce0e5c1c84005800a36a2006c013002a00320d4c1070fde0dda0ccc1990351072613181c885230a44781418b831611620e2ce210389115e6da845685330a645ba421184222dd20d3c0d1034d065e0cb8b6a812b026404a4471813e033a1c8c39103090b6e16d85a500c108fe51f823e87db0fb410a437d837e2e4c1be445b9db2116a16ec2dd06dd08ae43881b4839f08ac0e7439591ba11e20a4c945072a073c0a4822b82a208aa166c443059908de22d823708e112162c385690439120e06b81c68187016c06144819b66115a23ccaa5187a2a821dfc3bf08f10a662d28298800b00146d543fb877e0fea23eced708b50e461c8836688f707c40f98142889b127c2268a0e88f302cc20644678fd606d214fc21f176208820a8c29f03f105266d48dab03ba05440a4445f83de07b45b483ff96d60cce4388332877b29541ff4157877a055a21ec87116d1046605b8118886b28fc46e8a0e86130c1c184442796d61fac1144133815a04cc21380ce88671c8415343fd96d61d0c1dc40bd817a02c20f4cab511962aaa0a4c7c30f9205220aec15d03d10da613b885903a10c565ba83ad06d106de01c81b685070c541414063886a0ff4031433d886a0ff42194309867a0c2214bc33d052d0a7e21a829e801710d40058dcd1bc5098e21e8262850710f4141445b867a3bb222cc4351b95115e21a8dc885230cf477742698e9e2ad452a88cb052106de02c8388806f050c1af8045006d04c6142813104d1014e21a833d07fa014c184843f036d07465b3816103a211560448222836306c40fa444b81422dc212dcb75162a096a223c07909bd022e0458085038110fe75b8236887b2dcc7f185c71fc910d66df81ef1b8110be5b48de71be6115a0f7cb6b0fda07bc5b4442988522daa216c8d911be0512214c1f506c510460d08410884b08ac0e7440f80720242204c6c311be048a201cb65013a11cc0d243f58d8a0fd2086c10d07fb33ac06b8cec84d725cc13542118b7a0e942d2822f17e608421fdc0b50819043668b810c87f30f0c0a243f590b20d8a1f9c10f14e10fb65b2812907510f8e5b587e106c10f8605b83da835b06b47028e1a82a73b340a98ece87bb035c19f844703450e8e1d1814287b710345f1840e87b3012c1e4c1df03750b3e10a83b5082602b40a341ad859e06b20e7c2cf039d071616781c483330b3c0cc4053859e014a0dbc2cf036d0ede5b2808108790e3e5b88147042a0b041c743a996ca011c19043478e420b220d3c1f3077e02cc047415f9c12057c1a3844a82cf059c0d38146873f11cc5b8424d8a562b245b641978faa065a071c0e30fe605f2076c0ed01d21b3406c406980d209321bbc0ed01e21cd4386872106690db60bb823886cf09241218b7e86ab080411c434d96d209140b682388483237412042cf9c5209dc713418b859e062c1a58d9e8317062c6db434b9b5236ac5e08d96867b3b9477183a916e10cde3608424866b0f5c21c41e983d212d422d43338e9e06d210dc0a104e608745e1821a865b2db41ba83db076d0cae5b588710ea2071a194c33f02ca03041e240658342019218ecb6508e60134140400d8092003218dca73184a29da030c147030a027c034806d00c2) (ReplayFast.packedGroup 6 0x2dac00180db001e14a41268b6d119200ac5b284fb177a148c01487e1008e15d42ec85df00fe022452e8a5f02fa2dc41ae836100d6127c13b804101a60e24190812b020a0d1a044cb71001e2c54023800301b600a412685e50a522db44648b6b00562d9403f87e116e629e416387170e1e043c27a84fb177a16142ba8bf30112052c02080d3036e022c0a0815905da10840b38384811705140be82af06c2127c13b82cf0116070403d837e811316142ba8b6b00d609640ac817c80ff2dac57a8b71058e1c3c1198477029601aa015cb6d063e2bd4015400f96d601fc3628b6501ae02cc19f8b71019a011c2c38b6b00fe1b145b2802916e202942088b730b0a15d41da80b313da035c007800301b61f842ec85df17e6049c095820d000e02240a180e1015614cc0ed84e3064a0df403c837e819b02840d2408996d61b145b286cb0d9a1f841eb81590942098c0bb823903ea020c044832506f902ce5b5807f0d8a2d943658b730052011c2c2858716e2029405980470b0e2dac03f86c516ca00a45b880a508222dcc2c28575076a035c00787e1008202ac192806504ee1d3c1b740b3804e050c12c814f07a211dc216844c80cb2d94040806481570ed45b2817f10e207d45b4816d016e083423a8101093e197c02c8147042a100c0ad8b6d15b2094203fcb7316d61f8402385750b0e17941838b6501562dac3f0836104ee0c1c5b281e316e600a402385850aea161c19f8b7100fe02941da8b6d08222324035804101a60eda055c1a312fa25fc5b88415014a071c0fa81b102ee050c0a584a080ff0c1c5b2804d00060b0429480470b0e02942088b6b0fc20d8424c8277063a0274042406b804e16142b485750b0e179405282590286104c003849f013a282419f839c80cb08341904035815206f2014c5e512ea28fc5b5807f091a0c1c01487e100ca0c9400180ab0bca25d451f8b6b00fe123419f830716ca00a45b6804d0fc2019419280470aea161c06b8bab009209fc04980f3000e00d4053806b00e605cc11c40ab867e2d945b6804d0a521f8405580db02fa27bc0a640ab84fe0c642158341076d01fe0148b6d00ca0c1c5b580030fc215d42c385d90bbe2fcc3a481c700fe2f3c5b8407f96e61f843a48483020e2d945b6804d0a520b7403f8263069900a603285e516d603b451f89750006036c3f0825f11920d745108a15055e02ac3a4836f109600a41eb870f04a62afc16340ab9192036c0a6817c80cb17940078b6b147e25d400180db00ca097c464835d1442285405588c910ea21bc60c89750fc2033416440ab829a05f2032c5e5060e05fc5b58c1910e201945b28003008e16142ba858716da039407380b301562dca073c30716ca0134024897501ce0cfc21a40e7860e03da072c5e5060e2d945b6804d008e2dac0bf887100ca012451f8975091a0cfc07b85e516d60c1c438817f12ea28fc246833f16ca02ac5b940cd8f2a045c1018253033502ce0268b6901ce0cbc0fb841102860e240828391046902ae5b6804d0a52000c2ba85870bb2177c5f982cb00ff083402880a90682141c1c2406596d2179451f897516d616142b485750b0e053c003848d015608ec038806b02c9003e5b8807f008e16142ba858709360294032800f004e096420c82e916e502161068047000e051c02483a880cb0c8c032407f860e2d92015c2fb058e1c3c1194029962a0f5c5824027815a02cc03f400396e209bc1838b650b0a15a42c382bf04de145c28384fb11ce0c1c5b280470b0a15a42ba85870bb2177c5f98271004e00ac014800304de00a401580270296145c1838b6516d61f842c285690aea161c2ec85df12fa25fc24980cb082a107c08883ed041a09dc0ca810080070c1c5b280cb16d6052c3f0841d083e106c0ab81bf020e040c00180e5041a02040ed8b1503562b1c0754003820205fc19280030206076c1eb840106fa2dcc1768085088d000e10a81df000603341eb848908010afe5b68473057e027421083f6857f001c052820e856f02cc00641bf860e2d945b581bf041a04443658498837f0c1c5b587e10642040413b817f037d09c62c2856904b2032a137c30716ca2dc4138826916d509662c380a5084201fa0abcb6501a601045bf846504dd04465b28b6b0fc2105408881f5064a0dbc13b83210102148c232411182ee1282052c0b3001901fe0038142808f04445b9815717e617942ef85d90aea15a42c282b702222dc418780a509f6141c28b8b6d04b20f340bb838500fe2dac000821503be0c1c5b2804708fe0f8c36686cb09410966065849d16c906fe1f1836f0d9610520d5c10f0e2e06fa0cdc1ab1609044615b8b710b0a15a42ba85870bca2fcc08882b705ce2dc2088c2bd16da232458a80a316d61f8425583cb084204444bf86cb055e0c7c0cd849f16ca103405c80b706ca2da41b0887104ee1fe43fb828104b20f1c023846915de059c18d411187960af45b68b6b0fc2000415f8307082a0d640e3814507ae04440fa44a18fc205141eb870f087104460bb811086b32d945b58361082a09dc1ac804f05010afe58a80010d9a05f41eb870f057d0b9e18380a116c90ade5b885850aea179425080a116ca0adc05182bd07aa2db424e42b7856e0b9c5b942b796d617945b884a101422d9436280010b0a15d45f982b711ce0c3c0cd8b6d1446)))) (q (q (ReplayFast.packedGroup 6 0x1b3406b86cb02fa20c419a837902ee1c841aa8452807f2c545b582930d8a035c365817d16ca102c153844b06de1c8413b8b6908d6018422783cb095500d65b58b6d119209945b283b906ba0ad4426813f0502095c0278374801f006c57680010032000c5b385850ad215d42c38b6b0bca1cdc19c8b65001e00d419f80a10789003e2b4858516d6000c5b3873706722d940658587064a0dbc13b818d08d6003c1e2403583461b34365843902ee07d2018cb6b086601d4438812c8037000c5b3800116d600c401f85e516d6000c5b387370062006c00080190b0a15a42ba8587006a0dbc1dc86cd0d9612cc21c403f96ca07ec1308408806b02841e2833f08e6038c5b6403180062d9c00d85850ad2161c5b5827710a221640c6846b078a0ec4007cb6b00062d9c39b85e5067e00045b2847316da003c00c841d042a083446481a307ba03f4226817d005a10cc1cb401980062d9c2c285690aea161c5b585d90bbe2fcc57a897512fa25fc57c8aeb16e2102c19c8b65014a006401a8851031a0ac41bb810f006221445b8818d0562043c052883103ea05dc03984390296050c00d83c508e604dc5b640318526120c10984770872053c219817716d22dcc1da8185089e0d5c237803906ce00c40a1403580322be44be897f16d6000c5b3840b06722d945b88af50ad215d42c3836f077207d423b8177042e0a9c08782f6806314cc224401b81b60af42458a708033161c5b5800316ce2be44be897f08162bd42ba827706de0ee40fa847702ee00fa007caf901c5000e00185850ad2161c5b585d90bbe003c5b685290032146c00d8b7100620a7c03e8035085e107442c836907b2051a01ac0190bca2dac362801b11ce2dc40078b6d06320c5c28d85290006011c2c285690aea161c2ec85df053e01f421780070286015c1b08af907ba06441d9849f01b60cc41df82ed083a2dac362836115ee1fac1e18b6904c2061420483c88063026404f8007041d006e01a85690062006c5b585e500321b142c283c5067e068c5b586c512fa25fc57c816f077100d62c38569000600c428d8b6b0032003c5b685290b0a17642ef885906d22dc403e83d9042900c65b8801b0a362dac2f280190d8a003c5b68529008e16142ba85870bb2177c04c809f000e050c0228091069e0cfc1e78031017606f44ba81a28063011404f8b6b0d8a14a401a8b69002608e401881bb10b21cdc05b82268063016c156401b8a3600640078b6d0a52000c02385850ad215d42c385d90bbe036c00d8b7101322f3c04f83d5000e050c022835100622db42948045013e2dac36287eb03fa21c40dd841703860152018cb69002608e4018814b16d61b1442c82ab06c208cc57b826102b100c60dd807b00a9006e28d8b6b00321b140078b6d0a52000c2c285690b0e17642ef829f006202fc19d8b7100fa10bc0098b690fd6010400d81d080832dac0098b690d8a030c0fe81ba8063161c2b48003053e003c5b685850062012c020801916d61fac199404196d20614060807c806b2dac3f586c5034625f44bf822a802709140094031801e2db4294809116e1004e123801307260e6c0a34019801e2db40238b650032000c2b48587000e026c1dd401980322d940d3820e803300640d3841080332d9402380490bca003c5b68b65009a14a400c8587000615a413981c300d2051c1a0833f006216142ba8241037a0b845b9401980062d94139800f16da011c2c285690b0e006400e800700be01240d08317036d00ae19f8b71042a01f41cc830300ed00a61c08366801f234c5b880030bca2dac007831f16ca09cc2c285690aea161c050846b0052035c22e802b000617945b5831f16ca028413980d70b0e15a423583ec80570594226802b0142059412f402b859e2dca014c5870ad2000c2f28b6b001e0c7c5b28273014211ac1bb8585140e03bc19480710109009e2348218801f25d45b885850aea003c1da8b72801f003c06d802916d61b1457c802704ee0d82013c5e516e2003c06d802914462dac3628a09093e25fc57c897d0006161c01380350aea2dc42c28975092e001c02380990286052c208897f16d61b1457c897d018e2bd42c385d90bbe00e40158b6b03be02341158b68805707040878207005500d616d822b16d1009e2f28975001e036c014897f16d61b1457c897d0aea2dc42c28a231412127c24b80030ad2161c2ec85df053e121423583530762043c0a380c503be009c20a842b03ea05dc19a8336804f051c5b586c5018e011c2ec85df004e2dac291836704562da2013c1bb005a00e40198027068a10540e3402b96d608ac1b6843880532dc400185850ad2161c5b2827301420ddc249846b092a0212007c97516e22bac57a8003008e16142b485750b0e003c2f2897516e2000c02385850ad215d42c38b6b0bbe0a1c24f8a43147a125c0038b73005625fc5b586c515f225f40638a2312ea2dc411581fb082a0cdc5b48277036a02dc046817f03ea1144124841b02ee090c19a82d1021e29a4014402b96e225d45b58aeb15f22bc44bf897d15ea29e418d8abf1586043c11581fb16d209dc427808d04462e04211802a801f2d9413980a1001e069c1dd846b07e610440a18049049a2b1c020806507da00d4249402b849605a2014c00f16ca087404c8411028606e402282e2801f09cc17b40038bca) (q (ReplayFast.packedGroup 6 0x8e58a802280b70bbc0f4405996da14a4026834080af02bc238405185d2126c20c404f90e20a3a025c33d00c62d9a023cb67008a0202020c28d16d500fe23c8b6a80730c545ba403584fa2dd2011cb7506e630ec1b5401f8046007c0ee4033809a0f7a018cb710582107416c402f94aa001a016c0b7005d00ae52a825a804b00945b8402786e22dd2012c2bd078900862338b6a803b17741e0401996e216a421d846c802b14a4048400d801a2dd2009c1ef0fd61f841128b68801f035c36281e6801b099c61f8440800f2ad4179400396d6000c5b38737003216142b485870bca003c0d181e3067e2dc40038b7100062d9c00781e3003217940d18b6b0e6e16142b485750b0e2bdc3fa87f30fd6004c0108027085a2da45b6810f0652059418f80b7026e087c0128b65001a00540a2400785260ce41b0817f10e22d9413b818d16d20c141bb846b05020e741e28007005603045b6818506ba00b424f8118802b091400e8184801f00640018b67001e2dc45b586c516ca1b2c3668473088a2db44fb8034801f00c40038b7116d61b145b280d700062d9c2c285690b0e003c5b88b6b0d8a02845b2400f801e00cc00a82b3009e00fc5b4400f80062d9c5b58b710d961b341eb8717001d00ce0018b6716d600040be8033022500c65b88b6b0d8a2d9406b800316ce1cdc2c285690aea161c093809d05160e7413b807100ce109c11d803102e2012c0bf8af706dd00d60c48abd060100ce08b81150041009e0098b6d00062d9c5b580a7014208b2009c00316ce00842b487170b0e00d401c8b6b006a1fac5b485e500062d9c0108569021e1c343fa842d0b0e1c5c01980190b0a15d42ec85df0d8a06440ce81a3093e02dc1ed82ed00820f0c06d87370552089c05e802700260482020c123028900e65b28171008100d65b585870ad2000c5b38021021e1c5c0198585006a087c01c8b6b0b0e15a40018b670042043c38b8033084d00e65b48247000e07ec1228247005500d60018b67004215a4087871716d6161c01980a116ca1b141fe403384ee063410e402180422d94050800f808e2db40108b65001e00640018b670b0a15a42c38b6b0bca1cdc025804f16d207dc1238ac7006a2db45b38ac716d61cdc3f0885102d60c940f18b150066058c0ff837b10ea1b2c3be8335119e226453d813d04f2081450a832d0276283a01ac2b1048a0dec12a8641006a09841dc836f0d961df419a403596da00640018b670b0a15a42f288cf1132050400e81470652283c0c08906803b00740038b65003200044678049028600d401c82f90541013e0cb82b1084d012e0018b67001e15a42ba8587043e00c40cb80b716d1011e0108b65001e000c5b385690aea161c15b80a1008e087c067800700962da405b8030808f00845b2804715ce11cc2b4800316ce1614027807107ee036c243404f8b0e00845b282b700062d9c2c28569000e012c5b482450055012e5b58b73052a01240a18043058a109a023c02116ca11cc2b4800f0032000c5b385850b0e2dac01982b301420ac41e2842f057a001c01f842716d100fe5b28245007d01065b280a10b0a15a45b587eb16d209141238007005500ce3f0813880572d9423983c5057a00fa010cb6b0d8a000c5b38859009615a400c8b6b0bca1b140018b67055601043fa834316da1fac5b488590b0a15d42c385d90bbe05fc41a8021000e011c1138243048a004c0158b6b0d8a2d9c15587f501b100ae22d80930056127c1a380270a420244019820e80971d0c1b140478fd602dc5b4404180062d9c5b58743067100fe0fb839d078a050c060814700720a82018cb6b10a21f84213832502fe08ea012c02104ee01b2007c00f0032000c5b385850ad215d42c38b6b0bca17642ef8737004a2dac0018b670e6e003c2c285690aea011c01f80a116d6108405680cf092e091c03e83b108322da45b680db05da1fac1358030807f001c0248014804b2d94362885905560aa419c803f03fa008421487f516da2da40038079016e089c12482070026090c03e841b042a0b7c0128033093e024a019cb6d004e02444738319140e0fec09082ed0812036c1fc4027806600b408d402596da083c2078142802b161c2ba856900062d9c050804f008e02942c285e5002a0aa401a841d00fa0ec45b680a9095500560238587014a02840018b670b0a15a42ba85d90bbe2fcc0f2800702860054012812916d602e405b8b6916e6065c213887104ee11ac10682cf00a20b8401340258096010200acb6b0e6e047408f8025016e2da43f584270672005201ac20d00062d9c0038147028600e402c80fd024a09dc01a404f96d61cdc03c8083047a09dc4288220809710741d880a90831011e050801900062d9c2c285690aea161c5b5849f174e11141e2839d01820964069804701a6006424f8b6b088a2e9c050800316ce1cdc2ba85870bca00fc464844d0096042c07c82d701f6080401c823d00f20852025c0d301420104080802501f5011e5b68043011e109c02382a90216060a023c0410476080407f4041825208340588083032e109c13b8376807f2dac36282ab06721fd41a14035884e2da200dcb6508e6010c140400f800200640018b670b0a15a42ba858716d6179400d8aed001e036c15d82bd01462db45638b0d160e00fc1328b65089612ac1e58737006a) (ReplayFast.packedGroup 6 0x82004cb6d04d22daa000cb71000a000c5b481a900322dac3f588710e6e028400f824f06de2dcc0178029109a035c0be8477000229740598b0500362c1c22a8b6d158e050444c832d1212241c004825680072dcc00184b103da019c5b8402f96d61fac43881c6805b09cc0b0801305d6086a013cb7514aa009a012cb7104120092013cb750032009a015cb670a5200ca014c27704e608a45b3402396d621c4010c0ab16d5007e5b5885b0451001e5b3827316da013429480330102001c0dd401996d600645b5874f184221c4010801f038e035c0f38b70803f033c5b3401984d22db200acb6b00320054172802a80332dc41d28015802a2dac5b481970faa1d3c01f8b6d10e22d9c03f81e716e100565b5809516e62dc400a80af16e900561838b6d16e2033c2478b66801b1044045400b862e11cc049820f012e03fc09480b9071d001e1078054800b00145b88b6508be00545b985b9074a021c0318b6a800b2dd400f800512ea2d9411f400596e22dac002874f00d900160038023000a003405e8b72800f2d945b58029001a2d9c5b9885903f607bc00c8b7316d600340148b670e6e2d9442c81fb03de032c0bf800700160c445b48069018100a60068b69000e2dcc005815d011e10440478036801b2dac00f8b7512ea0032011c01f00462daa005c2bd0015007e00f8b7316ea2d940148005004202f2014cb75060e2d9200fcb7316e202fc5b48b7516ca2dac3f583fe803b02d45b44007800e00745ba8b6503da2da40f783fe803b2db41348b6a800f2dac0038b7516da09a200cc2e916d217141a680b7092217742f18bdf0742020c028805d0836107c14d838b00522dfc142820a80170eac0eb400796e22db4003801500d6002c5f980b116e500562038a5501622dca003cb71002a2dcc01c801914aa2db4469800680332dcc2588066802b2db45b28b6b16e62ad418685b902f6005401a8b70802b16e436288d3061a288c152807716e205bc04380988017000c469802e800b2dac0028ad90e9e0e52002cb7316e200145b28b75074a16942dc845f00f100165b5800515b21d3c1ca400596e601945b48b6b16e200746cb8d01019e3614038802d1dee37440378dd9013a02940af80ad053a379c6f78e11035a029c01d8f0b086e002c0cc8073052e0fac5b28053002a3ccc0c781cb003209a4751804b1dfe3c4c0aa8d17000a007c18581931ef2033401e402d96ca01045b5401d80ca2d945b58053002a02a200cc5a5000612c4136401596d2171405b8b71052a0c44230808d035e023c1d08491005a2d9c294815d003a10441af814300be01140c281bb00fa06ec5b38b71013600541a780d501b6006446c814c8033026c0a58b7116ce007424883a104c207ec13b8047013e0064098807a80fb031c20981db03b2038203dc13316fd00b65b488590e6e032c0fd817f03de032417a835f005901960108b6480a72dac1348b6c807b3e0c1f78f871f3a00f40d982ff00f5012e75b8ea31d563b045b4829d1bce3744044814900ca030a002cb69053a379c6e88d0116ca030c21284430096001408482fc80832d9c39b8ad9077a010447088db05a60984089870d036a1df403e401f9b2e034c00f805281a73adc6cb8309059a014a067cad914aa237455b825c80df027403740739d6e0fa40e48072819b07847c5400b80160b5201ecfcf007901ee7e78282809f013c5b5402980f600a2065c3f516d501060208b6a818b03145ba40b583d602d2010c02116d50076293801c817b0a2405e40a79d6e0f4c05340899d5a3b0404440c78742124416740a7875a0724053402396ea1f84011408596e207c4104808481371b1404d40a991ba0672053ceab014e02a2062c1ed0421016e3a7805a802b00545b6409b92ea026a061cb691bce0a740e74083842a0e8420c405380e205442128eb70612020c029409b9446026a060c46107e102e61d383a2800b012c0a881350009028e05c8b6a80df028c0378d84817f0ba42e2849b07c102a61d680a9087e3b0205ac0b5074e0e32020c0f102061fd402040bd96d202dc1a48bc302e9028e051848108ae0d2c03840bb96ea16e41d28299015e10f418940b990b20a3a059c3a50b7211ec04340b196ea16e414c402980520e2c0c2402980520e1a057c5bb03da021a056cb691bce0a746f781c481571d3c0e340a99dba0a42053c2c31d8d01ce13d8072814b062c6ee400b8316002a025c04b03f1028e08681d2813b04340ea406180c22daa010c74f004100ae0158b74811f0374047407980f22dd202fc0df00bd026e46482b88133234c55140958e9e01b2049c127013a03fa048c20d01fd023e1d78094804321c4010408d96e20e84018408b96ce0b042948458811308dc23e4057848e108402b40878b4a01e400184b10b3500960128b70810b2dc4012847a803b16ac13a84630039020e6948d27026a04bc0a9407f81ae071a033c3a500cd01f65b38ab7030d0096239802480f70e0c014406f9b2e0d6c037407985e22fcc117407794460a8a039c3e507ce10fc7624071821a0732037cd9f090101b656c839480d7234c0034069816e0322033c5b902f101961ad8b66804b2dc405085a50049018e46e84048047008c5ba404796ce2db4022804700aa021a030c87100dd00ce0198b6680472954011405b95b2016a02fc327036d))) (q (q (ReplayFast.packedGroup 3 0x2613b8273009e2d9a003c0a108e603fa001c003003e2d9a001cb7300122da404a800f02ba2db42948005009a2dc414a839f003e001c00182e5006100261188022800702845b3827300060124009808106560074208400796e200545b3827316da0134004802716d2005c003830f0a3a00ac024800a800f02845b3827316da013402c8431041a0af402b80ff000603445b3819f000d005e050802d16e9004600880170049000625880010175007e0678b74803700040624019800202c2009c01316e9003e1348b74801329545ba400180022dac04a400380920242000c00100122d9c5b88b6b00062da443887eb001e) (ReplayFast.packedGroup 2 0x2dc4000801901ae1b34003805b16d900363a78b67012a2dcc258800910e2002c5b8801903de120c03a81b503ce016c5b6400b81d2040c3658060801302545b4801b16e1001e042804316e2028423981f300222dac0f68b69178a07bc438800b001203d40038093014604a41d9800d16cd002e362802901e9)) (q (ReplayFast.packedGroup 1 0x40028b66800300045b680068003000c36280008007123c5b840018002000a003c001001d001600f800196d602545b984b10012001400687370016) (ReplayFast.packedGroup 0 0x16d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008108000000080004000000000000010008000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008108000000080004000000000000010008000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008108000000080004000000000000010008000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 87, 100, 158, 175, 207, 212, 219, 229, 230, 235, 250] 0x400086008108000000080004000000000000010008000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)

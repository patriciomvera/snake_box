import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1762d459893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224447889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee19c23827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca38c62865)) (.fork (leaf 0x11419b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1141bf)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xda1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a29451825) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a2544681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239452865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x102131) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2d452895)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x110a1f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5b036)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xee1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac71863)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023c460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc59897)) (.fork (leaf 0x1021842f821) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda19416825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c6588f)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44a835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5602c)) (.fork (leaf 0x1722a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea35462895)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10316d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bd)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x19a2344580d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239471865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x105147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c470881)) (.fork (leaf 0x10e1a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c159) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1141df)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d452835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1b434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1622a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1b43584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1762dc59833)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16228448889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c668c9)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44680d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1be17c2781f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x1a626c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10f1bd)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1a432825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6704e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e29c4b837)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10614b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xee1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11318f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021e42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c64859)) (.fork (leaf 0x16625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62f45d89b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b23544a855)) (.fork (leaf 0x10e18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x10c15f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1161bd)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xda19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1722844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10f1d3)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39471865)) (.fork (leaf 0x10f19b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d5a230c9911316099a22fc5c31322251a22ec43d08b7157429344578ac22c545ac444f940e113a22ac3fd07c6114e1d083a304a9114620f89df089f282c133444d8aba157c4224427829e05441324425961a2bf42974423935626bc131442193062d6a20fcb5d13b607ec4ef439f87320e5412a439d873e0e7412a441d86fe0e14132440f9ffe403a190c3211c9910261908e4a880f0c8472443df8642391a1eec3211c890b2e1658d6287b70b2c6b043d98596357a1ebc2cb1ab90f461658d5a833f067c6aa43cf833e354a1e6c19f1aa10f2e0cf8d4e8793067c6a642d385a634da1e3c2d31a690eee1698d3287730b4c69843a985a634ba1d3c1371a4d0e461868cce871b0c34666436f861a332a1b3c30d19910d961788cac86bf0c1464e4359860a326a1abc307191d0c3e1838c8c85a331fc18782d118e10d4e1878c6c86a32d2c3a0434d969e17b217fcb4d05fd02fe5a680be86930fd41f1434196ae1f1c5f787c486771f2c39a879a8673051c5a943219c8209cc721431d909a213c428885304ce0c264cf89a316d907f60fe8b5686071e6c5f2879885f7329465380b38c6a02cc5ae42d39a5609c4696419f9a92352c0cec19d0e96067c5ac419d833a2d5a167cd39174e34ea165cd57053e3562163cd171a2a33a45cf4137826e34446804137862a04dc162c30d19a20c2c661830919660c14651830305960b3c16982fb058e0b14806900b18650b161628c40858f0b1c62742fb85f63162169c2d318cd0b3e1678c7685970b2c64343038606325209bc30d06160bc4182830719ca339c6698cd5199e32fc6608cb5195e32746478137059b0b441668c6f18e231ac62f813118b904de63f8c79026e2d4a18ac30d06160bc467d8cfd19d20c446708ccf19820c4e6568ca5171e329a188cce919a62e6466a430f861e316c1348c5c861f0b3462f430d998a09dc663430b85e20c2465842f186160c3417882d1059a32046418c7b18de31c46358c5f025e3172186c30719210c2e1828c9e86130c24183830319250c261828ca0860f322413a8c8a860b325c1378c9886070b2c1788c8485970b3c1658c74859f0b4c1678c6485a70bec1698c5685f70bec181900b201230c2181c2c5187d0bee1638c4c85e30b2c1688c7285970b3c1658c62859f0b4c1678c5485a70b4c1789009200e30ba178c2c518790b4e1638c4a85a30b2c1668c6085970b3c1658c52859f0b3c1689007200a30b2168c2c518750b3e1638c48859b0b2c62882cd059e400c8008c28859f0b1461b42cd858e3112165c2cb059a40148018c2a859b0b1461c42cb988e0b1e5a68c42858b2d2461a400b80122f8c00542c380122f8400542c180122f7c00542bd80122f7400542bb80122f4c00542b980122efc00542a3800a2df4003429f800a2dec0034277800a2de40034275800a2ddc003427380022dd4001427180022dcc001426f80022dc4001426980022dbc0014267969e2d2c5b44265969a2d245b3426396962d3c5b2425596922d345b1425380162d1c004425180162d14004424f80162d0c004424980162d04004424780162cfc004424380162ce4004422f80162cdc00442299662002a112cb1b0015088e576800a843f2454003421d9226001a0fdc911000d07e6487800683e7242400341ef91be000a0f6c8db000507ae46a800283d3234c00141e791a2000a0f2c8c900150776461800a83b71d8400341d78ebe001a0e8c75d000d07363ad800683931d6400341c78eae001a0e2c755000d06ee3a9800683631d4400341af8e46000a0d6c721000506ae38f80028353198c00341a58cc2001a0d1c65f000d068632e8006831b196c003417d8cb2001a0bcc657000d05de32a800682eb194c00341738ca2001a0b8c61b000505be30c800282db184c001416b8c1e001a0b4c60d000d059e305800682cb182400341638c0e001a0a2c605000d04fe3018006827b180400341398bfe001a09ac5fd000d04c62d48002825f169c001412d800e16940024129800e168c0024125800e1684002411f800e167c002411d800e1674002411b800e166c00241198006165400041178006164c000411580061644000410f8006163c000410b8006163400041098006162c00041038b0a002207fc57f001103f6289800881ef144400440f3884e0022078c423001103be210800881db0c4c00240e7861e001206bc30d00090356185800481a70c2400240d1860e0012067c30500090336169800081970b4400040c9859a0002063c2cb00010316163800881830b1400440bd8586002205cc2c1001102c60d88004815f06bc00240ab835a0012054c1a90009027e0d2800481330684002409782f2000204ac1770001024e0ba8000812305cc000408f81ae0012045c0d3000902260688004810f033c0024085819a0012040c0cb000901fe064800480fb031c002407b818a001203cc099000101de04a800080eb024c000407381220002029c089000900e60438004806b0214002403380fa0012016c039000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d744ef8c1713c117fe04f80b1091117e64ed8b5c84fb09f413245f184b62e2c12f45eb8f7a2d5a2e8c495030e11ba2a8c48d175a121a037c06f0bd62d6a290c71b0e3a2db227cc6270d7d13be3f787eb16d913663f687f316d900d6594803489833f447e9855115fe2d721d5ca1d142e099a09dc54f075902e64308b6c806b009c0128035027602e4077437593f62d7a156c461128905361ba8b5a829736846db41039bd60a046f640f191da099a077c14b16a502e609d803f008200f401a80530072010c13a802b004a009c1348b2515a2223c15680b9017b1dac2ce40b98b462d8444784df16a605345b08ad10a0213e405c85d116b6106c0f440b989662b440d08b5f0a0229642d680bd16ba15ac059810304c613043b2872d0e62136421684ef0a820bac23584690922134c05c8b6b01de03c41d544f989662b445ac86bd09f21afc45d85f10be605d42b085208be32b442f842ad804e00f401f8b250056010409d8035008609d40128269055a17fc2c9cad10b3d05b63b38880817b05b42c940b9817202f412b45d183422d7c2b58a5911c617e40b982668ac315845ac44f989662d7c2b584f914b217422d1c5a316c107a65af81a103d224944a188e303ce099c0b989fe8c03278c5ae45d191c617442fc45a1885a16822ffcb5716c2137c5a9814d056e2b442af84b283d307a40f689428bfb28045fb89fe8abf2d7c4478b5914b215ac2f884f90be6190c2fc85fd16b21db4402855f0f2917f6131866f0c3e1afa2fccb5f11f607a44ff44f9834213e435e45f38346063435e45f188c2247c4a245ed8e5e1c9a2ebcfbb057a3ef22e8c17504cd0ab609d8035004a009c5ab82ac8b2b10cc29842ad96a60ab40a6451d829a2d4a09dc13b0ba1128e13388ed13c504ee251803f004e00f4021851d0276010413a802b04d22b442ca45ad8ad618bc31384a711da16b413382630f961d943cc45ad8ad618bc2d6414796a62e440a345ad8c4e129c47682630e52099a2cac50f111e1d9c2d6859d16ba16542eac3e5179a0f822e8c13b00a600ac0128378817702ec5a945cf9dae3bb22d2cf4f05763d42288cfdd0b49128e0138025005600f40218035008200fc09d83390a3a014c13a826916a602ec5c8837909460f841f28bcd16ba143c44786bf0cde22d45688b590a02144425382630e9206b4424451d8a3a173659285bd8aee2d8228ec025005604ec0298379004e00ac01e8041027600fc5688b2516c22d5c01a8043004a09d4134851d0b5f2b44287891f128a262c447859f0b5a099c5ae817d0b5e19cc36045b590922d622d9c4330a5116be1cb83e08b5b223c2b584a711da18bc31385ac8a3b143c2b5833916a602ec15b8b9116b2223c25186bf0d7a0f84337839716ba129c47682630eda20143ca851d0abd16b613182670eda16722d5c4a704c516a65ad850306e9169e4da89bb07c1159e2b38fe68b4b159c7f243b387662d722d1c42d0b1516862a085308b3f223c3b9859d8f2e07243ca41a18342166c13344bd949228e41f1413b807e0104021802b004e09d41348b5301762c945b084bd02761194594858989be1dac568888f095a1e5c0e484b309b32b8c2c8446596c215d45b084df15a2223c3b385010f2e07242598b5f14b22d842b584d90b2610cc2b584d916c22d7c2c488f911f6099c131862f03562d742a1858b072e2d6445684648b37136410e89408b2b19cc48e86c1128a05f4230459396be187c0b7826711f227fa2c8c91f0ad6251455f8461035e07ac30f82628a47151c29644bd96a612cc5928b6116a602ec01f8041008600f4015802704d204ec29180430082009c015803d16c200fc2ba84df15a209d4134843d16be29644478767097a1afc35e85010f2e19bc0e484f90b1223e447d851d04c606b42c58b59115a2122291cad1123e1dac5718abf16522b4426f856b03d6148a09dcb53027600e401480250b1f2d5c1038bad040116365878b6c8b172d842ae84be8b132d845af89ff13f20e9422b85278a4e2ee429843b387622f0c1d944d9834213622c2c7cd0f89160e6138abe8aff1f343e88b6c89df0af427745179f16125c7c644ef899e123c27785168aa33f442a88fd28ae325444b089448ad7250c60d89408ad328645b645679fc20b047f145658352099a2b0c1ad0abf06ac4244523911e12b435f81af0a4319bc13144f58e92098a25eca59111e1afc20884bd03561d9c33784f50f2d137e51c84de89eb1e943d184f504c5081e1038b568a3b068c0e682668a231af428081a3039a11842884513931a263c5b6451184ce23b44a0450f949228e41f245018f2a30143c9446588ca2d845ac85310a522c54405883e88cb11945ac44f9834a118413381fb128113d648d88fb12f9138e2368bc308dd12fe5b08231097d137e5218a4916ba0e5c1f144d983f6099a268cb5b12fe306c4be44a3911e128a262cc01098111462288b5c89831cbc131891b11d2250a25fc5430a5d12f63ca87a10f250de65ad8379178a0dd21bcc37916b512d61608568896710445ad40bb81762d643278b5e88cb202423244ad911e1dcc24e44a98a562d82253c91b094b239c4a144a3947219cc35f40bf96b22d7c32780be893b1714568879488fb2d6c133846111f2261223bc46908e202ac249826488cb2d64588883e88c7066c24142018402) (ReplayFast.packedGroup 6 0x1974731468d8d1a39c2344c6891cfd1f8e71187ee8fbb38843f147239c3e1f72347ce1b0cb50f7641e83dd0d1e38643918e288d1f1a3c71b483d9c0620ee6f788399bb220d66e188319b6a20966cf865f9b160f461d48d768793346c1dc43a98cfe197c1e883c91a7a34641d4465f8cbe35a233fcd030cfb335c676465198d619422ebcc690ca1103e20785d70cfe3fd22ebc67d1ff9103e20785d70cfe3fca2ebc67d1ff515162eb8fb90a8a3eba2ebc5d71f85207640e8fb70a8a3eb240ec5d71f81206e40c86811e9920662d28f5a9023203c3408f4a901f16947ac480d901a1a047a3480d8b4a3d52404c809101a1974735480d8d1a39e2404c6891d0d200e40188090cba39a2404c68d1ced200e3448e8490032004401865d1ccd200e3468e7490031a2474147f38fe6200432e8e6490031a3473947f38d123a023f7c3210fd61c8c71847eb8d1e38fa3f1c4090fc21c8c71747e18d1e38f23eec4070d2a1c8c71646958d1e38ea32dc3df0ca61c8c71546538d1e38e21ebc3cb07b21aa41e6cd4107990f2e32f8d6c8773194c1eb83cb077234fa329c65f1ad519461b3865b05f60d6418783530d29106e5a9841b16b629645af4623909a2144429884f04ce194432944b3924e24ac48f84b307c105ee13881c1032a05ea30ec26f0c46187204dc26f0142026a20bc7dd082e2d4a3eeca2707cd1ef61388431030205ea32ac7cf0ca916565b085410b2917b613885ec85af09cc170842f05ad0aee15d8a1f14d91b1e5278a5900de0fa2032c06116ae018c0328b5b15c61ef227cc66f09f114be15b88be88bb11745b041b38d822fc43634187853e12540c98209030e06ca295cb610a5e2f442954147828e03ba06cc27701b11f6e3e08b568f8b1f1c5ab47c38a5e2d823dfc53116c11eee4238b588f67210c5ac47b1908a2d623d7c84116b11eae15c88ce8f531f0c5ab47a78f8a2d5a1d6c3ad16b91e9613988e08f430af457742c185822c722c0c2a312310b0e16185808ccb09dc332479193c22d723c6c9ff16bd1e264fc8b5e8f0f28045af478393ba2d723bfc27305ad1dd64ef8b5c8edf0aec536476d930e2d6a3b1c98116b51d86138817a875f0ebc5ae43b187622d721dac3b516b910a615d84288ebf09bc04d403b84d200ea3aec20316ad1d6e14f81b283ff07fc5ab408d84ea0232393c2710e4d0b2615c82c88eb30dec5ad437186e22d6a357c9fd16bd161e4fb8b5e8287050c5a945298a522d8224fc26f0c39002e00585868933126424f8b6a8d530eec3578d1f058e34846808d0519de1aa43abccd30cea33523aacf0707563c22195c32b066609523a9c0eb01d209523a8c401146a0f923a7cd9b0fa6367221bc43704a905260a48b528d2b1a5463e44c189823f5a3a6c4c11fa90bee17d8ca88cb7196c65c474b9f62142c7d947419d660e1c75a473f9bd621546f647319e0e283478447299bd6216c6f642218fc20884133872585460992391ce27056e3892390cdf91bf637ac6f68ddf177a375a38fceb313263ad238dc83f16b11c4e1f08b9707d51c360cd848a8e17114c299470996b6261424488ff16bd1c1e230865304cd08161028b568e0b0adc4568b5716a6142403581fc8e0706640cb8b59115a2d5a380c3e7178e0f8230acb5b0632104430a46ff85d2153c23446ef941228145b646e5935a26c422dc45b16c11b8e172849308d91b86174854108d11b7628181b909991b6e49485bb12851b4e3b7877504c50ade5a982b7116a2d5a293c52716c11b460c785f08d9f05140b489408d9b0ef45068b5c8d770ddc5ad46b58f0a1e1c131468388661354234466d84d216c21d3c91f1592252a09bceb307263ad2091c6b50d6e0b2c0cf86a31a8e0b4c33683a7026e0bc4185830d1a4e34a418881230cc3335468b8ca70d05048e6568cc10cc2334c68a8cb502462d4a330cccf197a33346718cf71a0234321d3c66119ba0e9c35cc2c719e519b61d382c70cda33dc68781371a511ade32f8d708d6b36146c186b5059f35cc16746b58d461ac66a183cf07b61aae32f8d6e8d470f1c35886ab1a1e1a8c3368cf88d633494357c6ab1a123402355c6a319ea33cc18886a98d2e3362351c6970cc2337a34bc36f0d2e1a7c1af83570d2a0b4234fc2fb19551a5e32d8cba8d2b2d4c63c806d18f51a3e71982b91c691a3673682a31cdd1a2673d86891cf60cc473e468996b6248c73e468196a63d0420b8f428a8b3e9c5698fa8898313047e985451fa113062608b608cff3fbc1618ff08cfb3fdc0058ff88cdb198467183910cb6198e1858cbe8cc30e34330836585f60d92330c65b1979197e6b287891acd19765af865d1cc20bf472f465d96b6397c47f8e60852737ac1498dec8cb732d405d8cb68cb3345468b86578e321c4c13346558b7e1e72329c8ed129519465208a3b16d9193e428884f08c118e6139831f0c7118ee56c8ac5157d18e617082d68c6f2b2c55f4635923e18ae5648abe8c532d5c3e0861f02d6099a310c9d916b9187e5ab85eb03761f0230dc07b00fe096a30cc08f0112096a296c52d16c118565ad841d04ca01741bc461394e229cc131460f80c60dc2026c42704ca0134090460d925a24bc131406f81be2d4a036c06f00da2d5a305c4d7086a11a2304c493092a0992303cb5b06ee0dec5c48b528c0b26744d382668c07))) (q (q (ReplayFast.packedGroup 6 0x3e6a596c78318261dd2595c4fd032e07f2591c79d163b30043cb4b1b9bd60a446f64b19863e0c9412a4b178c860dd2586cb5d07f20eca57fc8950f292bee2eb8a270a8a052c2fd83838e9e36221c0c38107062daa57bc41d05ee1d62579c18b00a2139c0f84af18e823a9c577ce891d212bb66cd87ec95d73af475f87411d122332573c91b1242098a53dcb2516c127b648f8abe90cf106c52785d48247289c43389ed1b0e268c573812293db1aa409149a3947635ca3a5cf5d086e3d7a328c74b16b63ecc4d18a7a8baf19442e485d690a7214c4f68b5c95d33ccc7988a4895cf0f5c351493392662d7256ec5bb0db607e44a24ad789f61332567c4610c0a0de2566c4fb09052b1602c8035007525964b28b58955f018c5514aad96222c543df4aa584c61b4c39689ca9547011401d4aa19322269c1bc4a9796ba23d431985f8952b2fc43004a8b816618cc1d94a87806a015e02b803a950b13f426640ff88d611a407f848e94f72b8c5ab4a7985c629d253bc94503f2250a53ac2f90efd29b610e81f306e929ae024803a82cb05a40b286bc94d32d5c3e587470f89273e23089cf04cd299e5ab87cb0e8e0d024f5c46113d52996230826711de252a4f4c9e91295298e1c4826486771f2c39a833b17d21e72530c4cf16d5297e3e5826694b709c41314a598a2e3e4a52acf811f1d29166cd82171b3919fe6f5885f1bd9152e2a582c28cfb19fc163867c94833a4475347e99b361fa46ce4a3b9b3608446ce4a3596b626444be4a279a76063c69c4487890e2f142454a259ee23e02176cb5d11ea2d241764a239b823722510cb5716b21d1c3d381d10b69287e5ab8b590e8e1eec0e887a6943b26444c342bb8346216428982bb16d9285e6f588631bd9283e0d4818d0ee927e60c5846e838b1ec40e2871a93eb14345ab49f3865e0ca412a49f196b61d8c60c842093df3df428b88bb1f063e4c4cb49ed9c9e0bac728496392c62d7a429ce4f11ea3942247c491091d2136426885293d7099c38388ed13d32fa44a443a791e60e9a279c4f3099e13324f3c6130c69214e4298b6c93c73bfc78a49e19e2a3ca24efc11f023604fc31449dd88222d4a4edc0671211258e4b189d9889e1aba07bc0f716d5274e5ad846104ce23e43b6496396be2fdc321896293a30fe41f149cf91de251a4e5c79502c61e6a4e4cac5159e2db24e2cad508bd25f64be8b5a93832ffc3cb49b99f063e4a4dac4110e251b36366826493473ec42868fb2932f207440885670e9a211c288840e891f123c5b5499590a2099a4c4c3e717920f8a3b2c7650ed2098a4c1cdc91bbd25f64be8c191305261e2e18980930b2b444a2498396b61774571842093032b444bfc9451826251a4becb5b0bba2b8c3b149758c8625be2ae8b5892cf118413388ef074d13de24784f70915259642886430f61258e5af844f04ce23e43c349618b8625140b58796927f2d643a3884f0f7524f60ed81c70f7524e64798937928605944a544a396ba11442278631094524ce227826711da1e42498c5470a5124ae26b86dc92332d744798b0b0bf1245e2e28ad5128513c627884cc922b290c2e28633112a1afa489c0e301ca095246ec2630dfe19b242ec46110ba2372488c237046a237a487c5b90cd91bfe3bd877704c5111e0de8254886f29e42238b60886b05fc0cb8760855f10d421b42a7854e0abc5b544678316139c17486ff17aa119a484c04501ca06dc01d45a18b422d82482cb610a8608d4294490385c61dfa0cac1950ec12406222844304a9238e104820d04c9238605683ac808f011c0e1803a91bf0cd419b825491bb144c42b846091b723ec3d2480d9ec63cdc40648d59e1a3c82469cee11df923467708ef6919f3ae476748cd9d1a3a8a465ce8d1d511a3e3478688919337c470248c79be2382a462c6971bb520f66e28dda907737146f045fb8bf636da1d4c3a91b251fce6bc8d928cbb0ea46c6465b9af236321eec65d0cb61fcc1ee8e568cbb1974747465b9072196c41e8e1c907320d441d8e06906b2094418c8391be5209634b87d9906a377234bc6970e8720c46e346978bf6197e4128db88bf715142bec65f1b4515161d483d187a2363a1d4c54504430ea46bd421b8fb2086c110457b95ce17ea15fc5970e85030e15f80c2845715f411542ef8af60bba33fc69710b519f634b83b99a0a0ee433f8d1c8a8b1a5c1e4c3c90cfa341a260c5450981210e2a28842903b207442148c39f0e3e6245fcf891f2d22ee7c38f96916b3dac7bd48ab9ed63de2454cf2d101122967828f1a913f3c0c78d489d9e0a3c6244dcf031e31226676b8eee91273abc762488d9d623b12443ceb11d8d220e4008e988fc738443f148739c261f8a437cde91bf921b66f38dfc90d737a46ff48699b7e3742091c1231b5d219e0918dac90b734141e4469790961a5c66d484b99ae33c2207cfe9081d211e7f48fec8d471a8c6cb46a98d463652091c6a3024636621ebc3d71af91a8e42386ab07b60f3c35486a31a89211e1eb8d80908b0f5c6bf440f9fd6103a2b3cfdf0acd13067e784c090873f34260474d9f921d322a2cfa50a8920767d1854490373e8440e48119f3e2072404cf3f1035200e79e88108d033cec2d286811e9116962d28f569003397440447ef9cb6200a346ce5910011a2672a87f28cbb0f74344868d1ca6) (ReplayFast.packedGroup 6 0x202e5b08541072e14a2119c80b04662d622d9cb610aea0e5c2d94bbf82162d6c2f18bbe88db11c45d4846c98af0ff41f44c558ea62d4a629cb551f0531461748682888f06fc2234c4f9192175a626c2e90a8211c2625c4330a8627e2624c41101be0f921f4c41101be0fa25dfcbbf13e1311e1d283e082f7060c0bd4c3998721d5a622cdcb1bbe302a621c9f51d5531065ae8a430c66188261fc541086616cc5dd87be93f3135c4fc4c3d87f2037c1f34c3b924a24a41314c398cfa34023c2c7850e4d30de0e081c308a5102e20583f307c930d60df81bd08a530ce5b0843d16dd30c63918c2f9bea3822370c42d0dc130b60c0846881130eb404483b48e472cdc39145d7966e175a3eecb370fb921ce59b88728fc72cdc3f14c2b855e13542664c2981d6018401d4c278a6e14f45c54c238a7a0b0a60fca430b8a1afa5cfca73173d306e0c4849508dd288e6fc87210e7e288a510c4610e0e170c4bf47a996ae17743d44a1f96b228845fb8a1e982f2d644568b7f04c61d242da47f19b361fc46ce4c1396be23e450385fc9817040c6fa453f8a7e0b0a602ceb31d6a04dc5314be98f8a1e9c03684ff89fe0dc23cdc79d17d21e6a448c11f025224ca442c88511222db25c6c5dd0f9e1f6a31ec63d16b92d9e151826696a3029c090463d96a2114213fcb5d140e2d9a13cc27f04f22daa05bc0b71719187631e861c97132d6c3ac8b890d75300675986051d69277e5ad850900d60dc24bec9df12f92ffe38b85c10d792cde70b88971c291a8e59b86a317f72ed46c846a38d4636a25dacd9b1b3a36245da8d8697e319c44874bef8aea2cd61cb89d084b7059c13340c584b2031412d4441845a110459a42f585ea1dfa5f5c889167d118e2ae846297c72d841ce8930955f06fc5574be196b601ac20883709717083c1058b6a9463189c24f40d996be161c6108788811728c412f83e2810b02140458b8b01b12f7e77f8f831e2a2f0c5aa4bdd882227cc2ea4bd786322f5a508cf111e261cc477988d08ad328442b44bd98f961cdc3cd406d80da2d4a17ec2fd16bd26ee4dd8b5e96cf23c43c1460d8c1a2d9a5ebc3f507d52f564748916974f2f4c5d34bbd9bd60a346f6486f96060b02435c86f10d637ac6f68de31bae2ef46ea4bd38d8205f435f4bcf8aa62be45b742bb90c20aea406c80d1169202640488b496f3202445547238e461a32354c6a91b512cde3518daa916b2cdc45a4801966e3dda340c6811e1a3c9a3f7c7ef10a6200474d4ae58fde3a5a4fac7ef1d291a063408b3890073cac401456396be2c542b18b588a17142c5ad8ae513e9240600a8900822f045c5bc439586520e5453c48e196ba153c4704af385362bca557c0dd155d2cae0e08b2a886b06d421a4bcd864e011a386c55d0e192e3e0308b8e965b2cb45ae4aed95da36725e5c68f0fe505265a980b702912f265688a76978f23cc5648942978b17044a445fd8bfa2d7a5e1cf2910052efe3068b5a9203240453a4bb795a22eb62e28942974f29dc1334ba38b6e2cfa5cfc7330e4d1ea63e787a89733018c077473d88d611c439e8ad30f2910e621c843b04a90fb620883ec972b23cc48b4b8796a605245c380ee972320344554b8f81ba06dc55143bf877e2d7c3988b5c971b2d4c0a48b890a392e2e03d807f04b92e167888b8196723c943404a9995323e3252fcd9b09b23672045c089011e0972042c08501160972164c7cf14bd085610a82c896ff201c4028262877f3c1c1df8f0882b7345c68a815b16a5248e042892296fb3bfc4f0880296f73a7c4bb8e9c96f3184c47587a496ef1c7c5ad48d59d662f2c75a474b91aa1d2a491c08b04b50cc63d88c030f65097e198892316b5021e12c808704bd2dd65ac8dd50e7e2dce6ef8df495ff171457f427d84f609f25b8cb570f961d1c3d34b6f96c21574118852a96d337ac6f6872910ca2db224cc15302aa12642134a6189a62982390cdfb0e4237546ef4b678bc61da45b2c5b70cd92d8e33f8a1704cd15960e287b10aca0dd206dc0db01ba09525aacb371ee92d463178266969b02ec2c345a980d616a25a5c88b0c661afa3aec05d01dd08165ab875d170e08125a4c17f168f0a6c12c4b45830611a203ec33900fa050a5a1cb5b0e3e3af2278c4cf09e12d060a9815516d52cfe39d8acb0f2916ce5b085410b6523fe045808504ad0bf647f82fd16b52a5e2a383ac952b2d5c0c982090eb927be33a8880932f28fc5238b6c91532d7457e8a968f072d7454a87828ca319444f748458ca2265a406cae911511d2e3a58ae910191a0657486808d1f289c42245d790a61a3a1eeca2710a6175c1ee8ea88d1b214c3464835944e175c41a8e0a8fdf214c3f7488390a6220a354ca270d510f5e51383d68753175c51383a88d47289c35148c5944e175c4624825944e175c412465d8bae289c32e4839944e175c41c4b3d8bae289c41a8e048bf7289c2eb85fa8a8b289c2eb85448cfb289c2eb867c8d2f289c2eb86971bc12cee0918868903b194440e44c18ca21302421c6511085206e328881a9023194440848b58e9622d2455c74b1155200e574880290132ba4797880896731d2c7b34b378e963da247ac66f0ce2098a175c8f505d62d7259ac1990ec12cce132860905ce11aa598c2650c120b942354b1d820637e232ac6550b7e1f3c58e4b2f8996)) (q (ReplayFast.packedGroup 6 0x22b44404a9d953a0b026dec5b517ee24fa5bacb751a411f5e5218cc3128616e413147d58faa1f5c5b64dbb81d60f925a5ca430b722d2a6dcc6311b6b190c3324db392622f6c2914db196320d226d3cbdb0a51369653888da92fb25f45ab412b8cfa196a04dc0a1013604ac0904da39d5636867608c8c9b3f0e5c6c7c3f518e9148e1cb85229a07037c68183e2979f2f3c2fc472b94e6201439587450f09362e7448d788eb737046e4883b0eb535ee7808f149af3232c6a586510e3e3a7c4664d77885a150c5b74d759b82175e4128c4f18e2175a5f9cbf30f2135c6092811b0c79330e3378cc298db37ac6f6829318d935be21689b88437086c6cd4a75874229d26b6c267089e1992439c8730fdd1f8e3f187ee991721cc44148478fc6220a2b3c567108d226664588989a9f322c7754c8d99163ba2354c6a919211a8e3518c908fbb383c3ee4c779b4e32320fcc1f916b92fa61a08be88e7b0a9439e4b4396862d82637c67518ed236e4d588da8a7314e45b0460d8216183242ac67310a92efe0848bbe912304b44484117821e045a480c01112011fee21581b909ae2a120cac56d032913a62748d4e8ef31fec3bc491992322d72367c1450d9d0e56217839496572cac5ab42ff85fa0bfa1a8c18f06a10d36036834c85870b0c6374d6b80960544106805b0119355e21c8d569ad32c6422a4d67872e30f2682cb53168234145b54d6580da23724cfc39707f2262232bc6bd1122195a3b7c99f0edd358e2a185289ac33c547788efe85e70bcc3bf40b5884e0ce2024c3250091027605a809c967b06dc0da82548baf2cf42eb4295852a021a62bc31907fa315c6afcbd1189101260db8048895f12bc7c54c459bea231a0a4c14916a50b0e1618c44906b3bc477d4349872e0d22391c8350e4501ce03982589abb1fe46ae4d578a820e746404c1d929230744a04c938a86230621c85288af715ec4604bd794161e425d2cc9710752a361cb8bd68ca33afc649453b951a2a0c6a0447196aa1942161cd571be9057668b815d1a290a962388ba508d50656272853b07fe0a941614161836a06520afcd1502be05826aec88b1ab730244404a319462098a6acc29f1809355e39f8dd69aab2b0c2904d5390023e0a5a1c4391015235664988d51685302e7538d4a8eb731bc605428d851a1d6a6a8ce0d0fb9353e2b683fb0a7d35366d28c8c8437086c6ce4c8789ce321a6a5cebd1925352611a823704a932665218c989a8708dc4f94d4198122afa69fc9050ea512be2578f8c9a7b229478a8b91178612c269dcc971b9534e664b883c9a6f3a4c7534d359d7a324c7724d339d660e2475a4aeb95d6324a698cca105462d8a637cdcb18dd34be151865898df37545ba8ddf18dd34b677d8b849a5730c47484d219c121c8a3afcc971b96377a04ec09d0ebd05860b08b6a8a7f0a7429f4d1d8a86062c273843908d120e641c85d69373139c0ac44b191762d544dc8844895f12bc25882649933118464c4d1b8b82251268ccb5b089e274c1338461183223b42c04d0796ae22b45334bcd8f961cdc3cc4b8d971a2d5a06ec06101ba2f32682c2ab0671340e5c78452842b08543cc4cfd812611a25a2c54316892c265848b0516d933ee22983e099db1d047444ceb92662fcc251455787fe0b0a29cc5570a721f0a1cdc8cd07351ff63fd87fd04c530fe5b08397187d0a0e6f582831bd933460b386bc9997060c3b047278e921c9a664c5c515a21672663c76b15962f62662c3f912291836084860c962f2d7c5058b169987201c6614cb38f9e16fc3cb4b9f9b0e32cc5ab43f1881a0fc41f247798ef21d245cf406580ca098a661c649146132ce32e8ca69963113c317860298ef19cc63b4cab949228dc1f248db91d6236a48cc633123132a652188f31285329e64b874e95d73a7c5ad8e931d4e2baa652ca4308c20e9a651c8eb0bf111060bf8440994337ac62e8dec993f05fc3b04c9b8272059c3ed493196c20e5c4984c9992fe17043834a0f84ee099a20fc41f141e099a631c03519051d3609c86bc8a6b2d8429a85550f7d14463a6851095f714d429d8b6a919f31643ab8afa8ca3318c328484598c621121cdc39b119d0f7662c8757166e0f7241ac75718b220d244cc39b1131173e1cd85ce87531d5c1d448c58eae316446248258eae3164412465d8eae197241cc75718b220e259ec75718b22cf22fdc75718b217ea2a2c7570a8919f63ab867c992f31640a5469798b21d5c34b4b3b98b22cea091cc59024632566df8dd28acf318c2b3451198c61442649c39b1da5324662c8dbc991b31646dd4c8b87363b52644ca430b921afa48cca431231321e0c5854308e5321623089f083f30594227826703f21e42032c74900c9320e02a803a99032d843df8bbb0a5131de5a9841107c131d61f1899597360faa154c84f132906060c087608093012461441598316150c2344149855205640a44c738ea60f82638c1031ba931be6fb8dc1107931b61448b6a918f231c3914c67833a17aa632ce9d11aa3a7a631cfd90ac63f6a1cdcec907363b245af89b11d950e6e5ae839b1d951c866f2872098c306742b184868b5316a45ad48558cea27742ea428390aa0a0c5ac46cf8d9e05a462fcc1d12913176148828d04c906560c0819498b72d744768c4098b336c41198db2963b2d646eb8de31639) (ReplayFast.packedGroup 6 0x171447a899b12892e2e1fb83ef1715395e1fb83ef091d0b9e17382a48d9b3c241df86cc9cab2d7417488e0967f225459f4e538e5a2bfa597cb53082201ac03e44c99f36132459789d0896f3e6c25c84b713a132165ad8ae3190907560ea84e297cf2f9c4a34e518c861e22463c20d118d393e49486b517e13936171846a97632d742a38397075907fe5d881fe9c970fe41f44655911e1d9c32a4e4985f20b5a723cf931f062d545e18e45906a3c5a25ac4b506e9284e5098a1b16d937464628dd1189d15be2b7826485b30b6417a447784ca0b9423b4de59636084a341c2e10d052d365a6851c963b3c4c5c0499b97a61182305c18b0c1512a62548b60863b266c4cc831c9447372458e8de5144530ae12f89270ba91a5e33a83e08a93152461542c398721a3c6c88d4d1b961a5c161875a86771d9c19d4e438b8a2b543cf43ed87f20fb2720cb610a8610b429449e5948627920bcc17302f22cb246dcae711b52f164c88bc4814302845a3440d882a10345c54e3f84aa237c6144e3d948613e270ac85910b935e67448e148a9b18bc2a64d3390861444522c5cd081d084e6cd8d9d0e9e2d5c5228212992f063c25648c7842e1e5a2a5c4e50a95209619688548eb730e43478d911a9a196c64b875b1b821c8e412872318e2231a62fc0190036007430a49a59876045c13149a1888e1374266499b909a266c18e44a98aba12a22b7c60905ee12322a6ca430b8a1af20c4c189092a11aa13dc9a1134908b613d822c89a7134c2b782a10a992d1e0c58b4697c717143cb4b95949231d2562c5750601027612a8d4901b60272550c73515f103460a680d106e1298617c8d4892db0bf44b68370927b114c302487584623752438c5cf11351fb66a48be28f930ad4005460785ee0dfc1be456583b6370c49e455b92260f8a29cc7e90fe2099a267c63115f112d617e8606826f352c6bc8d33026e0a9e6508c4e851f0b243e4427d8fda1f3410242798f9e1e62078c0f114f5040657e84a281e32c9c07840ff94120bba07dcd491ac503c6592843304fa03c413e8b5318ae173455d827904fa2d4c62b832d0b9a312406f840b07fe10443a88abb0a0630dc26683a515561dcc5af806b051e225c444887110ea03ec62b832d0822037c3a88c3711e6250c2e38c290382114a07dc4cf038203ec2a18453158a30a42e38101128a29dc5c38339154207bc05d82ab056a0bf417b85651a0a03fc24784570516062415384b481e30e845a98539111e0cb42e68abb0a0630dc2668aab0ee62d4c208806b0cea21f4655892b09aa1714664849d128603c447385f30c5e23d435e85a302ea158229cc53903821d4a29cc88f065a173455d8503186e1334555877316a610440358cab1256135460f8cc90c5e03c2278ca43172909e6147877316a6104413c42a781020992078cacf1296261c078427d96a61734196828f14ea24143024279986e0e842a1832d12562b440e084531226019c562821580761d442e3894312fe1e542ce88f3159e063c23582770c1105ee17e848c81f7140c1968c37099a134c27883a10a8624ac0bd8231097e14e42ad84531226019c01d840b0b8e09e41538a6118be1b4407d8214845b09f4042826482f708b40bd4e3b948617142b542138426099254cc05f02990bbe502844f0b862a62176c2ef05d9381e5218e3c98bf2dac13c829704b930ae1458256851f0a3c53d4a559efa145c52a4bf38946113c5f945a9838638fa147c32d0aea16a2145c28f051609922d4c54308662c9428185a9178213340e18c2b046e30dc29445a9964e2d7c2198b53164a0bac2818411111e17145218c5f018e381c0e087730c0a0e9461b85a90999317e208806b0a060dc40f7856b18bd10d611a8434981b055421449a5934a2db254cc4ef0f2d1ece3d787b3181a2d624daca991f150c0619689b485df0bbc1804ccb84662202042c0a701092dce6e48b731a4107060e08235032e332a05bcb53029e02da639c193092a121a13dc27b1c7518162088c728b532b4c175892b1782290c2e28cc917ae15ac4a086050b5130ae1708c2b1c7f070412a4e3d8b8a2b4461d89429c7706242f841ef80d610445f0899306f907b60f781ed1a8138e66fa87dc932b38dc19f834f132938de19f834f07c5368e4fa8da29c6b047439c8af89c672b24714c91f1a812d2e3388b4a988322843dd4c219842310270ecec1113123166ba88c50e7e313a70cc8f302b1385e479894c9c2b2d6c74e871f0735086e50b8b1b043537fe2088dff0e01382e1fe8c749c0f24c411a82370ea62f72701c8f51ab937fe44589ee9bfb0fcc20683e69bf7301413b8c009be70fcc2474df1948616e42b54de7923e326231ecde70c7937be5ad8e9f0e82302a6f4c62f1ad918ae61d862a9b1f0e7c6c747df889e1f7c3774a75865229d26f3c8ed0f05155e5b18275194115362a685569bc31abc60c83749bbb25f468c4dbd96b222b43fc8dbc9bb7037422a415f82be345a6ecc5e317e1374e78888029ba319fc32c43ed81be0fb26e3cae51d5535666ac8c009b7b2d643a3884f1b7917765ad846113a617744f84dc583a2099a6e1cbf70b692f5e3178bd68a43345c2908d1493cb18bc50589e4888306f42204d799d3e2d6c7498d791d4e3a243a08d4a95f31fe415488208acf154c57c8528881f159c2074dbf8ff2)))) (q (q (ReplayFast.packedGroup 6 0x1ef60cb87bc969b3db444e8b9116fa11c249dc0bb12752d263b0857b1792099a12dca4304b52d1650581751bc11cf62e2873c8e9b04d43a648a389ae111c26642439146090a55ec3fd06460f92515c0ad0a8e28aa54ec33908362d32515c2351691279621d8b4493770c8c22a4985977a39da050c015001a3524050496f84be247c7258b5a8e4b056c0ae87250cb1186e491861b170d23565248a2b07cd1f5e5fe88808f5318c44288a0b0cc91b3e2e086cf0d791d862e28bd28acf37bc46a8d4a898f30ec4c24179864623cc1968b5b098e0cdc19a8aab157615e45928b611a9205e42a985670a562d7c22983a51b4a09c43eb896e82f30c8c4798aab15762f9c1968b5b066a0cdc5928b611a9215e42638ab3157a2aec0bc88790ec22d7c6d2898b13222d846a489310ac61ea45b0812501f6114c2ae8b591bb22dfc5ab85e30c511ea6230844f094226ea3b0c5430a5505e65af8335066e2c945b08d49163e2c841968b5b0996131c2bc817901f6150c229852b03061d842b1819d0aba2d643d480b914122a720bccb5f065a2d6c4c88335066e2c945b08d490af2131c4988461089e150c250852b02f224ea4ddc1791bc124ee2b18de0919b108c4f2476593762d82254cb610a8610b411884a88ca3098c39687648a0b151c2ba843d0a6510666a5865118ca2332005c4190a0a002a454cc4f0f9b18dc3f88d308f572d742028e54806b00d412a425396ba26b44544249802a0922128c2371a9209261708d1c8487094c128824904861f3444287aa82772d74052813a8f33301c3cc493587562d7a3d4cb5901723104289476f864615d42664763926a24ec3b1424f8896327a123cb8d18061ea2117c24f048e08bc12989970edd3b5e42f828116b10c0e56583029dab0e944d685289da7290c5e441ff83fe07f2291cb610aba173411885229da3250c746c4d71d193b3e74f8b5b110e224c67689f49d9b0b941324ecb82a2012c0904ec987fa0c6462446a596b610443524b51829e2d42763cb571b0e1d3c75a4ec594463542755ca4913113a362198e18973f2e7c41e4e3d8b8a223c2788e3d1875398e0ce87030bd537e673186cc888b3a34783443585ee124c5d7428d888a10d20c2c209030a0a326f1c3f90ab522362a1842d0f85221e443888d18ca3aaa43acdf910ea378a67dc41101be33ea71acc390cb53856226852690bb222c3198b0b1c6915b62b6857316d502e64c7898d1c2a02e442e4ebf8cfe285c68d4cfb93e6276c67d4ebd96b6247c2ee49d396b6247c4e94779915a1de47014d1b88c2346c5324ebb872e168275cc23116b130565e289910b82305275bcdc1046237247008b591baa377c6908d311be93ad66c88d4c9d632c64757c3fd0ab53aa67008d509d4b27cc7254ea38042008c00e854105cd12665a98499170d37ce1ff8df2979317145e44ba7924e2b445d34e8786363a1a750c61301993a6e6f18df897c72b445f14e9982ba34c24bac9750d5d302e5ad8e9d0e3e302a5d3ca390b8a33244b08ba6851f1d9c1474a0f8fe2283a74bc6330d911a965ad82f913bd1a6e352869b0c053a565ab806b16ae065c28481fc95ef1cdc7214a9996b610742848a9915ed3a3e39d879e9d1b284c78444a59486129257fcad50e762bfa745c96104cd3a1e26a8ad69d0b056c3f48d2f04252a1626a8a849d0717143ca4b4185ba0bca250c9ad1362358a24dc5b9178d126624c849b09422d02740c1c903a22082573c26315ce1dea60acc1512891d963b28726980f301c3c9460b85c2182a73fc183002e35242a180868f773524224852682ef1eec0bb871a9cfb10b4247846e9b730aa42278db904cd280e3218a0b1405283e3f48a0f042539ee20a8b409cf32d643a488ad0552370a6f0cde116bd39de3aa82750d9939d626e831b15ad39ce19b8c6283030cdc19a88df032e06025c7c32313410abe19b8b8e8303095415781809c8f2d842a0842d09512bde57b826487db3b9478088a5172222ec723884485ff15d419683ec85db031c17682fe9ce32f9c3168460925b24b46d24da796c2369c29642e7885a099430482e69cdf06740cd871a9c2f290c2e28ad51c2d39b6476894c98ab0044007806d18aa29aa735c8ad02d9096e0d98bd304b538661758e1887db0e5c1f64be797ce252a734c1b91509399e60d8bc10311358e6b18b609cb3040c50b8b589bd3171444786c897e704a408d81251bd1266e1fa899a8d531aa46cd86a307ae2ece6b98bb31b39089e5ab87d3044d13ae56984ea8c7b2d74521863c8bf72fcc5ae42c38bf60b0a71fc5a91c7d04de09b8b5a81f703ec5b04c9399262d8271ac12d1c69393e08c8e589c9304247274e15848638522b2c1c70ac9376622281c08ef71dec6ec45238a462d826d9cdb316c12f5e5eb8b5c9ae304a46b8433186622d6218bc3171c91370e5ac8dc30f752abe20d896c93b70cbc4ed433386662aba732cd7716c129d62218a74998726bc66144179492105a366c6cd1e0d2bd62ba83231b3d18de00e8019042503363b586368197032c066848288e33db42384a118466154c57a8528900728444014e63853e1d52730cb01160e2db2498cb611a9224c272fc54f05c6182a72ec2eb05492ebe2468baf0911396e219892a8af72b442e2859e8a5f14bc2bd834c9cb31b4c5688e529337222452483f91ca6) (q (ReplayFast.packedGroup 6 0x1d4c6218ecf165e050c5bb8e1d057e1d4c5ad8b61072e2f7403a85411b4d0afe5ae8edb0e6224646d08b4d01e23e6a083cb5316c22d6c15b810701be03a40758753122a3a545ae80971685041e15b806d16b62d4c2088339111617145688d9d0f2e0774297810704be0c647558f211c9e2d6c48a8b530822037c2bd84ad16ae0d3447485f50ff20afa474c88f0af6290c3b98ad100d6315c769896104ce18bc6f4815711d20ce2755cb5d072e30f475541078baa0f945ae810712293aae7558b4883b3368c5a641cb83b2072c2c74f4589520d42745cb5b0a120c64352804903fe065c49e4b959c162e523f3c7e70ea91f262ac84150f91022617485410111028e5ae840501463a2a79ccdc715e13cde3f486589e6b3a447814b95972a1afa799c2511ac53cc61288e409d0b34ec7428c389e570c5c3024aa192c6304c5504d9d827a04d43cb42199986098a0afcd9b1b3a08640af4f279a762e923f3c7e708893c8e0cd850903fd3c8639d84ac9e3f1fec59588de9e073ab4781469794861a5a729c09503f9129e2538e5311e90fb676e83ec9e3716741564eef827204d434b4ee18e76390a616c43b18590ed65ae82e90a820ed274bc8b106393a2e5ae82e90a820eb2236c60908d92f466c38b571d8219745e84c3f8aea30fa72bc0d508d532362a1822c95e336845788c8c9a87063c3cd4c198ab215545b54bbf8ace362a21ac4fb08692a5e0568a96820304045ae4aa982b6084a1a8cc9f1b82288a15fc2bf06a1259e7698e8a91d30adc6ad484d8aa6369a39ece911dc11a5e4458e9687c32d841f089051a86358a33fc5411901183e55b8aa9128915960368eee818317345928b21163e2d745b083970a822d4c5ad891f15c622b43be8bad085a369c6408dc301722414060827311f61d4c3b6841710ce2444568894b03d627b2060cb5d164a2d8459383970b9a2d6c571842d16422c7c5d6891f0a8232044568dc30172183c5ae85cd164a2eb44568b610aca15041cb8b5b15c610b46408aad0e3619245908b1f1b8602e45df826302ee247c51a8c190182274c7cd81cd15721e12307c76d0836183c5ae85cd164a2d841cb8b5b123e15942a08da712223e6c060460f8d2e3bb22b2cb5316ba2c945b0877d16b62b8c21685cd164e2eb4564891f146a22b41cb8b1f1642151c6d98523046e2ab411a8dc302ee1c6c05c8649177e279c46f8c751492252c4b388e90e562b9a060cb2516c22d6c571842d0e3e28d474e8e8916ba17345938bad115a0e5c78e8fc7163e2c8476e85410b4232045568ef10ab237546e181770e3602e405d864916a634045df8da504c6398c0608dc10d46380443588471126173c307867f03a215940e688571d361e146a88aa918861e846d0873c8c1f3b7474e8b5b0e3e3a246d28e630d4621ac42388930b9e2b8c78e8b5d1d7a1d5420d8b4d187a36846748c431aa23a6c5118d310c1e05741d4473d888a2d32060cb5b15c602e44f8806d115a1df46de8ebd0836292c4268ac311162f9c4f782eb07ce03bc0a1873d0182395a78ccb611a9236ca5d6c2331b650ece1d98a491759341e46f87fa91c323845ae4a858ece341a156c7610559232e74988ca864f0c9c0e18a8497b7135c0ac4485890a2f6c24446078a1201ac20886069e270c8c7054f0f9f162a7c7c64c0589ba1dba5bbcc0516ed226670e8c5111313c363a78f0b825634e2782ca0f1a713c0e6d08c8d18a331947534b9996a603ac5cc4bd19a761d3a4b4c18f0e76150462846a596b6005c00a89f30d4911b6215846c831b25a44ae894a82e705cc0c687b297972f2c6a68c77176a38d2363c41b0d8e2f441f245d18ba211da0ffc1ff16ad3bf662782131a713be65d28ef798623484773c1031dcd23861fc88e09deb35344d1867c9de734e44d18c549ddf01ac2f54eed911e05b2775cd511d9d183e3a78d4c86572d6c195860f04a914162ae82310a093ba671a8d389dcf375469c4a398b8a28e44a243f387e63412771c46f178211aa46dc8db04c519f633e8d4d18ee2ed40954ec39ae604aa760cda51d8d30865ae891991e62c2c61089189cab2cec72a47e39cc639e44358c9f0fc52ec61fe8b5d015a0d2419e8bb0875336941d44c8d9d8632326a7cec31a9d2266761889895cb3b046a7488795ca221a756cae51d5927d64fa88869dc327d475647dd9bee1f72690cdf71a411aa63548dcc9d8b1aa46e741238d52048a351c6a31b9939e63518dce9cc71a8c09148cf919e20ea62ac8cf107930e64678dca979730e45e5468f98721a3a33ec67d17951ff60928ec4830306e40c046518ffa1942542c42b15091ffe1928c548f771eec5b047238ffe39e2161c2c30e4512d66f084b4968b2d145af496f924e25ba123c24716ad093e0de824e911b065c73147bd911a2d823d4c1b50f7918764d7861c8e2f190c3d4422f8e2e08ba124c011049139ce0758e729cff003c73f42ed819e0bb2724c10f1c91393e08a8e4e8acb15945ac477b92421dea76fc0ff0ee93b6621284a29bb70c8c2ba8dda9d8b0b2439a879e9cab21ac72a47e39aa21f8a72acec50fc5392e57186349b4b19f43474d1d887a39a264fcb591baa1cfc74d4c41884e0482603c6a91b82048c601cdcd10d51eae5ae83970f552ff60108023003a158c2b74435885610d25e9c50b09fa17aa5bec1ab02ed) (ReplayFast.packedGroup 6 0x152e4da8f0f16d914be680883888ef150c297847682af055c78c44a79d3a2d6c6e384a68a7f3a4c75385668a77150c733452f8a86306a26dcded1dae37aa26cc02300422dda261c11b023a300225cc129025a3002258c01900362dda253c71f1b41128e5b38212883334ec7008b7485330a640f843d3856e163a1dace7910ea3aa21b1cbc3069b3f1c25842539596094a114c4fd087a08a2129c8890ee63a3a114c1b9180908262168c370411083e118820d8aba082e59287bc841313f426a876e8403239c47a41d98092114a0eacd730fd23c2a0e9c4191dc9072e6c88ef4820f0cb42ba8e5a80ef21e42e6887b00ed01f67c58f8d136a2a7c4cb407794f601dc5af81cb16ba246403e8a430f720adc03684330ff63c7c19a8337074603ec219825317b501f653d842d16be072c5ae89190c6601dc3dc82b7111601b45a9810707460e8459e858f041a075407581d307a601f4304818b0a8611bc0ef41d396ba21f40e941d588a608d43d4410783963e6c5af810700ee2c945ae8b271e3a24643988edb0e3e3bc43dc8d89024634046d28d911dea3b1443582b700da3d141008fc716a60a346b181d51d5201d4744887313ea3a740ec420183962d745af89190f7201dc0838b251f3634046c48da51b223bd47628f4516a62c9c3988edb0e3e3bc4091886b1f8e3c741468d631d5208dc43981d51d1227d42e78b4d1b42310c74e8cfb18de24520ecc5cf03b107560248f3083a701b44848c8918522d4a0e5c0770f720adc0368b2516c2072c0dc843d0b1e2d4c59381d3066a0cdc49841d389fa2d843e4820f041610f41cb8d1d18ea136c1f78c19184e1efa0e5cb2516c210b458f8b21164e041c0ea8ac9123e2c945b0839700ee2d7c3dc82b7111601b42a085a10a6a32042b1855916b222845a98209164a2d841cb87b9020e07542d08077056e222c036850b03fe11ec100891f1592256c08085410f720adc03681cb03a611ca100c20104223b82104c6350a7629f45408a7f04522d841cb854119022d640db8209126108a62c78b8b04520d342ac8b8b16a60e5c381875307ce1034272853e869b07fc23a834d05d2321a1a6cbe7027e262c4c7864f0a262be41608a13151508a6008820991160b8c0ab8be7027e262c4c7864f0a262be416080b30c66284c1d741d5964a2d842168b2516c21504083891f1f360e5c7e380770e3e3bc45af87b91b12048c6808da51b223bd4762886b056e222c036880b0f7e320464f8ea910e63a8c0ea847f08ea14241528e9d05d20b8c4498e89188638745938f1d0452081c104820d0422238c3668277169a368476e8a430b8a2b443cf8735144107565b08541072e1efc2ac85351d462d4c40581ff012a11ec15282e30ea608a410088e3171601f420684e503aa152a114cb61036e352203acb53082227cc074807483d73b746d04157802e005458c8d8e82030bac1748be680ef1dcc445807715a2367203bcb5f03d601dc2bd8e4f03f901de5af81eb16ba04042e289150d2e15ec2278ad1056e01b45a980df02ae0ce420d851d017607ac5ae807716c210cc52185c5020e1ee45958229164e376a114cb5f0ae203643c685631362149a0fec67116ba290c47a842311ce17ea080cb5d148618cc2e2888b15fa26b42fc88e703fa040409e8eef0f361cb447a41fd8e6a3a043ce41ed9a96353a0f5c1eb14f5050e51f898d128901d603a814283d70e5c03b87b900da12b4790818f08662c942ca8b53164e21f40f68cc503d631d20f6c10700ee3c841cb8b250b2a2c9c5a98433111612b40c7857b123e1ee403681eb03da31d42308a4907f21d820f5c2b70986132c25c81fd08f6138a03bc10716be1ee4445857b0ee62b446ce822914f621f41cb8541020e2b443b9842d11162d7c5938d9d0af6247c2e282b700da01dc52189150d2e113c5a98d6701be055c20d851d01762c943df8563127603644e18951129901de1cb8f210a82041c5688773085a222c5af84ad031e2c9c78e857b1b3a1d547cd80771d3a1c7c77887b91b12048c6808da51b223bd4762886b1dba2c947e38c81193e3aa45a988731126173c5a68da1188607ac744422996ba290c1a68b6116be15ec445877315a236745ae8a43069a2c7c31985c50f2e393c15b806d085a0d8c1d28933094617ec2a98b0511ce23d434b861d168a1c4413185630452136413487c308a6025c2c7436395a21dcc2168b5f0af6222c6ce8b5d14860d34227891f0b8a0d8c5ae8a43069a2c9c43e891507fa2d4c63a836d864a0c7c07d4363894e25fc38385710d2e255c0ba87890ac6149a1a6cb5d135a04020f5c9950dc101de53d810712d6257c3dc8077065a03c45ae839703da1ee4083807701e22d744b5895f03d507b65ae85c5095a2b444b48945149231d45a941eb895a2b444b48a3880ef25e44b5897312be25ec2e2888b0af61dcc5688583157e2c9c6ce887d00ee07b40f58947129a29245218b5d072e16841da8563126a1e1a03bc42d12d601b403b896b12be245415f897e80ef2d741cb899b00ee0db41b183ea80ef0adc1cb880b1336262403b8b5318ea27cc04b8e52857f3b245a9410796b614247008b271e3a21f46048b210b9a2c947e38b611d3e3bc45af87b91b1234046d28d911dea3b1415b806d16a6104435281071e4607fc7458c9f0fc6064c0cb8e891aa2))) (q (q (ReplayFast.packedGroup 6 0x20608083a316be028c4d8842d01822c8458f8c090b9a2d4c06f8089082201ac00585090426065467d87a9032e147c27b8483090e124424c8d0507e6102c1aa8d6b181a020430440899c0237546808da51cc62d6439f886d01263a2442381011de22d7c05189b101823b6c5928fc70b9a1cc478e808916b63a7438f88930b9e061c51d81811f362d343838d51193e39e46a6888916b6247c5ac87f91a0236946c88d891b7a28d47358ed30e4607f20c3cb21163e30240c3421396be061a0c0c3a3085a135c73484fd02f206040cb851b0a3e120c1768c2c812704041d083a316be028c4d88089085a03045908b1f181217345a980df07fa061c0ca8b3d00a2139c02484530f52024c28d8ee308d2124419e83e507e2105420682991cf9061e4448ad1095a15ec3198a43103e3b7a0bcc4d711be39a2080c42d0b9a2c945a980df030e084c700810114762d4c06f85cd0966022421680c11db62c940518b5f15a205e47cd84d7055e39a419a80fa82f337546808da51cc62d6439f886d16b61c7c28b842d1efa3f1c3fc87311e3a3db47208543155a3bc40bc8d891b7a22b44b28c98842738040808b530b9a02245928e0b064a21e2080c42d0b9a2c945a980df0202061e20883e08203150c5af808901461cc42e68b251a0235cc33e8da51cf2327c6a88b5301823b6c3f181011d1227d42e78707030e3e6c28b8f7d1eda3c7444e8b9111762d6c568888901be12cc7e38c0916b2369c7788eff1e2a2f0c5aa8f831f2634cc40d8a551ee22e047888efb1dca302c748891116ea08d463a8a49046e15ec72785c5198638ec4b38111094a0bac13b8e3f0bf2084c21f82f4830f3f1c78e8786820310b4705836c818338042e68397011215045ac8b5301be267c6b3842d01462d7c0608b530b9a02245af8aad08362d6c06f83f901162b4423382d681832b442e6854116b20e5c2168aad164a369c5a98d670836037c4cf8b350ff234046b980c11b1204ac080818707d10b5e44485c50c6638ec4bf89c313ae264455041879d123a745ad871f1b4a19f43f188931cf22d6478e879d0fd21fc44b189c31c75040606f82e91c6e11a464b40f78bfe061a060c88916b6247c19d88ad146a2b8c4b289d2814717345ae83f9072e0224592842d0cfe2d64445806f07ce106c4cf808b166a3aec2a08da70202028c51d873f1baa15645908b1f18123c745af8b531a0237f46d28e6310da0b5c5ac8b21163e2d745af80c10f6e03da16bcd8905ae0fa64888f9a85af2d6c38f8b5d1de2145c2168f7d1f8e150476e8f6d02f22b442e2827d023a1cd43cd879e84fb1d5473b845f092a3972051c42d16ba15041cb84e705d2028c6268c2d08f20b5c7574101964a02245ae83971ae60f5c680867d1cf23d142e6842d0cfe2d6439f8dd51cc621b42a08da7076a21cc5a9888900de267c74e8b5b07f2022c59a8ef11d763f1c5908b1f18123b7478e8b5f15a212b438f85c5014615ec0c788930f2e050c38385cf07522d347cd84c9096e13f423484e305d6040423d89431ce2193c4c7846104fa1ab42b48db487533c1c7848755143613ba051cb5d0a820ba419f8cfd01450ae61d48d4c844b357c1f4408994f615dc044820f841e29ea044ca7b0aee2d7c53d806f0112097c6108927166902265ac806f01122d7c53d8c21044a29ec6108397159201bc5928b27099e2744192831f1e3108965ad8b27133d07762e7889c81132c9c037808914de10dc5ae85cd03ba19fc5ac40f7915a1fe45ad8b5f1b7a1774428864312ca370c2268b0f155a06743da853d0a6e13444f882fd0a26154424182b901ed07762e68089156e2c7c60481dd176229ea0eeca7114e623d43fc8c251aba01dc5f886130c4a1ee2044c08914f62d741cb83f90b9a06d64c4806e811329ec2bb8b2514f62d74044855d1d7505e67448e9d1b22353473c83b510ea21cc3838c4313ea3bfc70e8d3c81132d741fc8b5f02f229ec1cb888916b21fe403783e708362d6c3b986350a16247c7258b21163e2b2c39d8541085a2ab41128a7b085a2d741fc8397111201bc1f3841b13a22d6c48f877315961cec54781b504ea117c4c885c3014602243cf81970c1204f438441b596a62a3c5818b5b164a2d745af8a7b072e10b429a8b590a822ab4790819511121fe403789d107f20f9c48f8773159610340da80a30b8a0772112c0ad0f560eb41758a930b8a117c5ac873b0f3e251c0ee81d7129e11841128e5083bb1cec3cf89470a2607743f28965139d06d60da819704091e6e3aa87e50fcd1a5e744869681472d741cb831f01463ac230ec12b0ef636222bcc79b139637120bccb5314f615e4790861d02f21fea30ecb250af23c8415780df164e2d745f783351e31133e30e8ca90d4e1c5a15ac129099d002e2ac82b5001521ee1a1837c90f32d84216828d08a63cca41cc5cd164e2a323dcc88b14fe2a045418be71d2e20823cecd3b0e4235441f68e6516e90fb65ad871f1d3a310c70e8f7d0a2e3db47e38e91181615c41f687310f0f3bc45a6467f96c20e5c33f42e782b6057417345f98cfa34ec2fc812a8e5b19cc3b98ba68e331dc45b247079d122d6c74e871f1b451c0e4c98d6a8dc33c1462746979d22302a30ec85d193117e65738d888b0729241fa891b17a9128e3f487f1094515c65728c511a9d159e68b87191a29) (ReplayFast.packedGroup 6 0x9a40328a6a8437370467487ed1b9237546ef8d8716ae086a4d8cb5716be2d6c4b4852f05d2265666189869323370467487ed1b92377c34786a3144638e43ee8567173d261e3be8ae30ef6279a467cb251cc914be5ab877d05d22d7c59289870a5e290c5ab8b5b0ef6247c51a899116b222b4661888f0f3e233c2e288e70c8617cc60b499196c22652123c24712c5253e6d083628a5f2d6c1748b2516c22d7c4c3857513623bc45ab8b5308661cc42a18f6d1d3a370467487ed1b921a3c3518a2308f6361c5938f1d15ea145c2c58e671db637542368ddf1efa14bc5ad8b2516c22d7c4c38575086626c42c58b5715c62d4c45684d50a86312c12489b5046608dc1288a1f088e1ffc7398abb190a09dc23b452f9ae61d3c0cb891b1c6a253c69c887309ee173c44d8b911176264425389e31786314c7c9870914aa3dc45c28efb1dca14fc521891f15a217144848e590a5d26d65b087c31b4e11d461a876e9363261c4cdcb2516c22d644cac5431865261e5af8b2505d22d6c5ab8f9b164e3c744c385cd1b821fb46e48b2516be0ba459389691cca37546ef85171de22d5c5a98f1d1f361cc47b6868f0d46288c23d8d8701463b6c7be899501463b6c6e48e651baa377c5b08543085a145c5ab88ad1e3a2d6c57187311eda288c0c58ee3092e380472a8d5109ee173c1b184a71862265e48f84db142e37724cacd730e9e38d469c894f10e613dc2e78363094e26467008d20930f290c48f8a3512d217347328e011b821fb46e48dd51bbe1a3c3518a2308f63a246458e9d16b61c7c4498d510f3a30c44c2c4db142e27aa4b4cb2512af39945ac494f9c723b9c3ee493b9ae61d3c77447c98f923b9248dcb5715c6227a10dc21b0cba30c42b3c5671d3111b626a815b02ba3b34236491994861714568891f17ae24262308e6d04cd23be227863c8baf374408f85d691d323cc56a8e3a919f247c5ab876b14ce27aa3cfcad11c750ba6174879f11832d7459288c081472d840518d9e91832d845ad8b5715c61df42a3877b13ce10b43378b6f16b222b44038eec8f3f2d4c5928b6116ba1e7c3fecb2715e911fe23f81808f3f2c9c5928b610aea2d741cb8b571b66244463a877d16ae2d6c5ae82e90f372c945b085751b6608cc1cb85050a8e10f43df856314922d64456877b111e39ac2e28ad50b0619bc2b588f5098a23bc3a4879f02ee0b22161c2c31d3231122f1cdc1077a26145c243038eaa1e6c39b830287eb05742b38df88733196462a42e9964a0ba41a4c2330b9a2d745b083971c8107f62f181fc85d32c945b0857705d22c945ae8b5716c219d44478e6b16a62d6407580e904622d0a174cb2516c215dc5ae87fd02772c945b0813b046e08d45938db082772c9c5b08b5d05d20d241fa8397064a1c645ae83990275227e3b582468ffb1ff45928b610aea1ff45928b6108662d740c3889f117f397c62583970b2a358c07d8237066e10cc23a88a2913f361c6b98e351b821fb46e48b570e9e2e943fe8b2516c210cc76e8b5b0e3e3a74744868f0d4611ec5118c8b1126173c5ae854f1eda2d646ea8d390fba1c1c4478767115a065c3eb8e011e3a3be434b8ee516be3bc477d84bf09922e445e18f6d16ae145c40e887989a22e14271cf7109c6296443aca550e1121b677c8c310cba210e0ae8ca0903b1d5473b8cb315a6306a2ebcdc1189e3a642eb48018172370a10dcdd51bbe2d64618821b1df11ff65ad871f1d122d7476e8e9d1b821fb434786a3144611ec70088471126173c6a887070ffa12a659284a88ffb2d5c3be8b59164a22b459385cd1e3a2d5c5ad8ae31f363db47be851716be3bc45b88b8d0ff912a65b0839709511ff63aa83628fdb1a3c76347e79dca2dd434b47e5912a2f8a3e4c53f0d2d1ee613b8b32899f3e6c26747b7941e3ad23cec3ed16bd1e1e29a8bca8e6b3e6c40847198a822302384c81b0a351a066a988090bf119fe69c8aa91de5193e48f8a1c8a37103428d46359d3a1a5c2ff45f99efa17e2289cf931df610345c2840f1ee2144a2ffcf7d1de2055c4f18bc310123b9477d85fe8c4b278c260cee517863bec26046078e3e2b922ffcb851aa617e628b85f889832e1426044ef91a213ba2fcc8bb099d13067b684c0877b3b745ae8b85163a3c1c78483bf11a20ef477e8d788ba32b8c75e457389ce17422b4c5091529144e52a85128a7b370c4b2849518c1020659380808a6f0a946a1846a8a6b268c75a451b87e6103a15cc67d13460ae2289c81b07e513067b884c08a23173c38383639136278c5c88362899f10fc7c9840f10220fca260cf6d099e296440883f3081e130428b84d089ef3a745ad871f112513be788868089c720047c244d196aa22fa267cb551f0913267808f16897f3bfc44f44b79cc621b224ccb3b10d911ee731886a8247048c4354467967621aa21fcfc7103910367e3884287e73f1c28843f19492173451483e687d33ccc5b042b582360ad21b6c7ed16c10d5609687fc85eb3aec5b042ed8cfa3a1216bc5730f910abe44a8ee085332a5c5ae424f8632181a109c42b1d0d07f63388718832f2a145ab4187987e2d82080c101119d060611a824e8117173404541579e72129a080cbcb187102060408a7a818327243cf4089923e022413340a3864a055a040c08101271574592842d0b9a12fa044c461130d)) (q (ReplayFast.packedGroup 6 0x4a4251439989b60ef20eac429025239646228d7319d207541cc46159b8233a46b98bcb1b92040479b8ef889571384234846f01ce12ac132424f849e1972214cd7319d238d46e08bcb1b92377c68084290c6e1fc42518d31004219fc62244299c6a37045e58dc91bbe10a22b9c5c51e35159e70c8948898334045a98ce90d1e37043518a231d36159c15c824f89b634ba09bc137164a2d842a1842d1cce2d6c0398b53049e062c2738249051a1b8c02484110ea61854128861a849f2c945b0842d00e604dc3ee8b5b1c022d4c5af87311de234042a18e670e823a7c7b68ce90d1e37043518d7301e22f2c7cd8a231caa35444498e650632317c12784111baa2a64650815d02b6371c62a8e1d189e226c5758e930ae2278c5bc8b610b9a2c9c41c8f1d1db6130209bcb5f16b62c945b08073026e10b40838f9b1cca37541468b530d4a1d4c20887dd0e6201ac6808e011d12142428b8f6d19d21734593876107c23c7476d8ef10746114c59e89f304d2318c61480d10b9232843828f7d0ae51c165ac8cc30a12064c24a8185152a1c14312cad1094a0b0e5ac826316fe1d246e141378fba04dc3988b5e826f3db45ad80730fba03c4447872d1e3a1a3c6e0821b1d12380442386a31ae62f2c5118d511d9e3a7c6218b251cca37540ae89c31d2204dc2b8889d17223e6c5b085cd0ec23b6c7788624826f3a7c744815d1d223a9c6808dc119d204dc161815b18a91c262e28980858737046748bcb1b92377c7448b5b0e12352c62a84b9058520962708e7c8fbb29ec3b08b5c8f17223c396476196a601cc2bb8b25164e10b45ad86a508220e5c49880eb07c115165ad86a5072e0cb430241019b8235cc5e58dc902021514272475b8632012449e44e598622c6c6e08ef918620fde72c84a2853b0a7427283f71845129649284a48e133a7c6908a41026d0ece17583b28c332b446648966861337ac6f6872916c6219418445678d1e37043518a231d36210c15c44299a7210a2248cdc11a0219f46e48dd51bbe2d64674868f0d46288c5a98e390fba159c62a415d9b82340433e8dc91bbe2d4c6748491186234841518ca102ba3152305cb6101d203ac6a48c928ae71a3c6e0821b108e3a7c5ad86a31d3635447678c430b9e0d8c6d089cf16ee377c0ad82b91b910fc62568be30f1615dc1cb8c2b07e225845a444918cfa37246748ddf1862348426d839888db2d8c618407b91fe03bc03f807b04ad10a66808b5319d231142b3875a80e71734039421b8d4611ea039c07304360ba45ab8b250b462d64456882507bb36cc1bec2331dd901e620887530ba901ce592807316ba086c5b08079164a168c5ac8b57115a223c3b38e011db61a3c6e086a30fda288c23d8d0116a637544c8887300e63a244fa85cf1b92377c28b821b05d213ec3a78b610866150c5ae8f6d1b0e3c741968b5f1de21cc444d8b91039e0e8c1d088a31ae624ec2eb8d211d26362c79a8ee513c63bec5e18878839f369c6378cca80e72c9c5ab8b2505d23bc45ae8b5f0e623b6c2d18b591a022d4c6ea899119d21a3c6e086a30fda288c23d88731b92361c10d8b610a8610cc733846d0cba1d3c7008ef9110e173c44d82130636145c7b68f1d17223df445d81cf074a01cc6b985d71d263c0c4f18bc318a63e4c3848a551ee22e1477d8ee51bde2efc48d819707ba2d8c4768918839f241479540798b8a28dc447872d124e2b4476840738316073c305844700f201ca100c88f16ba2f5c100876085870df46ac421b964a0ba410d8b53164e10445b08397085a0e5469f83e084372d4c5938d0116ae1df41078f1d09220ba45af8b2516c22d7466187bd0a86369c1d083451d12223c568874f19d21a3c6e086a30fda288c23d8c8b1b9239946ea8ddf1de2145c7be87311db63e6c7b68d87132227d42e783631e6a0b0c700821a858735cc49d8cb305850df60928658868b10b45ae84a10822290c3be854306320a54256857b15a21714447818f19661e5c771834f11de11e423a83e50cea1d4c60f825b04e2275461d8919129a26745c442958632156421684110a86062c4dc84e91dc60d3c1a2847908ea0df402e8573052a10a2248cf1d1b821fb46e48b2516be39946ea8ddf16ae3bc45b0842d0a2e3df4174841116ba1cc476d820f115a1df47cd8f6d0d1e1a8c511847b046e08d47548e0113e621cc2488e8913ea173c1b18f351a4224ec680821a892308cc2a18491095a223c0c789ef069e0f92248c543031609441a78dba841f2d6410744299cce3b8c5988491091e248c30c83810851273e6d08af109b212c46508c30869f0d2c1a784689277361c49d8b569387387444c874115dd175e6e08ce91c6a34e42eb476f88c2385a297ccb104cd0ba65ad82e90a5e1dbc4dacb2516ae2d7c4b48e651003330c4568a430ef624b41d38b7f15ce2c7c590874910011dbe5ab876f16b625a42978b5f05d226c6661892d0ece223c24e872f15cd1dbe2978b5b16be0ba45928b5712d226c44e184dd16c210f42ba8e410f7a30d44da847f88fe1dba4e1cb5f16ae25a44568b5b05d22c9429789b113861df45718233143e2d8455d897d089e2ae45a989c9964e2bd4661892d148623cc573872715222a24310862f1a31270e5ab8b61087a15d4118845b088226d65a98065998622b43be892d064630d41d084530ea6) (ReplayFast.packedGroup 6 0x2d4c2088c290b92322435e887d0a86370c3e181b10e8a113457c826301762c142528d5517310aae5558de682cb27d42e785388017233c5928577001610b440540f38b8a222c5218b4b09f21242005c1af16ba24545ac867510fa2d7c0d78c2116ba290c3198b530ff22c8458f8c09164e222c2bb842d08a20e94212811b0b821b3c0b28bff0d7a195c17588e70e2a059c701843704e22b0c2298de7128a2d6c5588063193610b45218b530aee0af45618de7128a2d6c12f8ab10822142400583e5029a1e8419c80f3092e0aac57d853688a32c942bb8e40886f2d743778436884b2d743198a43112211741548db908a205d4226842488bb2d742278a430c6624cc133845d1da914e67448b5d1db630843988f351eda0d8a260cb5d085a15743728ed8897b2d643218851066111762a98c5a82c32d5c0d785b316ba2d2c5ad84c1086612f45ac845d074615ec0b08d068983247c2d98b5d148606bc319843311162d6c260855d0dca10946b8845108c232643a6853889832d5c2608b58897b16cc5ae8cc3097914e655389f0898316cc5ae8cc3035e2d2c25ec179092112ee5ae8633148622445ac8dbd0e46330c2fd88e715cd126e4798b0b0e661ce44668266892317147278ad1094a098a21bcb090ee910ae5e48658835f15dc0d7418d831a38ca214cb5d148623cc21b82511986189c4d78bcf16b10fbe41a84c887db3bc425f41af841a016c5ac8295076606bc5a943b396b62d7c5ae8ac911e637c448f8a43198624b4131872b1a362f5c09b83a5135a2132161cca51be21cac46d41af80b606bc14a8b2505860d165af8b5d16b220045ab8e4107420d12161c05b035e2d6414a8b2505860ebe352834516bd0b0e5af805b052a2d74278805b03cb0a545928b59125224945bf8b5d198609445ab8c3b0e921e1439588ad05861df452188f3163e2c8455887a703ca1f7c72083a5152218021a2c28d16ba2b240db8ca91c8217241d1845313e62cf461441b796ba330c3a9806b0822290c479825f124e30ec49e8c470e5606dc6148bd70b922b3c60e4295964a36ca09bcb5d141604da127cd0116a63704674886d1df2093c618425b8f962bda128ca4314e229cc131822f9876126a0d7c577164a016c0aec4ad0e5e36cc71e8b5c826f18bc31041019b8235cc6ea8c5516b222a46ba405b96be2c945b08577164e016a039c04904a1016e592805b16a6028c5ae87311db63c740398b6102023bc428b82311baa13043478dc1043638046a88873046e08d458c8f6d035e08241d081d91f361d4c6b9815d110e173c7be8363094e104409b83e4835f2c945b0810100b62d4c11b8235163231d409bc42d0a860d2c1a78d6f192d04065af8b2516c215dc039813700b62c947328dd5098234045a98b610a8610b42958ef112ae040428b8f6d0d1e370410d8db31c822d7476d8209074a0e840ec87311f362c9c6618d731e3a1244700887302ba221c2e78f7d06c6129c78183451d26171452184ad0af636240d785d704021fc448f8ad1121104065af8b2516c215dc039813700b62c945b081011c823df45938f1d1642082458f87731cca37546e0868f0b8a290c48f8ad10c7627b45718d890f0e37246ef8e0104b630c426d87291cb22da43778909149608ba12dc68f1b821a8c0398b2516c2016c09b8ae31b121e1c72a8e651baa13046a88e4104123e6c6d98edb085a128439885430a56158c5a98ef11a02145c7b688870b9e0d8c0ab84a71e062dec14a89711d26304c6b98a030a72175a0ecc28d03b104065b0842d16ba15dc40540c599d20402052c3b3075d016e568805b163e2c845af85cd026e096c5938f1d164a39945ac8cc30e6233a43478dc104363a245a980c516c201cc70088471baa13046a889f51de228ec0c5842d0a86247c7cd8d010a2e1c7c7b685c51c761c2425282eb017211ac2498f7d057236243c38dc91bbe21b474883ed1d5a029444c8edb129d0296216839701490ae65ac88ad0ef60b0a12dcad116a603145928b6100e6016c5af8e011cca37542608d511dba04dc5ae8397164e10b42e680a50e0e3c742a1868f1b82086c744884713ea173c7788d0119d21a3c10d8e891c02211c4fa8b61085a247c7cd85171eda3df43ce836307ea09f415c84db16e503165928b61085a150c09b805b123e3e6c744868f1b82086c3518d730f1612b42bd85c5111e1dcc5688bcb17c6288c7328c8b16b2375424889f51c0205747488ead11322d7c77883d3018a290c769808904b612942f9864311ea21f42b040c59d123b7479a85cd01890f4e73b875503120bac22f40c59eda3c7428b8f7d06c5029614e828d0a9e062c005839500f21d4c4f9832f131208dc052870b07de03144128c1880b701cc59281790b8a12f4521888f09f22c945b0854308562d4c09b80731cca247c256857b0f3e1dcc5688619031e0ab417588e704ee15342f981750ce223d4234846b0c12305c2b084bb00b6231c1e9417996c2376421585750ff605e419a8337074603ea080c10102b610a225ec07316ba2c945b0863700e62d7409b8b2508562d841cb8dd90a9e2d4c2e2888f0b6615d411b89110b421dcc568859d0f2a063c30a836d0c1616a473984bd123e2edc5e4896105d6099c0c487b88c6f16cc2ba861b92221fea30ac90308f23932214cdc11ae62f2c6e48ef90c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c005861a82cb3df428b88bb18a63bc42894095923e1c2203acad11bcd005600a80cb01e629ec2bb8a7b001608c453d800b00ea2d7c53d80cb111602545ac877d1b7e31bc1d183a10016149404b8f9b0a2e36f400a8a430c6621545a98411046622b44f78b27188e224432c8ef11e3a38046808b251efa059411a8a7b16be032c445809516b21df46df8c6f08a636f400a8a430c6621545a98411001608cc45689ef164e311c448851f0a4a0e841d18cc316962cf42848c73150e30a42b785c904ee099c0fc86cf0c1e239c32841659db63a246ea8ce90d1e032c5ac873f096e211c00587ed17a20ed45ba8164812f13ec451409594f6002c03a80950ce63c7406588551c023a246ea868f16b21cfc25b8847001629ec5ab8d890f0e0ed44fa8edb0b9e19d47788c6f07420e8c59e851f0a4a041c7cd8b5300d628ec6808b250a2e14242b4800b19d21a3c0658b590e7e29ec1da8b5f1efa14e46a4841918c619740ad856e812b032c00a891480f3171444a8ad10ed60d5200ac5cd16ba002c5a98a7b002a08ec11c8b2700f1005653d8b53002a1df4065888b16ba002c1198b59115a2c9c4f784110baa01d200acb5d001629ec00a8bbb164a0bd200ac01501961dcc3f28ad10b8a15ec7278b5f16ba29ec1cb888b001608cc5ac8b530822025433a866f11aa12cc26389611792088c133862d163e2c8443e86bd12ca1c3c388858c812b032c00a800b14f62d745a984110ee6222c1198d5b056e0fc41ca8753012e3a5200aca7b164e2d740058b53002a08ec11c807997ba03ac5928d56802b032c5ac8b5316ba29ec593800b002a0adc6ae885500eb0cbc1948d48802b2d5c284806b03fe025403a8079002a0e620e7cd01037333a432e842a836f354c4618a59035d032e0658b5e835f20442e6851a82873a9c6368d2a81972c9c065814316ba002c53d823116b2016c214877d001608cc71e818d8e9217b20a1ca7b0aee050c5ad80cb0efa002c53d823116b222b45928397177208d411b89f3039e223a0a1c0cb001608cc53d823116b21df42168bb9072e2ab402d891f16422c7c564814314f6002c1cb805b16a608dc11a891118ea0ce41748d07123e2b242bd81d50559050e4c38e4b0c920cc405c8a8117cd032e5ab800b14f608c45ac8237046a016c0658b5b13e614240a18b5317c21a9417e8d4904d215dc3a9806b08222d744798cc314862b2462389a517ae1cac0ea8acf036e2f9a0a1ca7b0aee002c53d8235046e032c5ad89f316ae2d4c35280788197016c0dc800b14f608c45ac818d0aee1094005823300b629ec11881b916a6247c5648b5716b208dc2e2888f0ee60ea40658b57075228ec38f8ce90d1e370410d8e891c02211c6c48787001629ec3518a231d5227d402d8231046a08dc0dc83991d3a310c70e88e91dba1c1c1f68ac9123e17140a1877316b22c947be8f9b1baa37246ef8f1d148e06bc33786710d0a340412789e71a2e1a5c56c8adf0cba3bc47728b691df60fbc1de8bc30d01032e60a8bd5128a0aec337867111ea279c30984c50e5617b42858adf163e21f47218a65033a02e41088643089a08140658b3c85772c7c0d7418d923e2b245ae84291486330c479892d074e24e4719818d1be2098c4c7898d15be25544ad872b08fa2c7c09b8643057639843878bf2835f2d5c1d48a3b0e3e33a43478dc104363a2470088471b121e1c0058a7b0d46288c75489f50466016c1188235046e06e41cc8e9d188638744748edd0e0e0fb4564891f0b8a050c4478b59164a2d4c7be8f9b1baa37246ef8f1d1ab62c844508d01049e152c34b8ee507de2f0c40488bb087e103c1f988111f26354c77886351df606bc1fa829f0cba178a1d4cb1f0016016c53d8231046a08dc5ab81b9073238046e0868f1b121e1c6e48dd51bbe35cc71a84e50d2e17143b9888f164615ec38f821b1d12211c3518a231d5227d474e8c431c3a23a476e870707da2b2448f8143164a3e6c78e8b21075217fa212c71f0d1e370410d8e891c02211c5ab8d890f0e002c53d86a314463aa44fa805b046208d411b81b907323a746218e1d1baa37246ef891f15922d645a9839718ea292475f8c310d2e181c1f68c151efa3e6c78e8b2511d23b746808ee507de2f0c4048ef10c6a17e43aa8d53053e06ba1ccc9f306710ab652485c5111e160c47a82ac83730e645ad805b03be002c53d857507322d6c1cb8b53122231d40dc41df96ba23a20dcca49123e0e5c5ab84fd087a15d40058911046e08d402d888f0ee6245c2c182eb084a06e468e81e303be38fc61482050efe120459287ba884b247c564857303aa23d21ccca7b00162d5c11a805b073215d40788b5d0a8a2d4a1ccc575122208d44748b5d06732d4c03c82e314e906be6748efb035d0af617e8b888017002c53d41d58e5e12b20d7cb8507ea39dc32e839882c337046808d8903aa2d5a005cb27035e0584005842d16be36f42bb8b250b1505862168b5716be15dc15e8339164a058219cc42d0aee2c942c581af16ae2d7c2bb842d164a202c6108f6d16ba1cc47788edb1f360af45ad871f1d3a3df43478d890f0e39e423d8f1d0a2e3a2464f8c8b1c02224c6a88510857b06bc5af800b025a047444585770af62c9458f8b210f52202c5ae863314862d2c7328b590ff2213c6618d6307460e842298b3d13e6) (q (ReplayFast.packedGroup 6 0x10b47b68773111e3b6c7be800b1ade09240c582eb1dc606341d287830f222c1440b881f147a1a44342857f048603020c6c42d0a2e3c746b185271bfe08dc23a84a7171e3e6c1b141799ae623147498f0306c63e6c55d8ab90ca226ac47d88e70f49040602d8a7b001603a40808165874a15ec0524101801629ec02d80f38a8610b46b18905046e092c58c834f18e903a6216804903b20fa2062c18d04c5024e5ae8b5f125a25a466180eb16ae25a45ae8b5f125a2c9453d85770016024c0ad81d914f6002c02480f2812729ec00580e9012608247cd409392d22d745af8cc3125a03ac6c4800b14f603a40ec8d731c6a0e94700868f0f0e39e46e08a231aa2395458f8b210e623bc476d8d01018a221c2e7889b02ca04040494165964a2d745af8b271e3a1cc47788edb1efa002c7498f0313c62f0c40481b7170a3bec772853f1d3a01ac2088319123e290c0ea857b1c2e0804567415b8ff22d74319888f16161cec410885d1596330c3b98beb17462a9430982630552113c2f688f10c4220ac3488d5c820335cc5af8ce91baa056c08085d7161e345c68a871d14bd056e6ea8d7319d204042eb8d1702b62d1425141618af60052074cb2514f615dc3b9888f001603a421e82290a4e150c720832709aa3524170863908f211cc0afc18f093903a64b48b5d16be330c49680eb14f610b407440eb8ee6223c45680eb02da19c447a8613031903ae43f860d16fd03a653d8577164a149c2ae8dd51f3633a43478dc10d4638045ae8b5f164e3c743988ef112d23b6c0058d890f0e0d446e48e551aa2377c0af8b9b01d203ac0dc82351a922c6416c8d0118ea05840758a7b01e6002a0b0cd7302c2221c2e7889b02ca3a742ff853f0bae2aa4080415f94f615dc59285270aba37546e08ce90d1e36243c38dc91bbe380435183511aa239542aa855916ba2d7c5938f1d0e623bc44b48edb00161c042088e9d09ee173c44d81b9046a08dc58c8d0118ea0fec0bc8d7302c217fc0af853e837329ec2bb81af964a358a0afc5d702be04020bcca7b02f2002a0b2c50900d60594480417980920764079416585f221ea079c42d01f6149c170863908f2321a065cb5d089e2c2c13f869b1b7102963b9889516ba18cc5218e4f17c62244100826702c6334203bc42311ea28c200ac91f0edd002e0058015046229ea00acb5f019601dc6108f6d16ba1cc476d8a7b16b21cfc3478dd5096e00540058e89164a2c9c78e80f31b7a145c5ab8d891efa1e1c73c8351076a322c4fa87070b9e22745c888bb02ca2d7c06580f31b7a02920b2cf9b035e3e4c6298bc31ac103ce00a8b5f019601dc5ae8b4b01e62d745ad891f16b2330c51a84bb089e108c4d587230572205c62d40f396be032c03b8c210a2e3df40b28f9b16ba00545ad8b271e3a2d6459280f3123e3db43988a431db629ec39f868f1baa12dc0058e8916ae362451d87871cf20d441da8c8b13ea1c1c2e7889d172222ec0d78f9318a62f0c6bd8ee50d2e10640e74165819600545af807716ba2d2c0528b5b123e2d7451a84bb08461c8c09482aa814b032c03b8b5d01e62c940bc8b5680ef173453d800b019600545ad8b5f16b20e5c03b8dbd123e28d42a0888b115a1df411989ef15c610b455684bd0bba099c20b8bc880ef032c005801514f62d6c5ab868f1b121e1c5ac873f076a3a246ea84b71cf20d4464589f500ee3c84079857b1ae638d43c58f1d164a3db438f8e9d1886387476e870707da2e44216816480ef3a240658ce9001629ec00a81f91f36150403b8b2516a63404052829f164e3c745ab8a3b16b21cfc3478dd5096e36243c38e7906a2322c1da89f50f3a0b9c32e8418814b01dc59280cb16ae002c00a8b5f14f607e47cd868f16b21cfc6c48787076a3a246ea84b71cf20d4464589f51a022c9c78e8f6d0a8228ec5ad871f1d3a310c70e891f1efa1e7428b842d08323bc456881b904fa290c102407794f615045ab8a3b002a2d6c38f8e8901962d6439f8ce90d1e375425b8d890f0e39e41a88c8b00160ed44fa8e9d188638740fc891f16be3e6c1cb8ac9164a16842b181ff109e217476e8b271a021c1c78e83ed042222844588077049a302458f8239088a18d420c82af014a19740eb8a1310de1482108cb590466213c6e181bb0b8a094a0ffc1f9002a2d6c0658b5f16b22c947788a7b085a15045ab8a3b0e3e3a2439f868f1baa12dc6c487871cf20d44645800b076a27d474e8c431c3a0e5c4458233164e3c7410d811b025207fc3aa8d0100ee226c72482111dba2c2c24d82b484732d6c48f898f15b227c210dcac91bce2b2448f84611a362f9c52482eb049a0eb2108c0cb16be2d6400a8b25001633a43478a7b0e7e2d5c6c48787076a3e6c08d81290eaa196432e84190c6907e600a8b5b123e07e2102c3631dba1c1a0fcc01516b629ec2ba81f915c600545ad80cb16b2002c1198b5f14f615d40fc843d072e150455684bd1b7a22b444585dd12221df44f7886683ff21443218e1483f307fc7b68d8903f235cc71a8b2516b229ec21e801516b61c7c74480cb0e7e1a3c6ea84b716ae1e1c73c83511916002c1da89f51d3a310c70e878b01e615ec78e8edd0e0e0fb45c8816595a200545ad891f1eda3bc453d854116be032c67483d31c02278c6808bc305da1f9c0b241ff83f23c8406541f994f6) (ReplayFast.packedGroup 6 0x145c156458394463954775423f9bd62c6c2ab823f003a2cc22bfc05b00dd15ce6618e068a8b314c29fc8bb0a7e0aac2a28a448adf08d42294569874a1d922b0c3fd06462d4c5938c488aa3106c51683e48a9b36245ab8081180d152e6c48b57010237043544545964a0fca267cb25099d0ab659282ac848f2c9412343d3964a0f4a173cb2505cd0ae659282b8856b2c9415a42bb964a0aea0dbcb25036d14fe592824e8a7b2c940514239964a08e229ccb2507c10db6592836c8a6f2c9478c4523964a148a297cb251b4d14965928e468a432c94498451b964a3902289cb2501f514465928c328a0f2c9464044f9964a149a27acb250a5513be5888b60899f2d8427784cf041308245ab44ef96c215d4593848109cb0c8c1fe83e301ca324a267cb6109c2150c26744e188662d82267cb5b16c215d42948b5f0752131e571877d16b62d841cb8b5d074a15d41048246875301bc1d444c596be158c4ba44bb89762d7a22ec1931cde117413240b5856e2d4c20880df00d602d225dcef10e6234b206dc0db188112e605084b7851a095222ec0bb08b9035e06b83b08967020424ecdd90142341a24dc41b149e1c4a248c00f00220cdc6f143338666114a240c05b08fb003400980e31375117622e8b5288ef10f426a847688eb223c741446d91a6200a176ca4105d911760a8875c88a32d7476d873109dd11362ba84d708661334285818b0a862d5c3418af30fa61f6c3d3806d033a11140c08254888b06fc0728aa2887f1aa403ace9b09b6396403a40d781ae0a6221bc78d0d5e0bf42b18609085a1542176cdc105d910ae5ab88ad0c9213d42f542ed9a6a0bb41de442982f61e3219fc9eb023e2d5c5108267154e227a19ecb19067e0cf44f2424796ae168c3de8b590ac622b45338246815f2d7c4c5895912a6257c2fe8a0b0c51027e2368a408133027c04c82568103020402d40a9815202ba212c67d16ae361c3a7835488331a8c20bca231d36379475a440396ba0b8c47040af815e095a0aac15508060482206c4db1cb227aa1fdc33703862a1a1fac4b708f61cfc6e086a287e3037c5a840a18a8602821f7cb5d07f20a621f6cc4b01ce2f6a156cc5305590e660ab8c651b410abe6c3839916ad0ab61568a25055d0f4e15682af855e0f4a1f4cdd310690f4e1f98a44863b0c7431143bd9a6e074c6768d34876b13840f843a98836293c55e42e79db6354443984f710e2129c4f18d39189e0b6428b82e6873335cc78643878d0e1c5a0bcc97902f10d8e2e187cf138209e21aac12b05e90aa638f8b5b16b2130c25c8dfb18020aa429e42798b8609e215acf6d1802145c15a434f96ae229c2c2434b9d82361c5ab8d730e9e04ac3af4035806a38fa174ce9d1b8e0ba2176c4d909720bb4370434398621f3417a43398d52048a197cec502450c9e0e58ec485eb3c9c77b42ed89b212c465042b99786354c15c42d793c60fbc39882d68207375c5ac8103096d0ba65ad871f04850b9e5e18efb10122e1445d8d53099d074e46581d285b33a743e442b990120ae216bcedd1a690af630980c480b7016c5a942af9f1e0aba15dce6506a103165bf80c4856b368415a42b99186133a15ac8bb13c6093c5e1840f18a60aac1f941cb9d8236940e542af9f2a206a156cf9308190aae7c9873484fb3dcc7c042539d263ab2127cf9b087d093670e84be8497173c25f42439c3a226a11dce1d113908e638c8b608453141c16b421190e613da100ce5509ed016e592805b001604062e68b270145016e592805a812726a4623405b820225a45af805b164e2d74661800b01262d6c18c8411112a18cc2e68a7b074a26ac6238c6f02b70c5c5ca87530b6e296a080c15b12d22d7c02d820101962c9c2e6810082b72d5c5af820100b602962e685a31b7a0292065c77316ba217459f815b0b7e26ac0654201801625a402d820116ae2d7404981cf96b62c9c18c84110b9a1fe4456888b0efa27bc6558a7b188e073c1f2834b1add073e5ae8633039e1de2100ca7b0b9a2c9c005809303f32d6c352828d0eb5073e5ae8b0b1945016e0e78b270422002c53d80930b9a2c9c0c68969039e22b45af8b5d198630245ad83190822016c52188f3111e171412d81f917ae080433a89ef0366201461d8e17159e05a4036821b818239240f989a48423016c565876b0b8a2f345ae8a4316be25a458f8b211986195444781d503f2081607f863d01822f8c61d8b010afe266470b420196be25a45ae8cc30016024c5ad83190822173453d870107ca0e841a3837900da07fe0318e49127a184c138862b134a142c15e41f996be25a45ae8cc30016024c5ad83190822173453d83a5135631bc63a81d7068e09c41bc8c3b1ac9075e18c8c750c0a0d2c53a41cf8016024c5ad83190822016c0dec5cd16ba2d7c4b48a7b16ae01ac3528379070e06f46618e1703aa30ea0dec28d164e1d6a0dbcf7d1ee63e047ca8874831b2d6c18c843d09f639d40df8c35037a31d449e82f914ea0d0c5c4417992ee17aa060c52f16b9024e5ae8b5f164e2c940498e651baa002c53d842d0a86399c28b805b1eda2c7c2bb8f1d12d22c8466187311de21dcc4478edb1efa33a43478e011a0204045ab8d870fda246c0cb874f1b7e39e41a887e3089e1c943388d5117a22dd444385cf02f225a4456805b0ff22d743198a7b0a86))) (q (q (ReplayFast.packedGroup 6 0xfe40458e9d05d202dc27841eb964e380403d8d731a0219f41eb8e790576354474481471636233c6ea8dc1130630c439e8ef116be11ec43989f51efa25a478e83bf005a21c41cc89e3178620340ac814991e607542b9414794f62c9c700807b1ae6340433e83d71cf20aec6a8847b10e63a244fa85cd119e37545a98f7d00b6037c78e8773077e020403c82830696267c6188edb0e7a0e640ee8ef113c62f0c406815915fd02de58d807b1ae6340433e8dc1130630c45208f7d07ae39e45118d5118860efc13b8f6d172205645e189e303da15ec600409d80f201fe5938c5680f725a40a48edb16be2d4c05b831d028e3df453d8ef1005a027403f81eb14f602dc5a9814700b60a6c5938b53082210b473f818b0a8601ec2bb806308a614e20f5cb5b1329078e016814f91e62b2436d8cc3176e249415e407f9d1237046808da50d46119c700884700b60a6c0538b1b16a6053c1df802100323db459385e30316150c78e8dd504ae3a6c03f8d5113ea21c45c881591786278c3838f35082230c45c382d6813b052476d805b16a602dc5af831d005a290c53d8ef116ae362414681e30a12276c229809d0d4a0be453a8329123e0bac0f789e883c70efc7448dc11a02369435184671c02211c0e58a231aa227d4438827716b61c1c4f18f7d005a330c5938f1d178620340ac8ac911e6094416141599eda07aa0a4c05b16a602dc18e829b005a051c5218a7b14560fe41cb8b5112de172c022809d178e110c171815903c5051e06f805a816f29ec5a9805b06da3b6c4b48b5300f229ec593841100b6037c0a7842d070e157405b8147029209ac15984871be608941ae836109050e1e7788a7b16a62c9c02d807918ae380468080811d82361c76282bb1aa210b428b8b5712d222b41b68f7d16be36f413b8c01077e3a247008123108e27d44388b271e3a00b402d8d5d1842290c3498f6d172214fc6298bc313c636846218e9f123e32642308ad30acd0db659380df00f215dc4cf431d80b6014414d83fd07e10c0e3988d6083bb3cd40ee408f96be3bc404742d79d8e260a15cc4f514c21232126c56d04990a666b989db0b41093660c84f8848733ec5a9407d9486247c6f38bc50ad604a431786430d4e35b203cc5cd01022d5c5ad891f16be28d453d807d00f2247c5ae808116ae016c52185c515a2242412188ad070e3572121cb591d72130203cc08116ae01e2091c0811b0e048c1938d0083d7145c2a241b595a22c7c48f808116ae1d9c5ac88ad0ff22c841a08dc30fa20c720b8cf6d0b0902a60f682d680fb01f453d408f8486093439881ea80fb1734047402d80b62d742e68a7b005a2c9c4cf839701c6039421c84030a2500b65938b5b00fa29ec48f871f005a2b447008b5d072e016c1fc8f1d1d3a15042e68f6d1ae60f5c76e8f7d0a2e10b42838b5f1de23754081808f1b820a6406b83f5077a100c1758e891226117c42383e71126106c0b88d510e0e092c5c8853f18a62f0c4f180a882e31a8c20c8e9b09b639646c485d116b502a63aa857a811f0e5c2a0842d0a0e2d645ad808116ae17e45a9407d94f604cc03e88ad015208cc0478eec8153173414a8b5c811f2c9c5ae839700b60fe42e6807d005a19d443b899f13a2022c1f38cc716b6106c57180cd085a2d4c5af80ad0a8e10a411a853d09f20ec417580c906da271449a89d304d213140b8861280fb0ae47008b57010236240168d7307ae37040da8dd500b62c9c06b84191aa22d741cb842905d60fe478e8133015215343b98edd0b9a2c8458f808b133e0f8c5ad8e9d042203247be82950a6e0c9474489c50e0e223c38f8ccb1a02228433e812b16be3bc44c1824b0686290469a82d71df62edc03e8303011d0ae65ae8b27072e10a4175805b07f202a411cc5cd01160f8c0648537064a1a645db41b58a462d72099cb5d0a462d62054c05b16ba0e5c07280e30152036e2e682388153016c5ae8235072e10a404cc2e31225023e5c282b8805b1734016406197be14fa016c02d16b629ec5ae839700b60fe459381b4805b29ec5ae8541072e00b45ac842d0a0d00b653d8b5d0a820e5c02d83f916a6037c030805b16a6037c53d8b5d0a8206541cb83f90bf228ac05080ad0536035c0c5840304aa3b2c2a480450242036c59380a9187a31d473d802d076901865ab808114560284056829b01ae062c2018b3d04aa2c3412b804500c2023c09080db11c602645938207026630f22fcc8ad15c6016c06f8541072e2c9c3fc8c3d133e2d7c20d842d0a0e2ab449f89651d79035e5ae80ad0a8e0e5c1fc80d68bdb195406045e3846232321e9c4931cad09f613e851707a516ae5218cc30b8a16aa2ebc57500b603747898c570ade133a2d9cd010c3916a602d80810092092425c44b380b615d4259443f9b1210fa15ec6d30579168604084b88127024c2d38b60899f133c02d458d866e111221dc2ff00b510a61f7805a85af0b5c5af43f58f56016a1dec43b164a24121adc3bd05b106560ca805a82070fd4081433f92e225cc2f5400b801615a45af8433115a065c19f82770c86282c6f0856309f62b445fe897f0b9610a424a86090b1a25dc0bc897916a61f6c0ce842700ba1f4c566835b011916362fe82fd12e225cc6338482885337842b1842918c205e2057c95d015d162e7b68e890e3e290469a84bb0b0b) (ReplayFast.packedGroup 6 0x132c24d40b9819226ac26583e315a229240888c310172155a088ca411a6a247c32784bb081a354c461827d0e9623446bc8c4f1a7216cc2bd84750b56379c5bf8b7c81931c7c7448f1d00b601bc0198b5d1db622b402585751c02304c2ab8c31148234d4571864f099612ec4b183e31aa6049414f87471492230c2c58427051e0e9c4a88a9c80fb15d45a9805b16be2d6c0378077164e00d46fe803316ba1cc476d8ef11d3a175c38f8e011baa027c6b983d702063a24423889310e208a403c8dc10d463c7421e8f7d1a0219f41a889831aa21c1c4f18bc3101203245ad803316ba01dc03e40c99eda134c28b851b09a20ab448884bb09e6050c69a40b991da38ea01ac07700b62d4c04f8b5900de2d6c02d8b2716be00cc5ae85d707420e8c2b48dd915a2193c46f8e3f006a15ec6f38111089e09dc32186c7086d027e259807780b62d645af8b5b00de10f40198b5d115a15d43be809f0646133c1198235046e02e45938ae308aa09a4008858d037e2e3c036844d125a2f4c215874900ed02e604f84cf046615d45ad805b16be0ea419183fd0efa01e46e08d870d522d640378f7d00662d743988edb1d3a3bc44568dd5009638046b9874f032e0f5c20c8ec71aa20804054887102ae278c4478eed0fae1a6471a8f1d07c634e45e185691012304c2ab8c4f05b212ec6a988c30bda05c2054cdc11baa260c6b98b591c020d0c71a409f813e2d6c054409f96b600cc5ae809f1d1a2d6c3cf409f8a2e3db403c8b5f16b600cc5ae87311db63bc474e871f1c0237046c383391d12211c44988711efa37540258d7307ae10646a8870713c62de445d8b271e3a2f0c15684bb1a6a29042128d0080972d7c70080c900f237040258d870d5202e421983ed1ae60f5c7638a231aa2150c5ad801d004212bc7b68f7d0a2211dc5ac8dd5013d03262a180c88243016c1998ac4819302e4219804b16ae1df4593805b065a0a8c0648b53158a10442b483a3074210d45ac88ad09f60bdc2498bfd090a06745f482c91416190c6f084b501230cac04883d281fb3db42688f7d0559032606b805a8173012c5ab857500b602e45ad832d019203f41cb83a307422d744798b5301be10446558b5b08220cb427d82f715921df40688759065601b4082c38901da252c2428ab5111903f6593805b01722d6c5628b52819302e45ad80c3964e016c06140b9964e016c05480b90187315c5a940b981522c9c2ba805b16a63c4c2b4804b16ae02a4267823116b222b4119877d0aea016c1d48b27090200cc15180df1e26022c1d08ac90172111c57187ff017f247c51a8a1f0ec6030205ccbb9087a1354172849308e6063c23a409f9c023a240258d87065e211c4fa80331db62d745ab8b271e3a007401186cd09b23a7403c87071886370411d898317223bc445d89e317863a7474484d905460ab425d8d35123e28d404f40a98066077a025c43d09fa012c02ac46301a61c32025c055009610f47be8b271e3a007401186cd00422d646ea80a91eda0fb423b84af1ae63bc40198edb09b23a747008e8907ae040c423889310e22e4445d80811b821a8c02d80d7003a193c6988e9b1aa21c1c4f18bc3055a12ec69a8a41016f30c44c18bca8153012c02d80d700fb2c9c5a985d711d1015602d80d701e1012e02d80d7008b03c45ad403396a6016c06f8161119e2d6405b802d0c9e00cc698891f085a375438f8e891efa151c5938f1d072e0fe47008709131617345908b1f0a5e262427c80b916be08cc74e80790ac6370468084991b4a211c35188931d363544621808f009636244568044809701e474e8ef11d1200b40e58eb7148202a45e1880902b213c2022c3311b86190c3a380888067016c1fc80ad016e058448f8045085a2d4c06f81510b8a00b4384898b003a233c5ac8ad10a8e2c9c03d83970b9a2c8458f83e30a5e14dc1f384f91bfa2d7c0648233046e10542b18555076e28341e083c3018602fc05c80550066012c28e82b70f62370c3218089036206ec3cc4055815a048427882a1052e09142478e4c808b2d4c008800f164e0e5c02d8045005617346f1404582c201ec03e800d00b62c9c1cb800f1d4a01e40228773085a039405b891f0a8e00b41fc888f02a60a8414b805500b60fe40b0802d00f6151c05b891f01ca01f4216800d164e0e5c0078ea500f201140a9810480ab12b45218be3176e1c240c782eb132611a40c4846b01fa2ccc2758055011a13b410b822b044d054e0568121095a290c5db8151031e0bac0c48b32808b10b402d80e5015a151c1cb83f9053601147518ecb032a062c0aa8121095615240a9824c80fb07ac5ac805b04d2058405b891f005a2b244798b21163e2d7c4968be7198602e4131872b00f907ae1cb82310a4902de05b831f064a173429b4161964e15d41cb805b07f212445a9814798ea0cd42198520816f2c9c02d83970afe17344e8409d9b820bd4176408b846a08dc6b4407b80f635cc1eb83bf04ee00b402d8b531a0219f473c847b14f617345938f1d1c023df415d8d51119e37540458c57013a2d6c74e82111b822c6c29e89831de23b6c618887102ae278c5e1880d02b20582045c07b1ae629ec2e68b27119e3754680867d07ae39e415d847b1c0235444398b5300b6037c78e83bf005a3a244fa81471b822c6c4c18ef1186207ac76d8397133e)) (q (ReplayFast.packedGroup 6 0x174680407d96ae361c0cb891b15c622b4354844f0b9a2c7c25082471bc2292c6808ec11306007c6188ded16d220b43e887a680db396464c406180f237046d286a30b9a2d6c5718b5f00b62d4c06f85171efa3db44678dd51c020ff42d48d730cfa260c00f8c3109b6396448f833d0aa2177202ec54b1b12002c0168b5f0e623bc45a985171efa3db44678dd516b22d6c0198edb00f237045938f1d1c02072c1a88201130635444388b9102b22f0c4f18707003e0d0c2d48ec280973624022c1cb1a0100d65218136803f002c0168b5f0e623bc45ad80331db601e46e08b271e3a38041008a2310e235445c884a700c1002e467800b16ae00d4022803500162d5c5af873100663b6c0408ef11c02153400f8e89108e37046ea843f1aa227d44388f7d0e3e247c02e8235046e2c9c78e8d89009615d40788d070a2e3a7438389e31786202445d806d148234d425d82ad1eda23a2036cd7307ae38045218bc9141e340475a835480bb002c5ab8035164e3c74700854d003e3a2442380811b8236246ea804b0aea058476d805d16b63a7448f871f087e3df44498d5116be1c1c77887310496278c5e1880900da35cc1eb8dd90a2e146c45d857f08a60fec650807d00ba2d6c00f803511d101f67b682ad097634d45208c3100ef260c5218bc90f6d01b600584b316ad01760058b5701e200d65ae8160803f002c5ab8b270bae2d4a005c01f087a15d42b184f907420e8c01a832d09f6228c5ac8b271e3a01b45af8035013e01f400f856317ee024c0058e9f087a15d427c8d871b821aa419684fb0efa3df45878b1300ee3b6c3988ef11baa012c7008d730e9e0f5c71a8eb5083234e417a85831aa2055c43889e31786202403f8e89013a12ec6a988c3036e1d2c46880a9078a2d4c58f805d15662aec1a7827b0e1102a602d8b27006a0cb41128b5280bb3a7c759814d07360174153407f806a016c5938575057d01b600f843d0aea158c27c83a1074600d419684fb114600d45af8b59003e10f42ba8563012613e404f807d17ee002c700882f1bda37546e08d87065a01dc76d877d0ad215fc3a38833033a2b3417e805b01723bc43988e9f0d523a6c6a8833910e63b3c4388ad118c21d245898877163e03fc2fe806d1b0e35cc1eb8ec701523a2452087311c0237043548dd51d36354476d815713c615a47be8b590a2e082c24a856f1bf609a469a8efb07d2202445d807f055a3db44d28cc281732d644568eec801710f42ba84f90afe15a4196877d115a016c5938ae3017206745668369157a0f94524891f015e002a05cc8ad02f20cfc1a085eb027a2d7c2c385fd01722d7c2778b0f16260e5c5ae8a05089e2c7c3ea40b98b9a13bc2b1842d09f1024e5ac809300b62c9c2ba8035065a1c4c2bf807d19562d7c56883a1074615a46de843d09f61df403b88ad11460d8c2fd88ed11ce1c8c7014093806a2772036c3fd0aa1007e2ba8035065a02e4568807d16a6104402d80df19562d7c049877d00ee027c5ac804b00da032404f807d087a2d7c05c8d731baa34046d281031c02361c1938ec106a235444398f7d00ee3b6c3988ef116b237041578425110e21c405d8bbd189e094c1cc89e3003e042c08a8119057a3db429d851716f23a2445d81d31df6374c156807f970a050a00fc0bb177a370402d804b006a0cb404f807d0aea1df45a980df08222d7c04980b915a201b4680807f16be01f43988ef100ee3b6c700809f1ae610946c383271d820d446a88dd5055e313c129839913c6007c2ba843d006a0cb427d8ad10822016c06f8cab01263df45ac88ad1d12074c77d8dd302a2130c6ac844f0c862c5c35782fd155e018c24a8485033a06440bb81730f66114c508841e81931fe41b184bd19d502ee5af807d0e6201dc76d8ef11c02027c6c38d01064e3b041a88d511baa36940818873017235cc6e08425110e21c4157805b009600d419685750efa2d4c06f841101262b440368f7d16b237ec05d874901921d2455d857508220cb402d80df19562d7c04988ed15a23b6c3988ef11c0204444c58a6d03e6087c74f8649105a3e340ab8ded13c6313c1ad85611df60fa47448add10120e6c4d2845101f903262ab8c4f04a60e644f180c900b601fa064ce89025a05440e9846c81772d4c02d804b084e2d7c03e809f006a0cb427d85750efa037c208809315a201b45ac88ad019202ec077815281930cb45af8b59115a03243578375155e054e559856482a32d7c03e87311de201dc76d8e01013e10946c383271d820d446a882530732278c6ea8da5020621cc443887110123a240e98efb025a23442288d53118609f43a58143964e3c72096ce8916b20e6c74f81218ef616aa088c94d0b8903265058a07089e0b242e18797111d01b65a98b5f16b222b4092812d053e1d1c5b88a690f96109c56d8ae100da2fa407782fd01760dd43d98a05141207344428578817315d401a8b53065a13ec21e8b270242004c00b88a280ef00d403b407d806a01f204fc03500fa03c401a407d96ba01de21d8b52806b3bc45af8b59115a375402585751c02016c5ad8e9d00f200cc6e08b5d1db61cc47be843d00de01dc5938f1d013e35cc3a7876707ae040c3518b530bae3a2438f8847112621c401a84f90ac601f40fa81f71a0219f41a889831aa21c1c4f18bc3101202e402d8b5f0aea) (ReplayFast.packedGroup 6 0x2de5f686f0813f143c03d81a116be169c3258b1113fa295c1bc409d94022fd44fd4069807e010401e804304ea00ac0138269164a2b444478069017a168c5b08ad109be024c0d088b3015e2d64447850116be192c0f48033013a2d8404984650b11027604e8849107e17cc58a8267013e27fc2a1842d074a14c2034c027005200f401f8b250056010401c804304ea009413480b700d2164a019c033035a098a034cb6109be024c0578b5916be192c0348b5915a2163c45e855e80d3163c0a080688173247433589450d821bd423040b7807e010401c8043005200ac012802704d202e405b8b57017602d644780b481772d8456884df0336080c27e850d095a167c3b98590816f02dc5ad40b9804e00f4021802b012629ea05bcb57016e2eac2848202816f2d5c0cd8206816b2d5c0cd8207056219a43b98082815f29745af409d810202743d187ad0f2d02a644786690d81027e02281f312810276345869d0dd9026e0e881cd0f2501a65b08ad116be223c33488b70ee612b436080810f2e05f437c8069039217d42fb82670b2e16642cd87f7137e1fd411189451282249c49288ed008a27fc1d2816f137902565ad84fb06ed024e26f807e811706c40dd87928107304444040818dce2fe4374407f911e19a435f407d96b22124607884080f71afc5fc86bc80f30694133404b93ee012c4fe407396ae2a9c3e0406f80b6349a034cb4f0bdd018e034806300ce1b9c45c8b5680db19345af405d99fe049a02dc05b1a2233fc030805b06160c34688805d197e333c670805b061a0bc4688805d1a2633dc67c8ce919ba33341898cbc80c3334c5ce8cd480bb33fc65a8b93196d016e18a82c5061a0c2c1788305060e33946738cd5199e32fc6608cb7195e327464782cd18fe31ec36c4007921a001a025c90b000d0116483800680072364001403791ae000a019c6170005002628a800880030b540004005834e0012018c083000900be01b8000805b00c4000401f805e0002005ca7b003e030c216801f164e016c5a98d0101be10446d285cd1ace3b6c29c83a10096002c0168045085a17345af87311de22c9c5a9805b003e10446b38edb1c023a244678dd51a023694081884716b200cc74f8f6d1efa3c7404087f916ae361c76088ad1b7a0c9c15d82a91aa2224c621887100b9012e6e086a3009619f414c8ec08097002c0168b5f0e623bc44678dd500663a7c0228f6d1efa3a2400f8b271e3a380415d8583130635444388c431722273c025405d9b422e44025c06100930c0c5af40338066002c48f8773003e00b4568864f119e2d645af804916ae065c57188ad089e012c2b480af12fe1e3c3ed897312f217f2025c05b00de15dc216801f164e14e44ee40498aee012402d80330142007c593828d048501265af88cf001600b4327808116ae2b444b481b50e920482019c969001600b4327804b16be00cc0408b570e92233c0da4033801600b45af87311ae60f5c32780331db6247c0228f6d1efa3a245938f1d1c02370446786a31baa01244238ef100ba103474d8d5113ea21c45c881591786278c79a80b680972d7c0058ad1005a012c026c10f0b55012e4678e01001635cc1eb802d123e012c73c82bb1aa21cc47448dd50206211c02e89f500da002c016891f009901b65ab80811b82260c005802d0c9e00cc76d891f008a3db47be8e89164e3c74700840d18623bc40ee8f351722278c030cbc302b1012e025804c80bb002c0168a42808b01745ab800b005a2d7c4b48045003e142403d805b085a150c0a4828d13b616842298273065229d417c8b7f1682116424280f7016a0ae45a9856301be104422e404580160424022405d8016233c5ac8b5f005a290c0f1404988ce048c6e04045805a00d6521810b045d007e005802d003e01e46e088cf1baa01144c18b591c0201241a18b271e3a2d6c7be8b5f0e623bc46808da50d460d4401985cd11e6247c5908b1f020601ec70b898b131e263418482e715da128c730803480932d6c00f85cd00ba36245ab805b16a6037c680800b164e00b40958d7311d20a6c146805100920ff42298d690116026c1f3405d80162d6c571801f159638a4005802d16b6233c5ac801f14e229cc55b8b5f009b07f410c4045803e2d6c0058b27005a016c5a98d0101be3b040e5867d1b1235cc57188e90b9a0ff4024828d1a0635a412f826f03fa3a8200fcb5b001601ec0168543085a2d4c02e80450c121a3c00f8ec71a0219f46b98073054a0bac3cf401f80f2370434786a30a2e3df47b6801f00f237044678dd51306011402e842d0a862d645ad800b005a380475b8c31023e193c5de823e808b002c0168b5f0e623bc402e805b16a6037c28b8f7d1eda233c6ea8b5b00663b6c03c8dc11d3a2c9c78e807b1c02006c00e8045130617346808da50d46007c1a88201186235444388deb09b639645c88241047a0ad46218e8907fa0132022c0451b0e362402e823716a62d6c005802d00b63404030867d012a1c0c6b9405d8016233c5ac8b5b085a01e42a184f516be2c842b187730a2e3df47b68dd51b8200b4700807d001600b4216807916be1cc47788f7d1eda233c6ea8b5b00663b6c6e08e9d164e3c74700805d0b9a06bc1d18d011b4a1a8c08180611d121c7c48f8ad1108e224c4388b9102b22f0c4f187071aa23a6c26d806c80bb)))) (q (q (ReplayFast.packedGroup 6 0x1c1214141807205042ec824797ea1bc2122c0251905090e5ad842117da1db2095cc590eae04aa029c75700a5050e3ab8c59028505463ab8150829b1d5c62c814c826f1d5c09b40938eae024a0dacc590369016e62c805b192902de05b86ec835319a401c86c882ef19a452b81770351090646480c2847f2d6c281832d06e1049e0938756847b02cc12c422f883a0a1c1c04127824e027a115cc2f01932cdc06440c3966e030a070cb3701c1048659b812080df2cdc03741ad963e06b20bec17d117108463e287a700e213fa002cacd09f60014246420b8c8e1b9a0b7c21117ca05ba030c20b17f601846d442298c96078a113c64b0271088e33b867904c5088645786690dd908665288217815e0f92021c10f0085084631786f50d89020652b808080871b4c0214083810616f2078c0f111690326064868c8137026c6d4420b80c236aa096c8b30259050608e8140840f10bc53c41a79252069a0bfc5df02fd080e08887f284032d84015852883fb019c1b840ef9e5203ba0fbc9ad16c1069e2ef81a68247048c455407180e2179c5ab41f59e2201ee59c8f2500f507c677f89e101dd07be52986e683db0e5c2a3853281a7120c069848a83d32b6c57086ee83c72d6409c81c500f107764d989b704c505fe3b48042822705fc0f8410d8226043412c41d3915e1c6a0e6c8fd0905072e1c78b6a8393252c49b821d04cd00e637a803880e301c42f48b5a82c32d840e4844b02c200aa0e4cb610a8e1f0c3df8235073905861ce816083770e7c4e841b78cf21dc42f08172825b19a4440412395d2048a03dcae900f5044651381108187214c061409b944e026a03eca2700f9014e0298a270259018651380608287289c029814282a3014c5138150829b014c513814d1c0904de5138053026d049e5138053024d024e5138053012506d602d886881df2ba407740f195d23cbc07841a78cce1e04487414b95822b1c5b64141823e1764013412b80a6289c09b814b02820e0a08ac1a716bd040e2a7812a80c7018c01d405b944e04540818d87134606d402d41038136016a029c0530b92040a0dac07d00c106c60f9821d0f19016602c80250075059e0fd80450f1904f609e81670dd104c6098812f0dcd04e637681390dcd06565ac863f032906b637c86fb16d906a613385db004d015e01280568103192c040412b815a0682049c093058e04aa0cfcb5f033e2d6204ec09d16bd069e50586410d5d069643182668343062c12c419f8c861abc0d487b0828b051409a86e8833704fc0b486e880f32d7c32586af009601e4376419590a21ec20c8c5bb04c505f652b864b0bca1b9a0bcc6f117ea1baa0bbc6f50c821bb20bac2e104a905ce2dd866c82e310c4217825482df18bc37a86c2808f0c8c072804682c32d842a382370a5905564578b5882a719dc24f40c381861a220a0c1411b6d04b60968d9282a304b46c6414d9062050e3ec87430cbe05062be813787a204b609382208127024c42d412b81260ee2093c0930791048e79680f080df384403741219c2601ba02dc05b1b5d045602d8dac8127212c0498cda80c301846cb409b80c2365202dc06100b6366203ec07d1af9018608a86ab07b60f3c030809b1a89045603e8d80822301f46bf40f19e7e03c2077cf3d01dd01ee79d85a500f63d22037ce2300dd038671080e08193387c06440c39c36030a029cc6b00a5040e634805281e3206403d8f4c81df203c03d8f4a80df0c843f5806f1c61038620487e100de38ba064c4070d2a01bc71640c387be194c0378e2a80fb0f2c1ec80610799014e1b3805305f60d64187835300f9010e13480428097012c5af40bd84ea184205ac37316b501861dd80611a3e027e68a8d170df9018605e80b519fe018405a8cff017a030c04f8cf119ae0d9c02982fb06b20c3c03e835318d22e0c635406199d233bc030809e8187334c0708cd481531714054407d80fa31f205ac0b51a1102f605a8d0a80a7014c65c40bb84ba2ea413040b996ae22cc2ec87c680df389c45b8e2480db104420980698c961b9a02ec5e50bce1aea02dc0b90d6e0b2c0cf809b1a8e0b4c036806900b60bc4185830d1a4e34546948cd3062219846568cc100ba335468b8cb70d9501766678cbd199a338c67b805d1a1901a60348cdd00de1ae2036c06f058e01b467b8d0f00b634a205ccd851b060b3c358809b878e02e405a8d0f013601b467c40b99a4a02d46848cff1a46345c5d08d14816b026c67a8cf30622027e0498cd88137024c0348cde81270dbc049869f06be0d5c03e82d08127014c65d407d80fa31e42f48c7a80fb2d6c03e8c7b0bce31e203ecb5718f601c463c407b9e8202bc7a1406d80d2338c1c880530cc501a61c68365197a014e65a806d196d010e33385b70b6101065ab88b90e9217aa01fc67b007b22cc37340278dd6009c01cc6f704cd00ae225844904a900a65ad837b015d009e37581750dcd00965948027005600f40218041007e0094034802916c2024c029827504d216bc1bc402980520094034802b00a60de401e8043004e01a401580410a1e00fc447807b04ea09a456885ad16ba175405c80bc80532b4401c803f00520094021809f016a2d6403e808b8c962d7a03ec88f0116026c03e88b70b1d027e013802500d200ac01e804100a600e40218275005202d45ac888f013d) (q (ReplayFast.packedGroup 6 0xff44c440538126268c02943279136278c091832686030c04435405b80b621aa197c0b3093d0a7e006829e843b281410e41bb802606ea095c12b0407049c1014329919e2d6415b4215915e19a410a405380a63532177c169028a25fa170c67b00d108562ed86f705c104fe5ad871f1d3a310c70e8f7d0a2e3db47e38e91181615c410a87311de20bba09ac13f026a2502193c0ef0699097e12f8750861f364418743259226267a10acedd04290c866e0831283b72b545ec82c903b6099a18fc2c904ce170c3cc431d91120cea113c8af044d06ee07181ba8177225c05d4127824e353463b8bb505c90c565af864b060d0c4e5d2831184560324773415199fe027c0a8430f9a9a268c049430d9a72268c16f430b89f62eba10eca090faa1f7a0fdc1fb043a251a184c2991d9d0b061608a19142a099a183cb5f14ae0362049c0931a9a31dc5da82b2836b0bec763406f836a01ba01dca6b0075014e17d805281c337dc07040c99bee032204dc09b1b990c1604d8dce80b7026c02d406180c23732181c0611b9d0c06030805a825704ac41d42df825620f2101c12b1b95049e09382028223049c08840938126080a0d5c1ab16bd059e0b38b5e848702bc16f41a9844606a20b5cde102d5022e208808a82a71914403815280df21ac121806e808724bc02142fb81260442021c5e10085059e5ae8167140e1e4217ac3e505e701b45af42b7915e0ada178c09b1b82016c60142ef9eda227409181f108e10bb60578a2f15790ba64ed8254816302c42f840e781ce11a20a6c223029905e62ef88b302f107ce0f98b5c85cf09043e64025804a095216fc64b0f1107ce20281f2849b179416f424394460a6201dc03b048500be126883c803f00bc00f40d58e920352172c1270cb50b8e1cb8ea485c3192c16fca570de509b62b1826c85b7237c38942d9916605b216bc8af1ab50b563e780bc803f007c1b8426d833a09b40e941ab915e192c0d541c596b222bc32581c485a70b6c17942d1883a0bdc35d42478c5e091a0f9cb5d015a151c0f942cb8df62934376407f8b8a01fa123c6f51416091a163c56316221f0a045c0af0116088215ec43d1ce907065ad826503820bdc014429794ae01a2149cb5f11f20362147cb5715c62e32145c44b08a508567728f01114a048c45d82151089040e14d8102851319a43178a430dea37a20d4c2630bbe237204dc09b1b36018403e8bb2826329c4098411d823a06a2067c31b019d09f613e8b5c84d702bc4b6425d90c60af211fc75900620dc20f9c1f316b908be46f8bee82e71ad41318c3b044605ca01ec5df0cf200f20f9c2df0759011602281f3128d08567c98f8316aa03bc722416b8d5e05ac1ba420b852e0a2412e41a9823e17040d441e396be294410541db8b862c8a0e5cb5f038a27620e0c39314c506c647d8b7e8357294409c416f86fe0e140b74139827201e20bdcdeb1bda0a4c65082890716072a0b7c28b045d05ae17e802880b329ec5938b2508660cb42e680590a0613542668c37058d03565ac8b7f03a5018e334888f0b3a09aa02cc32d0b9a2b443b9892b00b2223c3348a430b8a09ec0b7859d04ce2aec53b4059865a17344958ad1051e1dcc165854303562aec4478d7700c602bc02c4063865a17345908b1f186e150c4958b5f15a21dcc5ac88af0c96018c5af8b590c9622bc19685cd157624ac56887730cea21fc0b5406399960354295845701b21abc17e8a0905de16740e285c70b762dfc47d823f03820f54031845280b330dc1d08543065a24ac56881c108a6244c0338059042905ae61b8b5f065a140c0e0845300ce016401d85c712fe1e5c2ce81b102d6099c2278277033e1e34304845702f506ae5af832d0b9a0c043898527190214a4057845716b208cc0e988af0c9607140f181db0d5e19dc33c887711ce113c13181ab13950a3e1d282c684d7223c135407b80f60a3c78842cb859629ea0f1c0af0822078a167c7f9059b22bc44042cb8aea2c94163843305d6140c1968c37099a2b4c5e08a430b8a2aec4a142c78a8610cc334888f0aea32042948b59058b22bc1198d5a83b71abc5af81e3038a19d422789890b86066c2008940838f071c0ed87ae81ab01c403586e6819f137436e4069915e01a205ac0cf01aa02d2023c067008d0afe6fa80e0857b217c5b38c5c8573170437b86c0856f19a46ae41318d6a29cc30988af0261082e32586ae83df17940f7404196ae179452b820b02fa010411141ed846207b213ecb0b04f9082e45987770dfe088c105427d8c6209f20a0c11d02810a0e0d382628263192c52b8131050508f62a9823c856b222c09642b38126196a142c5e5117202020a1cdc10187050c1208c71018508be117828507010ac62ec87da824304843f7406f80de1fba157c12111050aa603788828137026c648406180c23242070ce0f01c108461a082108087042402141b7924206da153c07111b9074e5ac864b03a505364578138818705340614141823e0502150c8e50f21091e3208664804f00e412380268343150c0d0429f963229aa10fc31916b5001e10f800685333834070428f9df634d2143cefb03e9032670480c88507088c13185e10cd909f65058b2c84f716fc37b81b284df02bc528871284d700e40d9424d9b0e09345ab4261912e2202126c151194d090e2e48ca8800f) (ReplayFast.packedGroup 6 0x2c945ab81411c820e9404384f080ff2d7452188f317ae22bc3348cc31592249461d8b7f0d6a1cac130807f126602cc0d0408796ba290c4798bd7034e1df466188af0cd2249461d8b7f0e56098439388ef010e24ca064c01900f20a545928345003201e45ac8295164a0ebc5af8019052a2d74278801903c902d676b81a4810f063c11e407f823e04d401340798aee2c9400c815c80d737046b98dd505be2d64173814280c701c40134019964a2d8400c81be803719a416b401996be2c945b08577164a255c6d98b5d0032295c5928b610a8610b432580431cca22bc10a801a806719a4447827a80372d6425082c70b0e06c40e5401980c600cc59280190b9a2d842a1842d03163b8c146824909ce2d6c0df8e410f7a0e8c2298479167a019c14f83d500350066031813700662c947328b59115e37545ad866916c210b470085430e823a7c67481111b8201846b9888f0ee6049c13d8ccb010609346e48a2300de14ac0968edb1bbe0a644498563074a173c00c80af082215ec03c40199eda2d6c7328b590cd22c9c78e8ef116be1cc445783190ee6223c041827b00b23e6c70085171d3e0064698822b02ae3df4193401b96b60c64284837102e2019c0ba84688033006400d8a9880672d7c09b806316b62c945b0842d00662c9c14685cd01921a94208875307c20e8c22989f3167a09145b0854316b610b42e68e65164e19a4146850900d61a94208875307c20e8c22989f304d2277c61485c900fe02d404380fa81932c945b0806316b600cc77885cd020e3e6c7328dd5026e2c9c78e87310cd2027c67481111b8203247448e0105523a7c0308cff00a637245118ddf05323b3c6218f7d01f62d8421685430a2e3db42958db30ab23b6c0a8813f064d021e0c58b61085a150c295808708f205b205ac609016a09920b6c1e108dd01fe5ac8cc30a12064c24a8185152a22bc3124033964a04dc52185c515a212947328b590ee612b4447866902da01fc4578881125200ca05ac0b5054909367328b590b9a36cc107c669058905ee5ad82d104c904de5ae8b2516c219a44478e65072e2d6445787730106332c720412b9b8235cc0938dc9025604dc0bd41bf8cd203ee07d888e82f708ac58d8dc1062608ac1fb416d911e19a415c8b4882a3173c70e89c31db63acc26c822b02f60a7207dc23304620b5c5ac40e196c608aa031c5cd00c50326030830080cb01c4068406380c62d5c59285a316b222b40704063964a168c5ab8b59117203240328b6116ba1df4334806309ae168c5ac8b610866150c5af8cc3065a2b5c0df8c351b4e2ab407d813b04e61d241414063911e05b46658e410f7a158c5ac8b5f074a19a4447827b16ae22e455d8aab156605fc5b88b7f089e027447b85c500c504ee119823103a504b66d38669199503261078b2516ae22b406480e18cd20f72064cb5f041e2d5c5928f9b1eda370467481fd1b9204440308a2306022d7476d873101922c945af8b5716c210b41078b5d148622b43be8543025a0b1c250888f0c9619a4054827b0daa1b5c53489d881930a145938e9f0a2e399478e8ef11baa377c09d8f7d01c2048476785cf064e055c064412d96ae1df4119888f025904fe6d08af109b212c4650822a827733a409f40a399d20542032cb5b0276028c4da8b5700ca2d6c4b480a316be04ec4d8406581462d6c5af813b164a2d5c4b4824d055e13745b0843d0aea39043de8c3500ca11fa157cb5f16ae25a44568b5b02762c94051824d055e1df45718233143e2d8455d897d089e2ae414289c8855f2d5c5b0843d0aea08c422d844100cb0a14032424d96ae2d7c5ad8969014604ec4ca413f99fe027c01740a396ae1df45ad813b0146065c48d8a43123e2b442e289090511028e4cd8b5f164a04ec5ad8ce916ae3e6c5938f1d027e17346e08ce903fa37245928b5b16be04ec59389691cca37546ef85171de22d5c1428f1d1f361cc47b6811100c2288c1808d8701463b6c7be824d01463b6c6e48e651baa377c5b08543085a145c5ab88ad1e3a2d6c57187311eda288c0c58ee3092e3804037829909ee173c19384a70456265a126cd730e9e0b9469c824d024213dc2e78327094e032670080c8827f290c48f8a3512d217347328e011b8207f46e48dd51bbe04440308a2306023a241578e9d16b61c7c4498299027e08ac4c2424d857e3b9c070413b827623045928b5d16b62d5c1268b610a8e30cc16ccb5f050a2d62126cb2516c22d743fe8b27164a2d842ba8b5d072e2d5c6d9891118ea1df45ab8b5b16ba04ec3cd41878cd222cc32086f5049904ee592834902762d5c33a888f05b104ee5928b610aee2d7409d8339164a2d842ba8339164a2d842198b5d030e22fc6c38ce91ae60b946e081fd1b922d5c3a78ba506722c945b084331dba2d6c38f8e9d1d120444030830114460abc44985cf16ba153c7b68b591baa34e40708707111e1d9c45681970fae380478e83130d2e3b945af8ef11df612fc264812301de3db45ab8517103a13440fa84e286732d6c38f8e8916ba3b7474e8dc119d207f4088806114460c0470082a91126173c14c870709522d5c3be8b59164a22b459385cd1e3a2d5c5ad8ae31f363db47be851716be3bc45b88b8d0eaa0c9a0fec1111d8d05c6218850902e227cc0fe41ef917207ba09fc13f16bd0cd629a81268667))) (q (q (ReplayFast.packedGroup 6 0x142c027400d964e0ff4191800d0022111407289a106d60f9209acd8906520bc2029cb2516c215d40294117964a045a098cb2500a504be5928200825b2c940b0412b964a1652094cb250f8501b602c8b570ac609bc325806d14660b840f7807101b20bf404a406d80b22d5c137864b115e26241f580d90cea0bf4036817d00e20252029c05316c1049e5ab8186822f2d8409381170411049e5b08575164e039c272411796c213842a18b5b16c215d42948b5f14ae131a088c11116bd02de5ac863f016e1ec2089c9db0d4a12e2088cef10e620a1a083c22d1ba90406197825681f72d641148b5e81e70ca424e40e196be19ec07040b7834602da073c01508f9013e5ab81810226067402740e196b207140d540d58a8e0e5c2b181ed155a2d62066c4d70316039c4fc4075813601d2065cb5d073a07ca062cb5f0c9605345bf81ca818725fc12f8940818307a410e8044816b30ec05540b3874a26a44c440b196b2046406a40ab832206a2054c3fd013d029647d831480772b440b982631876174c097803a8147150c05986b30342057c12c409f94ae087c10c408d96be192c0f182170d5d022e5ac8b570e8e16d40e887c481030a0405a8b5880ff158c58887bc80d70384520406584da1222017c09316ae361c3a7802e80c7018420b4057866e070c02b405f815602c202dca430181014e2198d6280832d5c571892d008101165ab88b916e20112027c7d30f4d00be159802e80730eac1214025804a38fa019c30500b500be793831080332d7450382a0802b25a459285cd002a00cc5ab87f901e5005600c80fb00662d5c457866906fa007c03f8015006617340178a7b087a1dcc18d84fb16ae19a44578eed100a2d745af8cc302822acc55d8ab916e205fc062844f084623ac08b878311ee154c13382c700c500ce03f802f0b9a016407d8b5c805f02940198669002a2d745af8a7b00720e9401788b90282192c56585cd1dda330c5908233100a013c58f8b21198622e4776864b05961bd4123817910c221644138b7f0c262db458b8adb006e0332027c1a716fe184c475804f16021dac52180a90c562b6c0d6404f84fe099c39b842d0a86399454982c7038d00e601788b90b9a3bb41198e40805f00bc019c2b7003100be00a807f16ba2d7c590805f1d3e2c9c78e86690c9622bc165802f0066223c58f8ef1003e0c643988ce90222027c67f8053060635cc0658b570a12362476d85cd0e820c047be8e01056e356c14c8dc100ca048444388710102030c03587e914be20a441b803916020b0454d8a0e805f007c00a8b5d16be29ec2748ef116ae2c9c78e87311b12028c674809f19fe014c08883031476032476d85cd00fe1d041808f7d115e19a46048b211c020adc14c8dc100ca0484443887100be3a7c040888f199639943de8dd50ab200bc02782408103094c6d089e301de03c469b8d351df607d4040405f8cd2192c45782cb198602dc02f82970df22c3c4b5897b029604c46a040819aa6230c1278101081d017e325808112e60c1a027c509003e0c6400a8deb09b62ef458d816f00722a6413288e30116017c02786fd011904061f98517055503ee4578669111e1dcc5d6888081e71df415a40678b7e019a075c00d037503a60da82fb061d032e1018720819334ec390402f861a00ba03fcb25056e01fc052c5cd1b66021e119801b8036223a03fcb5b16be2d7400c892d00850056592801480f3111c15e4015802a007c0804015964a01e44b48b5f00fe2c9c5ae8cc3003e00545ad83190822225431985cd14f60e944d58c470cd2056a03cc0a512d22d7c03f808701962c9c2e68078814b2d5c5af808700fe0292043c01f12d201fc0438b5716ba00540e7408794f61734593801f002a07e203fc07f164e03a400f8a7b002a1734593818d12d201fc4568b5f16ba330c6048b5b0632104400c8a4311e6223c2e2825b010e2f5c064867513de06cc4028c3b1c2e2b3c0b48071043503a600c8acb0ed617145e68b5d14862d7c4b48b1f1642330c32a888f03aa021c10240c996be25a45ae8cc3003e00545ad83190822173453d870107ca0e841a3837900e207fa043cb5f12d22d74661801f002a2d6c18c84110b9a29ec1d289ab0cd231d40eb834704e20de461d82a680ff007c00a8b5b0632104400c81bc802b005400c832880f3006453d801f01d2059400f8a7b003203ca00acb5d16be24b44b48cc301d62d5c4b4801f14f601e40ec83a5111e006c5ae8b5f125a2b2c5928a7b0aee1dcc447823310fe2dfc2db81b30b3a1ef42b18b450029010e447866900862dfc16b407994f610b444789690372083a032cdc116ae33a40888d89066a372467f80a300c9018e0928129162e091c08a826b1046018a033c5d900cd014e02981fc80cb0c8451d812a803f29ec00f823116b208cc44787730cd20b3200fc01f14f500e64578669054600e4013808b00c900ee01d826680cf1bdc4d382d4808b0ac4227401f919e2d6400f82b6807707ec022809c803f15dc106801916b20a541d98b5f00322d6414a8b2516ba290c4798ac91986094472083a517ae0b0c14a8b5d14860064479807916b22c940648e41074a2f5c1d083a319862b24043828d0a12114c59e89f304d2019c03f8be700760f5400f8acf05fa1cac4d2408781920a545ae801916b2330c12888af0cd2) (ReplayFast.packedGroup 6 0x124c5fe8485033a08441648a0b0c8637840b58090800710d4009800316b219a402a8b5711661df453482a3004d007e33a8b9701b9004e06b8014800701545ab801300e2007c2ec80030511007e038832d082213ec068401380aa2d5c2f2400380aa361c6b9807d1d8e00cc7008b570e9e0c0c67f82b301920a640908ecf1d3e00042198575164e0054196801d004212bc7b68f1d00461b3426c82a304ce0c7427d8dc101ae00bc6e3808f02463df445d80031db60e5c248801305a60c92001ce9f1de2055c0f88e9f09b20084011801d055a044469a8a4102f63a22000c05516ae15d400a804116b60cb4000802b072e0e8c1d08b5d11e6000c06f841119562d6c208832d09f60bdc564877d01a21d6419580710209000e000802b072e2d74479804100aa2d5c15188b300062b2400f802b072e15a41518028803f00b40008ac900aa2d5c3be8003015e00ac1cb8b5d11e60e840208b5b065a0084011801d0aea10f427d82f703821d64076830b090a2d640ce8045003e02e2016c26716ae1df4057839716ba0e845ad832d0042008c00e8575087a13ec17b81c10eb2034407680710616187c5ac8ab5008a32ac4a5401f82c6007a014c11b024a016c5ae40038aea01045ad802b072e01541d083a30ad20cb45ab82a3000609f4014843d012d00a63b3888903b5000e467804116b610f402a8b5709f61df40158ac905ee0e5c5ae88f309262d5c5ac864b11660e5c5ae8569003a0a8c00a848d090a158c28f8519033a000c08a86af0f6600a412e82670da2071c0e8885715261e9c58381e880532d5c4598028805715d40208b5b087a13ec17b84f90aba2d64249804f0466146a014c13d017100060008575164e039c00a83fd00822d6c4c480e5005613e406b80230042107462b832d0aba01b45ac400180822d6c593801518ae008c010841d065a01545ab8575005a114c145856f09f60bdc067805d00522d640008068805b15d40208b5b00460cb4010841d05ee0254016821280830154593801501ee2d7405b808b18ae01044b4408b816e01545ab877d164e0a8c2ba801500ce022c789856900aa2d5c05b806704622d6445682330efa295c07b82a315c6179405f408b96ae08c45ac88ad0466192c2f2808b02ed02260938197011101ae7008e8900aa361c01982a913ea03dc76d8b5d16ae2c9c78e801d00461b3426c8e9d06521c1c6218dc10476260c0918ef11176278c0778e9d1d12136415182ad022234d448f8a3500d502de07b81de80ab10f427e8055020610f42ba8b591bb2150c08b801501ae114c13480b6822f04c40434103802a035c02c8b5a816f02dc00d40f783d62d642bb80ba816f08cc5bf84f50ac6029201ccb270aea0e5c00a83f90922051c1cb8575002a12441fc8547015a004c09685630a0a14bc5ac8b5f046608dc4578a570c96071416d822f0cea089c05b8267052623e401c40f5912e39aa052c0a516bd031e16e80c701ee099201dca7b12d203d4216803b0b9a0054081810f87fa03fa085c42d01ca012c18b851281ff2b445af877300be006c447857b16422c7c11980ff035e128403f804b0119040e33480f50ee609dc02f8103115e1dcc492892916fe22044474103911e290c30c40cb872e0fe410383bd0ab502ee5af877300be223c3348043019623ec03f8314807700ec054c233119e2d6400d403b92d2017c00a85cd16be192c081804b00760c640548b5b00fe036447d80428077040c2b485cd16be03d43b9827715a201fc19480bb0216042408782690b7200ec229859d112e39fa05dc5cd16be017c467807f06520054053864b115e1dcc33480bb100a2dfc083c8e70ae502ee3d88881052202ea081c5cd0a3503e602f814e81eb29ec1948543002a029c4b48b47010d03ce35284b681d728ac17140e39ae601f475a82890945037617982f500961c4a001cb5916be192c01e88ad00de036421180030165036e4ed80b08133005414d805f16be1cc477885431b82040c76d8871024614fc62980ef13c604fc6d0898309b212c4083405f80be29ea03dcdfb1cee01ea02fc05f16ba04cc2e682950466223c16b405f96ba2c9c1cb805f05d600541fc8239002a2d741cb80e501c6036c00a8b5d046a0e5c02f809881a70ca44ed8d490205033e2ae819901a5032e1188155199500e601c83b0818b15d400a80eb0aea00541cb8547092204ba061c575002a03747898c570ade019a009c013072e151c2ba8235025d007e061801e802f00542ba80f28023004400b80ca816703145ac40759b1201d2058c329097101e605981f680df042c0584067822e0052032c2ff0029017e1f78014800b001402785190a3e017a028ca2300de0c22027c0650919012e02583a114f5012e53d8045802a244c02286750ee6012c0c1854301f203d412c404b91120b3a022ca7b0742005411a8912801b003402c807914f60c8c5af864b074a1abc006805916ae1d9c02581150592011406c897105fa13ec00088ad0272099c5c48066800329ec1918aab10ee2d7c1fe8a331892192c33a82ed074a0004006805916ae1d9c456804f00a2023408a804b089e0b240a2879680f32d5c3b388ad009d014603f8b5e809f2acc5b8400d96ba0e5c53d4001801a000453d83a300f1003600680cf16ae22b402884dd06460a6c53d83a108a60e8c61a877d1342)) (q (ReplayFast.packedGroup 6 0x42e68007800a000c00a88cf02162d62000ce01065237040008b27000600540028c5719fe0bec03083fd000e17344c4800914460a6402f831916be01e410c8f6d1e3a145c21688cf16b2375432589831efa088400d86ad0d421bdc05d823302ce2d8c74f80510456371c04c80fe800f17345938003002a00141fe89890742017c18c8b5f00f2315c10c8773119e2d64006800716ae192c02f8b1f1486088435086f91642180c060400d919e2d642168003002a001418c810e80130e841d18b27000600540028c5719fe06d40498d73051a0ba2003c00301b60052002c8cf16b20adc0078dc1000a35cc03e806100060022002c011001e3704003800d1db633fc17d8061000900460078dc10006361c04d8009800a3b6c1ca85cd0011003e2a188cf16b222bc216877300062c9c01d805f002a00444678b590076017c568800f19fe00340718d89034e006c2e284a516fd003e0018509119e2d64007842d0076005407480931b1235cc050828d13b627cc12a80f304e629d417c8b5f018e08fc32580af007a2dfc00d401196ae361c0da80e319fe028414d818b01be290c0d38669111e03ac6658083110204a405185f1021a2dfc5af8563023a01e447380190c961e44040844f0e8e1eca006c00f0006044c00a40058002017c5af87311de2233c6ea800f1d3e00147b68f7d1d12000c5938f1d1c020aec0288983053221c46218123027e0034024400f92d2003c08c8042801f2d7c568805f00860132006c0ef02b100260018b27002a14dc0078324800f000c00a839501a500160038b5700be2d7c4b480050006142400a842d0292276c058827314ea0be45bf8459009d00160848004800f233c5ac8b5f00be290c07c400580be00d2001c42d0a86233c5ac8b5b00be02a427a8563014a010a000c8cf16b2021c0018b5700122c9c78e8e01026a001474482a9065237046c48dd516b200042ba80071db600345ad8e9d123e1c7c03a8f7d11260a645af87071de21cc412589e301de03c40088d7300fa376428b851b1176012c22980571942004c0068b5b000a002447440139eda0ab40888d35148208ac03b40118006005c5ab400d80062d5c02c80098aea00545ae839700122c9c248400996ba0e5c00a800908063522004cb5d000f00e45ad832d164e0312002c00316ae00540028b5900062d5c02c8067010d00165ae8011072e00e45ad80471a92014a001cb590aea2d7c0018007046601fa001c003065a13ec2ba843d003a00845af8b59115a192c011856907460e8400287f91b7a06545688331102a204c40b8b2d140e228c18f40058046000c00a857516b22d7c00282330012201c0378021016a041a004c04b07fa027c0064005804615a45af806f16b2192c001843d0efa008400a83310012004c1fe8a49000a2aec568800104ea24dc49c8c5d05d6239c5ed82230a8609e407a80ab031e0402002c00916be074c0ce8b590c960cc40e280230ad2000c27d843d00420cb44568001002a113c0e5809d02d61b7c17e826b006203d40028acd18ba099428c851f0109004e1968015164e0892004cb5f03a606740e28b590046012c2b4806f0c96000c19684fb0aea10f43be8021003e22b400a802515762b445af80210e623bc4700800300263a7c00e8edb1b82375400f8cff036a260c6c3800105f6018c14c801507fa3a24621813f13c6026c0288871004615a40708f1d01de03c41ff8a490aea2d64025832d0816074c0ce864b0662071403784fb087a22b401380091d12380408f8939126e155c175822b0a86145c0c48a4100f603f2004c44f013a05ac17e826b006200140278acd04ca002428c851f014e082c60c402796be07145ac864b022a1abc0e581c911ce0532012c08d0432113c06c814d027a066c0a285d9006e073405e80730a3e0034177402396be01bc5ac864b00060cb42ba877d0042007c456801504de03640118575046604c2011c023000600545938ac4804700f421180b30396038407d81e7006e176409e819b028a19d40398333128d00760108003065a2d7c5ac88ad0aea00541cb80650c9609bc01e801d0bb200941cb8575004500960378423039608cc14a40218aea2d741cb80210047158c095402180062d740328b5f00de15d45ac832d0c960e5c00a826f003a176401e83f90a8e02b41d88295046607141d586af03ba032a00fc003065a2d7c5ac8575002a007c02c8002803f2d741cb80650c9609bc00e87b5003e04ec14a401f8aea10f406a401d915a005401f801f1669000e2ba8b5b01ee2d7421e8003164e0084061801d09f2158c5af8b59115a295c32581b700de02945bf842304c607140cf81cb0d5e054c23085c3138e27345688940803b000c010801d16b22d6c5938b5f01ee2d7406183a1074615a46ec8ad10c9e00942bd8de7089e09dc3218a57086d00865ad82d8803b005c001401396be2d640be806f014a088a001c00300ce08cc003cb59115a19a4776400396be2d6c07b8b5d0efa2d644568197051e2b8c48f844f011223e4476898b000e1602000cb5f1c02000c1948dc100aa361c04d800108660fb46b9807d1d8e288c14c854316b6007401084af1eda3df4288847716b2375403540038a86000421980cd000210cc02a8b570efa2c9c00a832d0546004c0018ac5082215a41d183a1086a2d6445684fb05ee) (ReplayFast.packedGroup 0 0x329ec2e68b27000600540028001072e0ff400389888003))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 5, ReplayFast.get4 done.1 0] = [0x8000840000020000800200060000000000000a0084000000420000000000000, 0x80008400000200008002000a0000000000000a0084000000420000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8000840000020000800200060000000000000a0084000000420000000000000, 0x80008400000200008002000a0000000000000a0084000000420000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 5
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840000020000800200060000000000000a0084000000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000840000020000800200060000000000000a0084000000420000000000000 (by simp)
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 158, 173, 187, 205, 230, 235, 251] 0x8000840000020000800200060000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008400000200008002000a0000000000000a0084000000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80008400000200008002000a0000000000000a0084000000420000000000000 (by simp)
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 159, 173, 187, 205, 230, 235, 251] 0x80008400000200008002000a0000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xca58d240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x118a2f)) (.fork (leaf 0xe61ac31843) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c578a7)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x132834))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3a472865)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xda1a432825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394668c5)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121812)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0xf61b43584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10617b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122894)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xd219431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20238440861)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc69873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124898)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da334658c5)) (.fork (leaf 0xf21a433865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x128820))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c54869)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcb58f240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc558a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622bc568ab)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5563234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x120890)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1181f7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xee19c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239462865)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4d62234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1b432845) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d83d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd0d9a244)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc5a8b3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5a034)) (.fork (leaf 0x1be27c4781f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd219c32863)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc59873)) (.fork (leaf 0x117197) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c6288d)) (.fork (leaf 0xd219c32849) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xde1b43582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181df)) (.fork (leaf 0x2022043e841) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e42c839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11d88a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x106a0b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4d88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xca18c22825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a144d18b59134d0c6e0bf8a8e8633184c2e643178ed61ab2186c38315ce0e12180cea709163aa217fcee90a223baa0c0cef903023bea17cc8791196213442542f594ee19f458f867e85e7187432842f18ca22c7c32742ef900e29ea07dc0fb02b10bb62348ae708d508de68e82371a3d0bae3fe82d884db09b453f42ad855a2a0a134c26914fd0ba6465815485cb0cb454042df830214e2139c27314fd0b664a486230ca10b5e17f82f902a50b36232846d00e6121c0ab42ab860a0aaa164c16b0ee61ac435642c58ee60b0650c8a02857f0ed41d88156857b0af454781f703ba1cda15ec1e103fa1cda15cc3b30a320e9215bca4f1426274c53042b5941e28ac159ca0916aa2812158c97b12fa0552157c773167e05544bd8a0a855b04ec46f88fd02b10aae180815285531b2c4be86ac854f1cfc5988738825704a4095815682772a0c46d813b11bd0a861ad835702a50a76199833902ad0a2e78d8f2a835b06b46c04287835a35fa142c1ad1af90a060d68d7a84cb06b46bc4185830a324a131c1851921097e0c28c8e84b306146464257830a322a0c4c1891909094e0c48c8284a30624640424f831231fa126c18918f9062e0c58c668493062c63242298316318a112c18b18c1088e0c58c5e8443002c62b421b837a300210cc1bd17fd08560de8bfc842706f45fd421181822f7a0d7c1af179d083e0d78bcc836b06d45e041cf836a2efa0c6cbb1039e06345d1420d839e2e7a103ca77014e07b6203811a83d718bc52c87f283d30d940a941e78d8a1cf20f2c857136221da034c06902a507560b385d7117217320e5cd931b2a06e61748a80835b35d40008d76804b29dc08d80250241069e5eb8bd9031f178453d40ab815629f20c5cc5b02d631720c4cc7918f605ee3698a7d02f62a120c3cc69158e31aa0c2cc8702ea3222070c62501c229fa087cc47188a2b0460d40c3985e043c618400b801631046178c310226002c0cf81bd1882030c5f88c011826002c0de80c11882030c6218c271852306c6078bff03aa2fba089cc05157a301a061cc31185e2f9c5588be88017079406181bd1806067c5fa81b917ca06bc5ea8113030e06240c5818f030a002c7948f2716c9002e0058b72830b06145c0418f834e2e2a0c5c18f173106260c58ba8830f061c5dc4113835a2f1a061c1bd033e03040d781b5182e30646028c0718022fc45f98be717d22f845e78bc1022606340c48ba117462e745c880c3171d044e5d88bab175a044c0e541e5837a067c0608c2b185a306c0e98c1318022fcc0eacbdf17ae2aac5ec41d39836301455c8c06839f073c5c6815d171d073e0c48b90839719b453b41bd97ee05c45fc419f818206e45f140c1837a072c0cf818d03122ecc5da8bad17422e8c5ce8b9101822e3a0e5c1b5178506f60d78bd0837306e40da81ad178906e60d78bd2836b2eec0018bbc835f2f240b38bca835b061c0cf8bb6830f062c0c38ba68317063c0c58b96831f069c0c78b88834f069c0d68f271e4a2d8a0d6c00b16e1069e0c28b7e833f061c0c68ba4830f062c0c38b948317063c0c58b86831f063c0cf8f251e462d820cfc00b16dd063e0c28b7c831b061c0c48b92830f062c0c38b848317062c0c68f231e422d7a0c6c00b16d9062e0c28b7a8313061c5c1818903163c7c78e8b5a8317002c5b44189830a2dda0c3c18703123c8478f8b5c8313002c5b5418796f206165398b74801729bc5b3400980122c24005418380122c1c005418180122c14005417f80122c0c005417d80122be4005400780122b8c0054005800a2a840034175800a2a7c0034171800a2a740034003800a2a6c003400180022a64001416b80022a5c001416780022a54001415d80022a4c001415994ea29c4546415794e629bc545415594e229d4544415394de29cc5434151801629ac004414f94ca002a0a6ca630015052e43a8006829321cc003414790de001a09dc86d000d04e643480068263219c003412f90ca001a096c863000d047e42380028233210400141179076000a08ac83900050446370800682131b7c00341078db6001a082c6d5000d03fe307800681f7183400340f98c0e001a07ac605000d03c62ff800681df16fc00340e78b72001a068c5b3000d03262c380028187161400140c18b06000a05fc0070b02001205ec0070afe001205dc0070af6001205cc0070af2001205bc0070aee001205ac0030aea0002059c0030ade0002058c0030ada0002057c0030ad60002056c0090ad2002a054c55f001102662ad8008812714dc00440918a660022044c4f10011021617a800481070bcc002408185da001203fc2b9001101f615a800880f70ac400440798556002203bc18b000901d60c4800480e7061c0024071830a0012037c181000901b60bf800480d705f4002406982ae0002033c14f0001019605f800480c702ec002405981720012027c0b70009013605a8004808702cc002403b8162001201cc083000100d603c8000806301dc000402f80e20012016c06f000900ae0358004805301a4002402780ce0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa1e1c48eda850b0a142278e6a850b0da473b42818502113c734428186d239d212fc25f0502072c6cf428188a636b212fc4511b75096612c825f0396367212fc4531b5509662288db884a3094412c81cb1b3509662298da884a311446db424f849e09440e58d9884a3114c6d3424f88a236d20d6c1ad049e0a646b2424f88ae35ca112c287044a0a646b1422588ae35c2109c28504260a646b0421388ae35ba107c281041e0a646af420f88ae35b2106c20d04be032c6388250841b068c64e41cf839e0964127822518dd073e0d18c9a834f084c22481a7041e073c1068458881f3b2c0e98ecc80d3296452d8a7f096a12ec0d98068843338cc71a840f0431062653f819d031110663a0842c80030004217415b82d610640b0815a884b0574212451382ce0294043433f82ce02341a980868013002419f42f980020be20f2c00503c9142650b897714050aa60b582a88a0f311c3498c448a0b194c58a86588a0724bc5938936859325f4164447588ea2a1227fc79b14f513f63cc8a7a89f71e7c53d437f86fe2a0a27cc001109513de4d58a8489eb269454244f393422a12278c9a9150913b60c1856089d71fa453f44e991ba2a0a161c0010585136e46f8a82899f05f44b744cb82d6056a1bec37d15050e061c08a82870f0e1c541441182fa10421c2c385150513260ba86e2895f059c04344ab82ba00ca17bc00505ed11fe23f8a8488f711ec54244a982fe13ca115c22b14f908b61168a7c8577001c15d422f845e29f2253c18314c10cbe1978a80864b0c9454044998fde29fa24bc79714f5047608e8a768237046c53b426f84de29fa138c27114fd12563418a768927059c2e644918d0e29da238c67d14ed08a63408a76842b1fac53f41b580121592065c2290196313c0878c45188e31443498a77186230d460f81b5180a03846034113980a18cc60340cb88e208546188c2f022608546178471019606d46108c09042611240d3820f039e11641068b9b154a2e72089cc1b183e044c0da40cb980a032c603448f852a09d2246ca7f0fd22ce43f6448b86120c3c0a940d981ba03640a94487925a2d34499447d99921d246654479883e054a23bc0090a8e1592090c12114ed079e3a081e6820b0a9c082874502b1116622c8bae842b085461c42ff85fe3bba239c2ff1dd911c610a8c3a834f069c5ed444988922faa237ca7d014e0a8c113433b9bca0cec6f3446b9c6623fc71a445d92920edc497887b02a9045e497811707d1116e188830b125d0d2e3ab81fb02b20cae00281568533356c0c58d58844334b46888d088433241c5484211903e1f9a0e9c4e9150106f654182bf15060d341ed8386833f284c5078a908317208c53f829914f9062653f827b071d061e1958a80830b05742c6410d917222d40aa40c387660ebc54740c19bca0d2c6f3400b830e116c0c28189035e31dc0c582190422002c060819f037a315c6228c59180a074c0618c07188e18e45ec40c397be2fcc0618c07180a311c6228be717d2043432e8a76818730045f78bff182a309c0618c3c842308446078221021e308a10cc221021e08646138c3f0016316222dc1a31941061e65a8cb308b6061c652445b835e31cc12982630493068c64f41af8492116c10a8c3f035e0864614445b98aa085461c8c2f1862314c6238ac3188908560d78c251846074c0dac18d181506be0c682111821063610a845b08ba06bc0da8459031911760d38bdc88b711245f6445988b229dc5d685af175511665d580611759115e6b380071ad1114e6d080051b4511466d783111b61113e73083591cc5113676084c91d85112e78581831e19086e78980091e2908661088c15043611240cf8bf08423086422581a70421112e2248bee834732540d18c96844f089c53e42cd88260b32224cbe701562fa2222cc45188e1a8c34e8158886f05c40ab44339292168443c8890885f0b8418482c2885b1b1439d44279d4e126475444258c2a16542c6442391b22a0a082c735020a1ce220ac09f02ad103e7198e3506f6243c54141e986c207a2118c23114f902061d08081074d0fc653b868107e210363468158881328544b88a0a87ff121c244815687ef0334067815287e72284455815886230c4454043f194ee1a04078867c84d709ac13a8ae10fe50fa646d8a8287c7142c20d850487c33a9c4da8ea887b3242c488815887a70c4425b43d189722bc4259406180c22a021e7c4210965090668e82411a3d0f2e35286a715210ba646682e8879321e40aa43c7937e26e454843b791960eda1decef10a5a3bca1dbc879125d0e7e30e88cd125d0bfe7748eeb05fe286c541439d950a137c25b435f92920d7a1cdc9b7137a2a42194c32915010cfe4b0833e8733333c67243958d1e1a4419e4123824629da1c9c8e315050e464ed838a871f09ac53f438d893e2a3a19fc82f067d0dde44e8376871712c457e84b487133b540bf8ed687072b6c135437b9c660edc71a43799d4e3aa44e189c502b10dde348896e824b049453b436d940a2d14505436b9c1238721b4ce6d02fa39ba1b1cef506c50d9e54084e7065106060c08efe86c7060477e435f8aa2155430c88c312650c361868a8286bb26bc4d68a9086b3102454043438c32194a164c6e50d960b2219fca5514cd0cf65188a2b15210cc64d38a84865b1a0c5888684864f)) (q (ReplayFast.packedGroup 6 0x6cc0a946258ede29fc53e82930c4a2afc1384671896e2b5425d466f844233c467d43f194ee02ec2d583f08cdb24544898a0a8ccb1f5c3ea81588cc30d644af8a8105ce0e8232fc33708222a3a32ec27b033a06fa326c953094d192e45e88bf02a91926541834d057e0c322fcc9450bf10f061dc83c1151d191e6238693188913f65418e0d06f613f2322c5510aaa24ca321ca7f035618fe14982708c7b13340ce863b89662bfc25a463994fe09ec0ce8272866f0cd419b8a8e8c6721ec4a0892e8c4b1dbc53e8205052609ca30fc33b1bb218566de8dc48a5737bc6f8833b1b7a1132005c28b0a56002c65b81e28017083400545c59cf2108473d428b98d231ac0b241a7834e168c14545bb8b76171454146119cae255472a460f9e12086a2b9c19d09be12f22b3c62d0b5a15ca028c47d194900de02880370955076e0ed85668c1b0d644af83aa8c1718b42d681848c13213442e84f8827304e4278460787be0f5206ac0d501a624ba302c6290c5a0552301c05b092b00f42554471892a034423846018d1a16742cf85ff9626194a2fec68f0d222a422fdca8310b617e62ef83e88bef2c541c945f5900e168417842e385960b8a2f9c5a30956066a083c497020e13fa2d9ca7b100e16ca171c2e3058517c605280868bdf1d043628736827304e427945ed833a131c25945eb8682055a2f3c4bf151d170653f82930b8117967578eb106023a5474d44d189a2178216fc50d05bd178628784ec89fb38540e7ce271c71063653d84fd165613fa087c18d021e073a2ebcdc51bb1173e541808f076a0c320f1ccc903c6332a1e2ce33078a38d2084c6c509e2042439e45cd9d123a6a2e5ca77014e046a1ecccc90eae332a07fce3307b238d207cc0ff01f2136a2e4c1ff0402054a2e3ccc90e9e332a2e2cd8305aa36122ddcd8310b63612242c4850b75170e7158e3c8b8306ac134408981122a3a2dfce9f1d5d16f62278287030211cc124836304c516ee2418a8e8b730a5453b45b78dca1ba40aa45b599f634422d9c6b7092d16c62e984928b4f29fc1348acf04dd169617b81568b27164c0c2459f8b3a1a3432b4599833a164626383d08b1f2a0c42c8a2707d116362d089d11121162e26c84bc8b1325442d085878bbe201c32845858b561ce407782288b0729dc06f82950235144651485111505160634585d90ca908ae1158ac9045915fe0aa8577030915f63fb86e70fe515a62858568838f070456281c68af706c40d981e88af3165c0c245778dea1bcc0aa45758332054a2b9c599030915c64b9897502a915be42984f88adb2a0c2ee84ff01fe136a2b5c5210a5a2802118c9b1136605620deca17140501ce54182d308ca11b403981bc845f29f41178ab3046115a62888a0288f3107423c456782c607122b2c2cb0585158e0ed81df057d148e0b984ca8a37076c0ef81568a2f037c1fe83d4879f13141e7411f8c4e124a08cc119023e13ca28ace3d1c7e0dec7138e0b1c290ade54284850a2e11fa0c1c9470306202415b4475898a0bf425b4459950a14a40bb847488af384471444539c22388a228cdeb1c01072e0e58dd4889b37046ea444b9b82376a14cc29908a111266918d38885f348c69f442d99ee34321c4ccf71a2509361268ce482fb05f4660437799523302132c17d1975093e6548cba841f083c22b8dec841f072c2298dd68397072c107824f04ca362a0e5c1cb1b85083e1bb820f0a3635421bbc2d70a2a34ea16bc25708b2349212bc257089a343a12bc257089633e212bc24d0892339a126c1a304ae33420d1c17d049a32f20bec223034632aa019c00f001a057402d82d7006502364a6817d06ed021e0b380cd011a0804043434b8e9e07cc1a543178de625d40b586cb0d6a0c5a18cc8c90ba6059c3ba85ef063106360c68522839f063461a81cf085e3132111c18d044610b461b42ff87120bfa28ec3890a39113e227851c8ac33a8c75a455f9d4a3aca2aecea31d65156e7418e928ab33a0c74845579ca20a122a7ce2f1c8515367188e408a9338bc72045439c12387a29ecde11bed14ee6f18df68a73378c6fc453784be37320d6cd45035914d66a381ac8a67346c698453199da340a297ccef1a09002e0058cdc8a57002c66d4523986a088a0c6c523031a3032291cc091841086e781821a84c73c0410d42539e063c1a124cf011e0d032e0658cc4841b032c661400b8196002c66341af841a32b2065c5230492098c12980cb035e31d2291c20d1961147e1068cae84373c1410d41819dee060217fcee705fd147677282fe88e73b8423943899d7e0e22227cebd07110a1e75d8286850b397c14242819cba0a021b4ce5b06d2113c733436986d239ca22bcdd308a7072c6df425f9b22097a12ccd8f04b109466c6825088a3362412741cb84ca11442298d870396365a229c4531b4911462288db2835b355c0d642259aaa0892109cd5304250a666a7820e84cb146c13284571a9a0a646ae445788ae35aa28dcd370a2b348422ccd0b089b33d4225cce30893333412bccb9049b068c65342239896073a0d1c42f0346095c1268c6d1892088a0d1c1a3193110be619842d981230720d3cb9d034d0a2e5cd81a684370a2c10d844b1e21086e10d8f1885170a2c216844b1e1d10b610d8f1687130e24769844d1d910e261c48edc850f0a1c768844d1d8d) (ReplayFast.packedGroup 6 0x151410743e9950628641f44769967e282a3b3c5bd02ad07160c784930eea29ea036c479098a12f2035c06d00d6071237fca7b0bbe1bfa3b2ca7f052609a23b1ca77014e1b321aac35511762a0a3b0c4130ebf131c25b40438756010c1d0475d87b60d341ea475b85d205ac2b2475592622d5449a4751943222c4502474d86161d2e273838a858322dc160474994b2230c50047478092197230bc6170ff21fca3a2c8b7150519963328a7a8e8713340ce84b28e8329fc3218ab70b811cfe6948cf1085917ae4af873e818337946f380c10bd51cfe302815510f624d2113ca590ede15f2037ca7d052a08b403782268e7b18c40c58270892f18c424b473b899a06741e84739852a089a398c06304591b1e52c86c68d3f1dcc3ba815487e737941f98de68b7316e42d346998d321a7c1bc45459a9618c46a440cb8a8a032c3968cbe8197032c66b472d9992332c56c8cb68e5737f46fd835511762a0a394c1d309be13c234ac3df0d29164e43d85928e470684062462b8ee229ea200c6270c5605520f0ca8100be100419241dd83c20774547471f94ee0ff401246ff94f6286440387730dfd16be652837719a633540f18cb7049d13e653f80d304f60e0e53f838304d90436428810d09f111ae71c8e3b08d6388422940618b5e018453b471d86aa22dc541471b9186257c496471994fe0e3c55d82708e07074c1c545338a66345468440f58ca603d432840178022005c0f482e107f20e822ddc55514b20e3a292ca77185e044c08744039bca22a46f3426b84d613aa142c2850805094614285248427084c128420d841a335a2a2c0cb19b1100e201854485af100c747425f85ae38dc725425984b216ec12f8dce8df309646e544dd84b2372216bc2d709b90a0672782808dcb038c372461b81c2186c53b4631901e29ea2b6c0e10c6229da2b2c48b02a611e42b2410982122a121abc56d14f50b8e183835705c51ba64a88702886310c437c460392f6217c17c45678dd2159a1f8c0b907e1031606286028e231fe453f880f033609b22f1ca1512e2280a2e8c76f14f510962d68424859710741a782cb0001134610080e306ca144a1f5c3eb09a1047e3b685e30ba2047a1bbc28b06ed1c3e2aa8a06824329dc04d81208e1b0a5453e470b946a282a384ca19140d10ae26c8a8e885310a421581528e0f1dbc50147058aee1fca381c5df10b2289c47246ff8d62125a37cc42108522a1451a82b28de30aac377c4c509651bb672682808dd7017425546e581ca054a091c05b02451b8e07184ae8dc3035c06d815286d30da429246df87c22a121a2c34506922a3a36ec1a3049a0e640f18cb6824b29dc0908aa702491b6e71c86d989ba392416b46d79282116a09bc1370d2629da115c22b14f91b5632a8b0b0cad1b4e6238c45026e191c53b46d186020de454243499bca0d246f343459bce37941a28a8086930d2454046cf8cfa0f2643d83c88a23144453d46cd94ee0a5409046c9832e066c0a945f99a22349a2e2c36b1c0e152470c83691c561712120ca190bf108de1208237151d0c1646088c502a900fe0d9800d060a00fc35c46c78c5e0ca22f3c4c30bcd1b0e1db815487c70d4429083e2840b080c1028a008d8308c427843299186257c24341879502061c5748328865b0cb453b456585c20d3c2b246bf900e1ada35dc0db09551ae60a983f709550616374859503091ade4a485a10ca51ad645b8945125d109637484248d5f035c357438d9d4e3aa4213838c8d6734743328d1e83f309ec0e041f583ea07e454746af814612ba356c4031d191aae05383a48d531fec4e784a68c6f139c23a46358c6e18d40aa46a782362ad408e43a5874e2ba41d246a585b6055a1c3ca83070e2aa41c0469780be0d9a34ac94b125d1a260dc82e709ef2a1427b8b3109e91a1626686848d0f000c1df81568d0b01240df46839432125a340c86109f119fe4ca898c8cfb188c4a4892e8adf21e42b7467b82aa0ac4430887909f10bae2d082ea805300b401481c28cf305940e1458b8b16009404081568c0f081453e458b94ee04a404e8120897f12fc2c541fb869a034c1fc860683e7332466581f303f6055a33bc407014e0e82206c68b081918460df8071038115f640f857c867f029419f460f8c3619522fdc5550a96280a2fbc19b037d0dfe541837d15ea0dfa2e2ce3d0a4a39342ae8281089e100c0c08e8d0c1e3a7c1b18eaf050e11ca2dec17502b1156e5418a190bf5155e54185f709d1147e53f862314b21232207c40f0b790da6308855685af18441b4428b8516147a14cc5bb053109462dd8250834f0a2c0d382d71a7d09662dd82588a6f16ec29b420d851608320d7c28b035d05f60d3828b02f9032e14580ca8397069c14585bb0395095e14581a704ad083e0d3828b0b76083c7004265834e0a2c1324559834e0a2c16b8d38849b0a2c0d3824c83470a2c0d381a284470a2c0d38222821f0a2c0d3810e8a63002c298452f801614ba227c40f089d0bfe20782fe8a3b103c28e4287881e0a1a2a2c5c50ab514962e285588503184414042858c22394c14244dd8b8a39fa201c5c51d010b5642d82d5150506a629284dd08060a942a281b4805706fc01581c4834b06940d481528423084453f467594fe15442628303071e12cc07180e508f1192e54181550c9621441f446738362))) (q (q (ReplayFast.packedGroup 6 0x1dbc69a8a7f118622dc541871d1bce04c471a8ef3017a02ec1bc8e951836044c2d78ce91a02010c2998d150c5606b43378d431a7a089410982590df214ec6e88ddd1be6018c1ac83f906cd018e035868905c208c44e18e8500c639142a88789083e0e5a031c9ff1dbe3adc031406b94fe2a0c303806b013e2acc1d583b3075e01f41cd8a7f0a8209f41f5439b8466138c14b847680d729fc0ce84cd05fa2a0c303800505720ea41d083b5075e149c0358a7f1506150413e83ea80d701ac119439782c20bb21b3c621129221ec498407d833a133417e800500d709dc03e817b00d604e414e81d3065d08ce17e8337151e1364197407d851209dc117823300fa055c02381c0808b29f4303871d119629ec34f876f14fe22dc172815d1502011440384c505fa0e5c0e9867106ce11e21cbc8cb14f61a7c54088b715060b2c0ae876f14fe181c09c817b072e29f4303871d116e0b944658a7b0ede29fc34f815d15020114541880702c20d9c2b24397872e29f4303871d116e0b944658a7b0ede29fc34f815d150201144038366872f11e40a9867309950d9e2ca86211292159c3288a77031e1aba022ca830596131416982fd000a0fb42f885cf08f2054c339847503a604e40bd84cb02be055c14e804506290b96465812f025a1e3c34f8a7a83c30ea455983aa829317c432e8a7b02c21a7c0ae8564825f04bc0a484f683af05244de839b0bfa24fc4ac84ce809f2a0c2ef8422808706bc065860719be33ac2978d010a6606b468a866f1a82089412c8113009e084c69e8a7b03ae0b9402181e10445010e021839885cb038453e860719be044c0028a7718620b941cc824f034632dc6238c450da60a8c540813d00be055c0b6876f14fe139c0d581d900ea08ba0f0c113049e32dc1cb8a7d14f61dcc54084e7080e1dbc53f805f0c0e04b4002861909de05ec0b6817302721ccc237840700be001438e88b705d22a0c0ae83fd06ce0c941e082e103c2055a237ca0b14b6170406b86e1091611ba277ca7b0ede29fc0d584e700be0a8c30381d9045e052c28d446f85c20c921fec3110af10f0645083390f1d0e5e096839285cb03840f986d30db9075e0eb8ccb0732093c65b872f0e4e04e2021c0e10c0e337c0028cc9199607cc2838043185e1b720fecd1d0476347a0a5c23f19e2347c67d85f8809f03843038cdf000a1be402783991992332c56c8cb703e61b4c1268043185d026653f829501be169a021c1f703fa010c3b78a7a80872a140a589c3017a02ec118813114fa181c0968a7f052a010c4ff854b0132155a0ebc7170e2a04e20dbc295033a09ec063854b04e9052e53e809b026204b454284f70372217c540840714f61dbc53f80430a4227fc1d08556826304c40a584f6808729f4303812d150a02f405d8295008606dc27b88cb0462052c4e181d6836f29f414a8607025a2a1405e80bb008613dc118814b1386075c3a281b70ede29ea0dbc71d033a0a542638607036e131c06b80db08f20bb40b08565150106de13981b714f60bb434f841d083e05740f0c15301161aba04cc19d098e02620ebc19d098e282c2ab8555168a02662d3827101ae036c0db847905d9010e0ce82950c0e06e442f81311502101c021871d1416155c2aa8b450596169c370841f0b21010e04d80430752149c1e0827d14f6026c303876f14fe0a540ce82710a8e15042aa83c114161c741d4407b852a031c31c404f825a0e4c1118113049e32dc04c804f03722a04203805f00f5026604c8a85025e2174096878f0d3e29ea04cc12d09ee05243c7873914f501ee54084e705fa0c92027c07b1c8a3b7c1118113049e32dc77980bd01762a141bc8e9509ee08c40a581491d0a38d46f3853b150237446ee8df3009e3adc17e806314162d1452d8a7f03561c0a027ca8114fa04e40bd8407009d018e38e89f7118622dc6fd8e211c1a1712027c2a30c0e08bc23785190a4e029c02f82a30c0e139c17e84c506ce0c941cb8a7b0ede29fc0d581d900ea01f414e833700c6013c2a081270d5e12f406d847880f7088c1fe8a810226093c65b822305f629f403d84f7029604b404c855114fe1dbc53d409981321dbc53d409994fe037c04c41d189522a3a04cc75d150622dc2ab407b8546181c0dc8a8107f2017c17d81e105ca074427781d7045e11bc28c8a7b0ede189453f807b01be0cdc04c82688447038453b8c2f0c8e068a089c22301c33014603811301c229da315ccfd1a221cfa096c12d028e13da303c6070c5629fa39cc2f90d3d13a60538738872729ec27484f7029629f43ca839312822a0a1c9c9ff07251e5e26e8ddc8f2b1e542a5876f14fd1e563b783e30c0e29fa274ca7b026229f44ff876f14fe181c2a583e30f15108e5418423169e13a2111c223021e191c618478f8b2e21ec4a488968f1b106c2a585988f172a0c4a083928acf21ec2b347898dca0fe43ae4787833a1e1626684b486630cc45a584f08f070b5416982408bef00f42fb4767877e242c3b3477f8c4215e23bec2e70a5219da246ca7f0ff212323bdc0a707411de61098d271a791dde1a781528ee3206411443a187422bd41d147698ed228022a2c4fd0db109061208a8287d3058423241779506177c1f4415b82ee056a109c54504250a662a28298844b151411245358a8a14d20d6c5450359072e2a281ca841f) (ReplayFast.packedGroup 6 0x11be237850a8eff11bc70d44a788de3862106c20d094d032e06584a6844b350c112447599aa11d2296c52d14f916ce09d85b28e6f0bec3c44569967e15a207cc0f9150519be21083d08423084453f462b8ede19ba0dbc203036d089e317822688d70ed4294834d07f2027c17383ac88cb1194541441790f61dfa198c33115090b8e20b82e2833711ac27e4033833600ca14cc737053114c62988ea889df13bc14c4473893a126c0ab43f188e63a9a090c12114ed084e684862a817729dc05d83f0834f069c10947a18c3a18840aa439987320e2239bccf109dd1cd62d687348b5f1a7c3a845938d1e103434886c5078e0cc20e7c1cf0501132e2d7847487eb37c4265419784f6065c1fa446d9b8a1d9a1abca7b027615a4083835688cf0a7418a414b873200140a581f28767311c09e8c44857311b456284668067036c01941f583ea055a0c8c191057104fe74283b281df311409f859281a303bc06887368f3f26e40ac478f82ea030238bc71714ed18963c78298886f3a9c75483790946128421b445188a229da11dcd1d1a3e08ec3124449853208dc224478b9a12349c39f878b0d651e7614c84490f37347468f86b3047e08ec195479985ae3a7a3cac27704e91e3e38484488f170f641cc4771937217f2073c0e70ca11d9e6ec872e878738cc71a83bb87760f0c5474525869a030c1d540c58a4a044c0628c1a8eaf3504112474599a611d239cc19702b51cce1a58cca8e5f37bc265472b94321dd45014727809207e238bc2a3040d075605581d48e2b0ccc17b40298052049a239c4731d511c361cc8cfc89e706e42794709873210b2383c34d0e070afc20a44039bca379c20188a515211abe7198e35078a1aba36ecdc71bb11abe48887668d4f37bc2658e14868337941a08de68a5714ac26546979992332c0f98171092110561d583a705b61052343cd3d042516fe053806e8b531a7c160459382822a3a161c2e105850ece2ae86ad0b7e0eca239c4a10946055a235ce171c4e11ac2398e3888a3029c353412b8256049210ac5a90b25084640f8211167a08520e5c1cb041e1144340c33b1b7917762268450831b214434040f994f6177407c818c85cb34741728d1e80f309a403c838e8cdf29fc303870d04d116ce53d88070b660d5e1ab81588cdb0a5406f826889d313a453e45ab8b361a34282410583ce05642d581048bf332dc2fc40e781ce195232cc9450ca117e613285f888cb177c232462585ca055a1dfce33077e38d22fcc39900a20382295cdd11502371c6ec852a81ff38cc71a83c50d0e03fa204c52d0a421022248c74f0eae05621f8c40d07e216ac58d84908be3347469345cf881a19522e2c80d10062a422c7c13b01f20562000c1e9000115e604f83a28aeb1b5432b85a3037d15a63b987750c95156653f8277051209c22abc1cb08a1150e0b0865c8a770c8c1d1453193762704548452f8c42165c328447386f6382a1b1c47306c5148e0b086e4881f251445682318c32257c49a40e18462038436e43b38766103a228c72b08a1069e0708231034d142e395854286d71cac1b5417d81c205f20e5c0e10462072a12bc0e10462095a132c0e104c913be07082310ab1093607082310499068e07081a2821f0384087439984620e62267c2310a61002e118800b19da34120c0c3b303010d8e1d9836289971cac70244a7846233aa23ac23119d111be3958e0688d325442d1865088cb25442c74111950a1b14088833080832a1436289b3066100ce0208032885f05842654121851e04cc090409182d2132a044c469011211940488468841f08c439580e11ba2083a212c2bf1505108e217821287eb01241fa4405942e1c1a1fec35912be0e8a1fac16109aa06fa1f5c355116e0e121e0c40503690ef645b870887670ef453e42219a2e08821cdc69715010e5e2bb881f0fe50e4e28585110ad22d6450343678caa2c3432c42f99412129c19e42e5847e29f215cc1610a4508ce54188ad128a136a118ccdf0c0e33820a4cd091a2a19ba03ecde51142379a016c02d02ad01ae3568e9e809f06842ba4043808629ea022c4490531010e54280430d3e217417c40438ede010c3038a81008a296c02782e5059608c453f404f808a296c0978a810ede29fc096878f0e7604b40988a7d0c0e1dbc0228a4f14b6013c310812f0f1e27ec52a8a851502057453f806b09ee1a2442f807d025a2a0409882cb009d01f61b383590cda246c2cb8149031e11e405283530d5e0ae41d083a914ee149c1da83af084a01f40eb82328293195c328841f08f20524052835305710d9e20f812f1502010c3b7804514b604b4098804f14fe1e3c17e87890c42252443d893485cb04c4096878a810f02941a98086846306242cc841f07ed075e13e83ea82930bf453f86070c6206743c3806307d609c426c84e314ee0a245478693066e030c1fa83e5082101ae5428a81025a04c40278a7d0c0e0b2c20f806b02622a144db89bd14fa181c310866d0292075c2fe88030b2e194a0a4ca7f14ee0a5437085a680d7018c4db89bd0c4229dc2d681d70bfa1dc2031ca7f052a1b842d34045825a010c1c98a0a808729f438e88b711962a0c1728a7b0ede29fc5408045099a010c02481488087011465281af019629f43038cdf19d614bc4fb88cb05ca1334542812f14f61a7c54082fd1a12)) (q (ReplayFast.packedGroup 6 0x52e0a58686901732fc3a245d5928a18742ea45bf8b7e29f2404ca170a522a144b885208e2b008c00e8714900b067406f862b14f50d0e206834290030a2414b8a8e8ffb074c3c347fb8dee1d82032c1a10ec100ee01d8065074d1fd61d08a828fc7332466587530eb22a423f0c34d0fc51f5e1bd8a828f47027c212478589ce0bf43c2471b85fa1e1a38ac2bf059e1c52305c2e10741057e3fa815e8a4314b42908a0883cb296438d41d990f6182a098ca8510be04c409781e480af015c0ef81d88963137c18584b08f132a046e880c10a791c1e4988b51125d15b64a487fa892710842f087fc884733c43c4426784ce1dbc53d43cd87f21c1a1beca5905f21b3a133c56d04ce107420f86e507ee1b8453b8a5912920edc53d87f9072e0be63fc8a59119a174c24987e1090d099e54082670b310b960cf82f884272a0c28683cd06f9069e15887ee800b0384678842d02261e8c1098a7b0846069c17286b3000a07ca0afc81303d502460af80908c1f177c307434b9996332468e8d1f05ca1f5c1a547ff882e0ba23fec4131509178e17e874a80070b9400144d7916e178a1cec42112e20e72241ca8509ae120c23d46058c0a1fee1e489308e9b06ac3a647b9862212dc26f8a808b13162440385df163e1ee23fbc9710809000e3598a7d000607f40ab47d981ee03b41bf47c5891612c227fc8c30fdd13b613f84ec895f29ec50c85df09fd0d461a88a02812b022c04a84ae88ef102c23b44a9898e12a23d3c52d0f4e1f143ec47f182a611e4217412b94ee0a5409545018c0e14023f7ca350e162cfc500433f867e15923f3c4210b3114062808a008f9f1a6429847c785d215aa1fdc3fb0369116654282e708b102ce0dc82e70fce02ca212c01f00321c7445b842507491db653b861912be0cb21c7c1550b5a15fa148c6310ff20e3a106c20d1992032c0d78ca515ae332a0d3c1a5034d09361488a7e834b09343b64011802206921c3c8b7070d1f0612687ce8f4f28d43e0433386662a02270c4e10f4d1e3e3c78a8082ef05dc541418d915e0632391ca0916a6280a154c6f305510a0e14187c6821b0c3c39140b3816604323d1c7a309951fb600e801903e51fae011801f03e5125e53f876f0ff2125a32ac8cd0b6115d632a86310ae91fa604f83ac8fcf25ec54247e586162a023f1c2bf03c11f863318366804f0cbc01383248e3f29dc053871e8dfb12c456884ba8df7131433845ef8bde103223fc6fb0dfa1942046c90112b6023223dca8508fe2b3423d44f994fe154427c47bb8ede285c50442bb8826154418587ba85230a542e4826882670a4409982ba8e4f133439347df86b20fe424347dd94ee101c08e438594ba29fa1a7c2fd15010b1e541834f058e0e123edca7b150628642c485df0dfe188430e864a8fb301bc0ab47d5833a1bdc53f45eb816602bc05885ea8fa7159c16481548fa3252430047818c0e080c15942a98f020aa23e7c76d0d0d1f3671d86d88d071a0c53d47cb916e2a0c168838681f71f2c53d40e781ce03ea306c3b105b618323d9c697053119ee461867a8a37122c3d9416d82da146a0edc19503b51f2e2a5851e84832a0c45b82408f931bdc25b43e9898e0fa23afc4e70ebd1f1e1f784d28a87131c2a147438a961d0a375c63104f619420d2c1a50dd51f1600f8019013a0afc1d347c38bbe251432a41db898e076a3b6c113051632fc3a282128e2716844e8871289271db424944c1898212d2277cd0909dd14c62988ea68973108420d8a048953104c27084b8868f0d1c25447c18a5a29f405380808e930d541a68502805b071c308802c8bc328d43a443878e3a0ec41c344d389a617823dfca7f052a17242d347bd899a15ca3ddc4c70ae51ee64a885a10c9d1ede2ed865a8f6325041e4850285bb0b742404361881a1b52104c36104110cce19987b08f6b0dac2a445d58baa1b5228dc1950a3607623d9c72302a51ec616d832e8f5f1dbc52c82c08783149c1e047ad8ede1eae50c84988f5306ac2a884bc8f4f06543b0475f832a1d7a228ca7700be0a8c22847a59d6e0a1a2c6c3c90b191e160ca87848f470ddc23e874488a329dc20384508f1f015c0c3c339030d19e61fc83d48933281c5ac8a02892f13ac592849888e7349c11240ef988e311409e86d308e603ba201c59d0d1a194a10dce271b8e086a1deca5907790c1e6f9846e8587071c33c8496800f100c00383448557106c2c8420b88361bc2104c307058506260c4820904160aaa0b8c0c102e20fca155c2ab0e851d9e5408dd106761d9a189c313083a12ca10dcdd90d4d05de4a881768303060410d478b94f62a043c6851e81df03bc62347899a12069a05dc0b901751cfe71c82808e6b207c39a44f994fe067427c45f18df237722b8c78f07e515be2b8856f02a90dbe308815684c70dbc1ba83a684930924131451f94fe1dbc3fc851e8297052c2f84733821e093a31fcdf3094d0d0605084ae832729fc0c9863e84af36f41fa4085810a0b6c1d1407d996e329439783f500fa0d0412b444d9c5a38f20fbccc903ee332a1fac44b07ea374422642578d2e095c022414b9a1229f43c5814b0e7d14de3998cc8892333242488cca8a6b33c4107410d90f202d4086403f8022003c01f42598a6a09620d6c1ad04b1142e29a853684a706b429b41818302094a124c1810491) (q (ReplayFast.packedGroup 6 0x41420687b681f32a0c4a087da80f301945418941083e1544185841d0dca040c33c81e902ba0d94211818f022a0194541841b0842131c0138a7b0f5e0e0c03c86e50aa22a0c53d87af070618c418588b7031e286409d84db07f2181c3c082c101f21a0c08384b50a5a28d449586b102b2138c26c85ab04fe040435c827907760c8c32581d5074501e613485c100f2062c14a82970ad2154418583910c622a0c20e841f116e063c53d8a190276136c20d842107f20b0425c80f90d06041c495891f00d214b451a810502b211c426c847f015609fc08086b9077614ea081c103022a25540c782ef0b420bc208ac41d083e1b9420d842100ca2a0c2a88a77046229ec3d787be80cb29ec0fd8121069a0b2c2a883f90616009c40380650842104c20f86e50e6e0f544aa85a1042211e4339815d046218641ef86b70ba616840c182c907220ba41e481550c1210343628309139a26e44488115064d01960fd880702420d3416584c70aa20fe418580271292168425981b1036619cc2e48167014a13440c782f10ca214bc53b80651256248c15881e486131b141ca84f1001226fc2fe42b7814e0a5402d812684630fe453b80a700b6160a108c34d07f2029410084d1031e0bc43288a7700ca24ac49181e58ed61da206ec30b09ce1ea202cc18b103e09a2013c059004e2a1420984df0ce2131a01bc1b3006d01660138a8508260b9c02c84df08f60ffc22c83110612122c18580a500ca03741ac81a881bb2a1429482e709be104c22c847b00b20ffc01383090616122c05280650622252406e8a830c32205c52d8598835318644a487548247252411840dd8742230c118406594ee101c14a86e10049009e53f8a8505ce104c23d805907fe137c0328a77080e009c53b831106162964409867c80cb2a142948a7f09be104c22c82e714b218bc032831109161f940f28167014a1b5c4658577042229ea032ca7f0c5e296454284df0ff6084453d4059950a14a426f82e7013e016403280dd14fe18bc2128a5902461fec1088a7a82472964317831103ca1b5a06ec0dd098d048610183e281bb2a142948065013e104c26f8671084a18644a4845b14b6166206cc41309be0bf437d4065813e2a1429484df05ce104c15b8459090629dc20380650612036414f86e102421b3409a8a8f0a82166206cca7f0c462a1402c806514b20c4453b89490ef9019654284df0826131c338851f14f5016604f8a850a52137c1738413056e1164241830b07f211ac54180d90246154c542830b09be01640328a7f0ff6125c53d40d994ee06a406c8a7707f20ee409a83ad01ba07a206cc4470242036400b820912a2132c53d44478bce2a3c29f84ba82472a14185841309be1bf2032c30b150a0b9c209847b09be154426886710962111c104867280b32a1426f830b0826116404f83f905ce14a402c83ad03d2019206eca7701ba048a3f8c70d00a20dda3afc35907f224da3a6c4210ebd1cb61f88135071911d62a8874c8227044c3a284750e5a093a3f0ccf10c4e1e9e68487088e4f29dc617864704c91a163a281e28beb0fe400e82db0fc10f7e1ef89550be911ee54284df08f501c639380710d091dfe0c786ea8daf1b5c3ef87f48e6b1bd439a477d925e1c1c38e877c8817156c0a4428f851e08d404d822c82e31fac0b841b5881606d20f6c05f03d91bde0878cbf08ea20646528732899f133c37b41ad8712156c299814903591dae51a87a682fb043c0be44a79bea129a37ccdf50efd11be6fa846e8a731be429c46c98df2377a26ec4dd0a711a1e26e8dde844b34a411246279a521a1a106c20d19fd15ee1068d008017083400540cb819633fa2adc0cb1a010e26065800a81c303841c4442d81c210b21bbc0e119f9044e08983768517044c14544238aa215ec33c41a5834a108a200c76b0ab5056e364815a868300341a042f98c4e0be21c7c401071d0ea646183a883f70c2c0fd435591860d523d1c551100911de46187a2853f0a7c23b46a994461aa2212c8c308491c5616d87148a03108428044c181721302182c95f060a24e23caca5b0f091bde29986f68e9709ec40d41ad8eae06b2378c4790de11c5e174845c8def1e540d6410f821e0a2a094c129011e042a2c8c0cb00163404299458b8dee164227ec81115010cae36983b306561112027c04f0fe10d6e53b805f0e2d025e53e8a77014e0a542df858a8117022c04b835b04021b8a1b7ce2109f90b3e16784cd06dd03d62d080f487c703ec1f146c18d822a122c2c2d50481156e379861689972a0c458855a821329dc084858502b1031606284ca8e8f06543a547298e5204e43cf468184ce19e232bc4790b210ef63d78b590779056e2e4815b02a507ee2a881fa8bff17fc32b4467898a0bf43a3804902c6119a307c68f1006183a332c2490aaa0602260c0bf0cc90d062e483408763374454085390a7a1a0426e42a589b213020dac2a5036900460a9848b007a00421aac355116e0ec40f043a986aa22dc1d483b515050c9654082e10649206e0ce8382864b0c241924819996e11f4405479582921d5a146c28d0f29205e18887e50d690e7e4a4839e8bf317e421643b187622a0a40ac8cd072d204e461871d0ef914e629c8dd11bb91c164a4862314b20edc1cf87049023017c2738324849f044c12744fb8ba613ea407c4cd096d) (ReplayFast.packedGroup 6 0x41607c876f0c5e155446688cb0ff20e5a07cc26700ca009c53d80f90c0e07fc56d82010406091c12d848b077a2964541856502ba00dc081881f098e1f9c2f0838b0b32041420082e8820b089c40f862f14b2099c2b587df020a125401e85f706460c7c3088439087e0e8415f809f0b490416200837c820729dc02d820681f303e4210859881f329ec07c8a830f5e067415540f98c461f9c13380f914ee101c14a80a7023601840138a7b0242040c3b785e1020a29ec09080270ede0ad407c8a77080e0a5413380a70236016c0928a590a4e14642b585210f8e1d6c50986f30552021c3c88793033a0a343f98367091e20840a0827d06360f2a082c40707420c84191819d0715040e37a841681f303e40b38a7b0ff21dbc0328a5912920edc1cb40f994f61dbc0328a5902420b2c13380270ce603e42458153006e040c1138a7a8207131c3f385e1103e0a942f6838b09c6040c40f876f0c6209ec0f582f90de60402081c275051210040ae876f14b2099c17487c706fa1f7c2fb8283092a058c21c843f01860c8c18f82f7020504061e4870481f3003c16586730cad022e3118a5905d625242e986c280d3074c338406594f6041408081fb061601a42a8834d0d02099c52c80650c46048416580270fce067407c84c70ede1fe427f811507ae0f744aa834d07f2004c05284d1011608441b985a303c20e9c30881c105b614640fa4115825a0404090830b07f201a4133834d14b2009c2a880650fce13fc0fd87f90ede041434089550c460674263815d006e08c43e88581103e100409787c70ba61c0c08a8650825f1fe43b7881f08020e5c17487c7079218242de8702825b172423c858b04d504562d18610820b040418580690aa20d3434083d707ba0fe452c8121004e1f9c0ce80f904ee29ec27f8105014a13441b983a70a320a94547410594f601a412182470aa20fe41338101069a296409080270fce0414080812106160fe40348267069a296401385510fce29ec27f876f04ee091c34083d707ba067407c865702ba00dc02c8401054a1f1c0618a8f02ee1c0a082ca7704621c7c10380a70ed6159423c80610ed205ac2c587fe820329ec2a88069150622dc3f3876f143229643c58a0280d315440ce84f900d219b453b8105070618c453d8151033a15441858069020a0e0c13e855901f20fe41a683d507ae040428c82a5151d04060ce8551020a0e0c31884f914f601a43368a7706160fe430c834d07aa25542c087d107ae04841658027072209f413487e7057604b40978801022a28d418c8599083e05dc0ba803708f202941088101075a165c36586c50d1204fc33d417582ea126c24f81570d121fa20bac2df042e08f435283ac822b06742a88105070609f41fc830b069a0f541eb806904d204bc4008115025a0b2c1d380a5042e013c16f8037093a1c0a0a8ca83116e25142ef82f1028f29ec54185df143216742cb8356827f051c0ac412f861615440ce82a4825b0c2c0828551033a0e0c13e80690ab203e415280c2822b06742a88105070601a418583f9069a009c1c8827d04d215643f382bb01f205ec10e8101054a030a080c101074d04162a8819d01ca038c32b4101946a13cc1d64075813e146411e822c80d315440ce820100d2039432b4069820230bc53b8cf114f6080c10081ff0c0e019427c8d3505763a542a880270fce067407c84c707f20c2c1c1863104ee09f40f482cb069a1cdc2b283d51b7a00dc30c895507ae100c2c0806907aa29ec101860706ea28642ef88b7140a11a425a852d146a12ac19183aa80d301a40c785d3020a32940d78c1b0226156c26781490eae1374706836b19f6191c070861908061e6c3bc8dc50d9216041bd852d146a1c0c6848e2102ea058c216854907e6011431f83f51c560dbc71e8281050a01d451a8a31071a3b7c34786910366054452782e51d6e273c09f40758bfe168c0e1807700ea07c406182df151d0416082868f0c821a443f387810a220d3425a82a503a6030c0f283810d8a1b2c16a8159079204bc44b410594ee18642ff85f3096a0a9419180c3151e078428c876d01560eb2034c63114f60c2c1fc85510c320d341ea89550b0207fc20183d70402159401b815d00ca09f413b8607004e1f9c15d819d01f2131c1b386eb0d1e1a442d185f3072201a446182e90d96079429689df0e060b0c0f88105096901a60ce85510616009c1c881ff040215940ae82cb14f6080c30387e7057603e426383f9022a075451a83190fde0024034819f0e521b143658159025a19ea0eaca7b004e0fe426380f90aa21f9c303820104060b2c08a8a13069a0c2c0d9820500d2136419181d483d329ec54184af1432177c45b8945020e0bc42ce858e83cb29ec3c08009027213c43cf819e83ab030c0f041b38a5a0cf4381817f0363030c54781778472127416f41158616126450280690a5a28d426c810586461492080ca7b040207fc27c819d0aa20fe418580df070618c4080823100b60adc35d86930b46252430c8652820311e412685650b0a0822032c4c70aa201941e8819c81f31544293829709c60fea03cc59b05e1019623a807909a2009c032841d15060c2c2a888b7022a19cc1c8810101f1040e2bc815682030bbc0808a8310aa05dc53d410182021b9c27c41018b42186454189410202207c27c410183ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3714123806505810b0e2a482c285b30a2416c42df8006189210cc26714fe1e34540416f82de122424040e181c21de20bfc3c302fe0862109ca8305a60fb410942c386d20b0a16cc2b903010b5e2a6844d05810b560f1880a82fb078c0be42c38b860b0a168c2ff0ac20aa41808e94859b1b6c1438e890bc90a7e744829e85871574376828900d6060475782b885830da437682bd8aba01ac1448eaf04920ae6143828084bf38e412f42b785ae157a15ac2d71d410aa6356855e853f1ab475042979c56153a147ce2b1c7d0a361c485328017002c29942899dbe113a141cedf0a390a0676f836280fb01f45404035806200d201dc03b14f9051e5868146832b065425441f1900e07c213fc61d0ca9008e01185f484f3035c1a042558a8209520eac1d514ed045608a8a76806f0c3c01b407580ea29f20dac527036909d61478a7c81c309cc0704137826e2a02139c11306ed09be08e846c82fb05f43a2419b89aa066a135c2571c29084e14e8337011e084a0e2c7cf0d36071211ec59d047909a654188b708c9099e28f8a7d001a2a0212dc4e5023d0956261850f07de13b20f6c2cb0a35028e05181ec841b002c2998cf1041902de05b8436845f294c117409f92b224f449840659c42019201dc09f007608aa125c3f905f61d72032c51500ca38aa123ce210a9e1524715837b1c16022a032c0650df1090e6238c4507661a8c357423f813e0ed41d2423d8d4617fa11cc71d06a1057e6e38766817f1dbc0af40b99a3e130468e40218046008406040b7816e02e41f9401b817a02fc1f940198032006c06042319b7a095c22586f88203040436c422f928e1aa2116ca350ea1089e21087ae843b168c0e3421787321f82108c5a30ca5082665f8684840f143423141fb90a6163208ecd09023907e620d86ee83ef202423b416d82da055a0d9c72f0df1063e14c852a826f17c40d9408b9b8a022a08ec70d031d027653b809d026e0472045c6c9011507d618183db0a2d07c635e871283d7168c0e041e992e21eea0f2cd3504ce34ca0f0ccb7012a09943f841d5812a045665b8c2f1836191c1328114838b1a6436886a10a6106ce31f861f094d063e68887e0813729dc53e809b031d066e169831483331d9c12b40138026003c0cc865683233714343418f8e6204920bac6190651059e53e829d00ea0cda01ac18f006a0a441784151835629fa09fc3530eed04be188830b126104b621687090da614da095ca7f04e62b54137411f8a4e0a7a015c4c70055045653b8c2f0a0e1fc2080ce21033503060608a8081f3019423740f78226206465240f385ce14a4203877a812b32dc37b408b894e01966e88dd8801b009c07c85550a96003454188b70f5a29ea016ca77014e0092006c0f90a96098412a824b15aa15541338065004e003453b82070206101c0538055024a03cc0458565067e059c1a98513012a1dac53d818f0ff203dc01182d905d6168c263802c81ef009c0ab82db06aa28044be86ce81db030c28c81768117009c03280f301f2152c56a824b04c2003453b80a704aa099c103805514f60ef420f8091057e05ac09280610aaa03b403280f915aa09840068a77080e029c12a8267040e03cc53d841f012205ac0308555004e1b9c045812b05b603dc1aa839281ef03e456a8261083e0244133800d14ee029c032854b04aa081c030816b14f61b9c045812b05a2009c2aa87cb0fee0fa2076c4c70c4605840df810114ee029c095811501ee03b416883eb0725045653b80a702560b443ec41018ff225242d183b70ca2174c1e4857e8117105c04540f38ede29ea006c00d0ede29ea006c0f301f212b4252800d00ca09841258ad50aaa29ec2738101002605ac0e9862f0afa058421781bf02f61cd43ad837d009618bc24387f90d9e25242d885d3020b198c32d4101903e15940b38a7b08021fe408040f3801a019407c8ad50aaa03cc082867d07a6131a082c62f08f2059c2e88a7b12921fe41db839681e729ec46588cd0c5e1dbc3fc8396810711e41f4401188f20642006ca7b022a009c07c85550a9604143fb8e850ede0e4c03283bd1c1a099c1878037001e003431782cb06f63b7c1258ad51c8a089c65280c5098e146c0088495007a06bc678855b0bee1b1c6178cb70c220e2467d81490a6605947108733057e0aa46e8812d1b7a142c0418267061e00dc03280f90a96089c56a84c70496045401e8611057e17dc0b281f9020a15543178487092a207c3b7802707260ef413082550a82151c04780f3013e0aa440f876f0c5e0f9c34a83c9025e19c4210856b045a08fc3fc84fa81e70dfc085843f0c2e051409787c881070fc406081570f120b441b582cd0a923a541b4855d01061a541e48eb7023e113c29b866507320d8c1438eaf1d3e1ab43768e3d1c5618fc3cb87a70449020e16882db004e019407c854b0ede0ef42aa8393044e04b46de862f1ba21b1c7108cb7185e1f7c6788ca50fee38341bd8e4506fe020c3998e850a963b7c2a0854709b212b418f8eb70572113c24d866506c60a1c7578e9f0d5a1bb471e8e2b0c7e1e5c09f80f30821020e1978083057210842b583a101560714367413f846e2a3c23981f7073104be04f806103a6136419183fd0a322a3c15e823502f608ba096c2d307da0dfc0478466822b041407c80650c5e155440f840106f9) (ReplayFast.packedGroup 6 0x17740ef879c81f32a0c706837b0c7e15242e182b505821514742872f087a110421d8dd9070237142b180c30ef20d1c3cd40a5996e03dc08a830905e206b4688814b0eae371426e87971bb203e412380a506f6015c706808b0b860ad416085451d0a1cbc010801b0d2e0e4c65288070b420b2416e82f303f5029613480bc80af36f41238dc50f2e104c74a8a770b12329465b8a7f0c8e30bc69a805704ae029412b8dbd183605bc6ec8dbd18361fb400c839305320dca0b7c79b02021774010801b0d2e14d2052c0650571015e65b8a770c8e30bc60d834b19e20bfa00ec36702ee29dc6e886190fa2191c6178e45078629f44a48d3514fe36f460d828b076e0c4c75b82dd194a044c139855b04420a34285875709ba1e5c0528e9500ae25c45ac8e8505b20a1c00e89711d0a25f430c83130fa239144a48dbd07461d34706845b01160ba4161859707561b4200ec01d116e18cc34f8396803b38340ea808b003a10dc161405786ce29fc4a48a7d14ee18641e18177014a3a546de8dd11a6a306c14583b705ba3294089855b0c8e30bc13982210eae1e5c146850b09ba3adc189837b1c8a38841d38e0d06d615240b88367078605dc53b861906260dec7108949076e0e9c7068dbd18360a2c16e8ca50226156c1468647185e09cc110850b1a6a1d5c26e836b0a9229fc53e819d1d6e374472282930332139c173852902f2104c0ca816f00ad066668482d91d2a37140458dd90b860ad42a2872f0332008400c823b008a33c42164171996e04bc2e18d0905b237146ec8171056902960ce84df0ec2029438e845a825f0a2c089855b04e608843ab808b0c7e0c0c3e040a5833a1ce429484df0ec204bc24580a50cc10b764a488070b420bcc3e942b58dda0a1415c83e10569015e23b805705b90e9e45b86330b510e8e4a483b7116e205c319874d0b510c4e4a48a830bbe22dc50c86330ad212620bbca7d0fca0fe453f819d098e15442ac801306260e2c15286e509c60e0c2d382e504fa0d3406183d507ae200428c8177074e105405283a285231544263819d0bb21a2c17d85750a460a421e1c02714f90ef6541824110a216a21d1c0370ac90e5e45b8a19140a1c3c3f34195832a13841b7845a86bb03841cb821685b3342460d8113185e088c13983a283ab2a0c1bd8e211c1a36f460d828b01ee156c146825308161d5c26e836b0a920da46848cb7049e30bc0ea8d110296371404585c305861bb47538ea900d6270c16c86971d120a6412b854485cb29fc0ce8a8312a2177c04c8a77116e0e0c14883bd028e1baa05ecdbd1b8a1b241238a830b1232947058e95150a191c7428c1b05ca02f47538ea9078a095a172cdbd048e371436482e50582095c3238e211b7a306c5418e0b0b12022c65285c304860a620facdbd048e37143648e951c423a1403282e503ea1b44713859d0d1a38542828e0c82e315140b885c707250c3e53b80f3150a101c0538295142e1a7c0aa8809056605ac33b876b05c20c3a021c04305650cb653f861b0c3216e20b8c72f02e20e4a098ca770262103454289490c0205642f48581065a200c406896306b90d9e1e18a5906cd0f1625089c30f650f0e5408a7f0f190ef654189510bbe186c58f8291028e193a17dc5d905f50eee36885d907750d2e022834b05310eee75381c5086a10e42ba43b9986217e21d9c3dd04fa134a070c21708fa0d2c65280e086cf0d9c54041cf9c420dec0e74367876629ec3b787f90c461e341b387d509d50ece3c68a7e875b186c30c835a872f311c62286d30d3a14da17cc76f0ff225241db82f9072d0eae34585fe874734440a54399871a1bb2179c5d305e50e4e60d872f03320b3414c438d86f611321c4c37b0a990e1653b8647185e306c67d817d03a90dfe0e9804086bb256c475835d09ed0bbe20689bf05dd0df620e86ee85df1dc420640538ef20bba014c05300510dde1b78013065d0dd6209863685bb0ffc16e815682a30dbc52c81510bc50dce2ee8100807729f42b883450a3200ea1b7c55507090d5623a84e703560e2c5aa83110245000607286e508f20002197c4e703560cba16dc2db06a90d9e07d82aa814729dc14d80d701450d9606d810286c722c4385435781960a3219cc9510bb61a2c2ba40478672011a16cc5610bca0b621a8c4df0ec10d0605880af0c42117219fc673065f122c1c5431f8c420c7a193c5e9065904f653b8055027a1f7218fc61d0561005e296801685ff306c17f431b996e306c652824f00a10c3e370802c808f011c0cd430998361c9a166cc47188a1b4c34e857084870f141214287860e03e419d861483eb3a1474a86ed00d60a142b0828904920a0414385e51d122a140fa87d70db502f674a8a851c423a1416640518e12014405e43038042006c34b42ff94ee30bc32385f8859b019470a8e2703e904d609a848484870efc0f941f586d21bb4035856105820a247538ea90492128c4e2828101fe0b320afcc3114ee306c2e1828f1c4e38540af824309dd02f660d80bd0e1104b61a6855103e902f62e3842d025a02f422242bd88ae1cfc15e42fb8d160d9a168c3010dbd0ad67428e89056a1794143828105a2199216bc37b05ad03de14580f685731bb414282b70f320a2475782b90cc90bde465850885e315ec0a442ef81160b0e710837b05850bae140866485cb)) (q (ReplayFast.packedGroup 6 0x18642b3830514aa0092034c55109be0b8c19f406594f6019428f800d14f9019654182cb069a0c2c0088a7f0aa229f42e48adb03fe08040d080e504da19e405483d714fe1544165833f09b2138c011834d04ee2a3c28c8059847e0162030c01115b6040c53d80a700b6049c2f986930bfd01661858a7f033a1544152834d07660b2c32b86e5006e19e41c1815707ae09dc0d84053983629dc61786470859014654284df0ce10046008862314b229ec3b7848d14fa00345404005800a0f640d2403589c606d2008c01114f500be4e88853086500a6209859880232a0400840259292201c2d082f30306159c15880928023009453e80111186252401a8775063209fc53b802f005223bc499403594fe0d9c0088053033a29f4461894900c20dbc01780130b3229dc20e895f00a205742cb85eb0b5a054c372803500b20b9417a82a101561b8a028c367002200940298a7f129200ec0308a4f14aa0dbc3f38a7d005e29dc0498ca51a6a36f460d828b06aa03dc2ad828d04a630bc32381e104421d5c26e8cb7033a16643e883bb1d2a3adc51a88c300ca0d9c008802500a629fc4a4803b149e29541b787e714fa00bc53b8093194a34d46de8c1b05160d5407b855b051a094c617864703c208843ab84dd196e06742cc87d1077610740098eb7146a0c2c49386e505220e2c15280690b760b940408e0d04fa33c43e0836b1a1237143648c2f0612014453b864718360d2c1188257071238541c6808c80cb39140918dd1062221e41e4879707221a7c2d786cb05662a0c70681390662285c1b5806505de3a143b682d70bd2385468482d90102063a049ca350d7e0b74301886105de13da046c4e3061629dc3238c2f1d2a36f460d837b069a19e4046837f026102361eb8e85046e094410782bc8103332466584910eb21d4c046819f008501a651a818d0b5d0186461803109fe15443f34053804a00444a48a7f00762a12012ca7d14fe186453b82950c3a188430d83670022230c196802f034e2a1439c84c7025615042a3841309be09dc203867109160284366811b004a0c8423d813507fd00ee263819d08260aec3dc859906de1c1a018c341034d00460088a80805b2a0c0a385df0cb100a653f85510131007660d835c802329f44a48d3514fe0d9c60d83c302ee007414a8407014e00bc0148c31033a131c02983b7062603cc1658e95002232dc07b8eb7005a035c06d86e1010211e432b816b02c205ec0b485410a8e024c34f875b02aa00c4499845b0932174c13f8069142615d407881c50da2053c068403188f20edc0188e0d1b7a0a2c2ad828d04a6102c3ab84dd06d6131c722869f0eb624bc24c83d31ba2285c26c87971d0a0bb407782c304ca006a016c367078605dc53e801d005e014c189837b1c4225241db80311c1a34d46de8c1b051629fc01482cb002203dc2ad828d04a6102c3ab84dd06d615246848eb701e63a5461880a7080e0a5472285a70256172c01681250a82151c13b8061007608f4678872d0f3633ec68887791b8a022c2e182c3056a3a142a2880907ea1dcc3ba869f008a0f240c2831a812725242cb83410bfe0b6c09e8157013a0ea41908323096d020606b80db009d01966de8c1b0c7e0b34097401186b6028c06d80110dc1014e53f836714fa00740178029014e101c14a81771c8a0f0c69a8dbd18360a2c30d86210c3a0cb41d6831f025600b409285410a8e03dc13b8cf10e5a156c267814919f61d5c26e83bd01e63a5402988b70b5202cc3b4852d0741014e706836b1d6e342401d8d110a5a1da438e88cb05b60c3c11d8e8500a500ee20385bf01361a941d0402f94fe0dbc2cc8013083a018a014c36702ee374430c87d1003a39141e18a7d1c42252469a8a7f1b7a306c14583b706260b741bd80f3194a3a540898eb7081606b43ab84dd0f2e00c4706836b0a9200ec0328367129205dc00e8619007634d460d828b07860edc16e8ca5022606b46de840b0eae13740188e0d06d637443cb8a7f033a131c75b8a7d062603cc74a8d090fa2391404084e714fe096c02f84c7033a0b2c0538407052a285c4b88809141208e4274822b0ed61aac0b981cd01260ebc03186e10a8204ac093802904ee00bc22a81d081033a140408d350c7e022c00c879b0ef234446788cfa81030b0c36884370d160bec0ef85ff0c6207aa032ccb7049e006c2e18065056a10dc2a287ed003209ba032c37b1c4215240798e95014e101c69a8a7f0b860b0c15a8e850a8a285c4b88809007208e42df8081018207cc137401b8c7e022c010801b0d2e047201dc3b70ee61dd434f86050b2e19ac2ff4039942e07dc24c4031916e2864319869f093100760bb8e45078629f471089491a6a29fc1b38dbd18360a2c53b8c2f0c321f446e8801d06de293c52a85991d6e104c0ce8e95077634240528d0906ce00745278a5514fe0dbc2cc8a770c321f441e18949033a0eec53e855908263a5457e8eb702ee37443238c2f1c8a388469a8dbd18360a2c149817d09ce0ddc3a387650326102c0d683c100720c44018863104fa33c43ab81a905f633ec26e879706b2344401d830701f236f469a8c1b051630bc53b864702fa102c3ab8797035a137418382fb1a12104c74a8a7f033a2bf471085df0b12183c2348ca502fe0b6421685491b8a3764397806503ea0ad422181010386) (ReplayFast.packedGroup 6 0x1f9c3d78d3506961b743538e27051e048c53e8a7700222a0453d814d1506147c3f387af116e067430c82fd02fa1bbc20f86e5070618c401641239c8a048c376863b050a3a540a3411380b6044c097418182fa107c370417f94b21fda0a7c369029d05f61be801082d306ac2f140dd802213142a88a7b1506177c06e841f083a1b944a281690b81053e2ae806901661bb40a78664820f389c36d810682672514099417b9d2a0382083c14706de0382073c2b701b7034406d82ea8103251453d805b063e020453d8a190bbe201c02d897b05621a7c08380e682d3181c2d940d7883e10740b440158b920a544a4805b02f61b2c02782e901ae00542cb877f025503863cc8561016603840c04179946200220bbc7eb0d2e0f34296804282e3186402d8a590ff21dbc40a87f682df0674019873b0cae107406b824c82d3172403141478f321584059824901c30a0406880e1028e17320b2ca7b1432177c3ba88bf0c26041c08d414f829e0a020afc01108f21bba091ccf1024629ea02aca8100aa061a0a7c06b01a10536540801114f60bf420d80110e86147a091c6db0486048a0a3c2d11d09002e2bd800a81f303e42bd40f181e215ea09cc6db0e12011410d40a59c420dec540833b014904d660d80f71a1229f42da87790c4e07f419585f882671884040413194ee1a2c193412f8c320d82093cdd10db9048e71086db0f9a38cc71a83bf08a6242c001809a81cf251430e80e70ba9046e09d85ce822b004426a89450bbe016c3e18575022a200c0b2874f078e132208ac9450f8617fc318821c8227106458881e68207068c032811d1a6a099a080c8070b55028e1bd80a281f30a2c16a80f681e30254087820881c33ac43d240db9d5e0a0a068ceaf0f4902f66e386c881673adc14440ab860e0a5a054c36b052d02961838548814711bc2a640a18e5e385a04ec15f0021026e0e58a808133188c19640938eea09fa00ac01504f102361dc804480a3191c60d805080b310a402c40818b2a161a03ec8bf0e5501960be80f680b7016c28f8a7a80b72a1400880d91501016617e87bc80af10a440740519ba2155a01dc8070b422524179401180222a02017ca5905ed008611a8132803b131c23081be8023004428f8a7a802300740088261004229ec3c682270b3100760178a770042004453f8a7d0406007445881ff0402122c53d8a190c0e131c01d85550bf6126421080508077286453f805b0b322a14210822c805f004453f8a7d040629ec00e819d00422544303861912be0d7c263803b0cde08b4542401d94fe29f40088adb003a00a40ce802114f6080c50c82010c0e22dc01386570aaa1262014c36514ed007669a8dbd18360a2c53f801114fa33c41ab82530196008453d8589194a044c0a4875709ba0074705836b19f6067475b820314322b6c10085df12a2181c45b861900ca09a409d802d0d6618c401384990aaa0ddc0148d090cae09b465b8d1101b603943bc8c2f1c8a02f200ecd351b7a306c1458a7f002229f4678835704a6032c0108a7b0b12329408981490eae137467d819d1d6e080c50c82010bbe254430388b70c32019402c8e451ba21e5c013802f072e12646178223029a15545278377003a34242cc82870776015a02cc021002229fc53e88b703fe0804245819d14f62864303855100460d341c5859909c612e4296805880cb18642cf40298aaa00a2010c0210a3e29ea010c78d14f6147c0088a7d03fe080456d806500422a0c03e836f04ba05d404c407d833a29f40088cf103fe080424580650042230c7228a8314f6181c0308a85146a1f9c3c082050b320cbc2f08a171426295469a8e851a1200bc7068c1b05160d5c6de8253019603dc0a4875709ba0dac67d8cb7150a3adc74a8949150629ec53b8c2f06120bfc32386190fa2024c00e83bb194a371404582d7069609aa030c4c7082615ca010ca8314f6008453e851f005f101c165894900222b6c0ff82010b921b842458061013100860328a83059629dc53e8027002229ec28f820103fe122c2e4808d1d2a020469a8dbd18360a2c678835704a6032c6e886190fa2191c617837b1c4225247228e0d0c0e0e14110875709ba0dac2a48eb700420dbc12e8245076e00dc16e879b086e329411180e11b8a022c6ec806905860ad4742854500721cbc03e81db018100860328a7714fa009c54182cb14f6147c00882011d6e38841bd8e0d010234d46de8c1b051633c41ab825301960e14110875709ba0dac2a481ff0916023474a8dd10c321f443238c2f1c8a1d1c65b830901c237140458dd900d20ad42a2872f0042006411d843700fa0b0416e802f1d09023626f8a7b0a3e19cc3b0405b8916067426f863b0f8a10c421486e100b60e0c0dd86ba80c3186403040818c3229ec52c82f880d338841bd85c280cb29ec03280690a3e0044303849304c21662034ca7f002229f41008adb0aa2067432b80e5020601944618a8314fe004453e81ff040201a45428a350aa216642808a551256067432b80e514f62b6c388803706160e2c3f383b3054a383469a8dbd18360a2c678835704a6032c23a80f702921d5c26e836b19f632dc75b8949004a0bec3e88081194a10dc3cd824f042e371404583891a121c2402282571c2a0e341fc8061011902660818564812729ec40389490b420bcc54282c90792))) (q (q (ReplayFast.packedGroup 6 0x29f40538d091a6a29fc0028a81080e004417e805b0a5a1dac1d287ed00aa0ebc38484d908910166021869705bd005e0028011029a285c02d897100022a0453e80a7025a101c24c87690eea1dcc29683a10372005a029ca7f00a229f2026ca7b002200040028a7f025a05340268a7d150222dc3c1805106de016c50c80a700660b2c2e4805300b2282c18f84990eea18cc1574059800a2a04000840700220bf402d852d0ed6098c023405386a60dc4041813e809b29fc53e804d06de0142026c05b029a25c40088a810002101c0028a7f116e29f4053812d058a102439583a10372005e02d83410add0016002826714f5001653f8a7b0022053454080170f2a2a0c45b8001053629f4203805f09ce0c9401985c905fa1e3c199816d00ea1d3408f839b0ed20014296854104ea0cda00bc017150625143ed401794f6147c53e805106de33c45418a8114fa00340a688b714f6286400b805b09321dd4026852d14160abc18f8632809b013453d814d00b62a0c540800114fa003400888b7143212643b987750c0e005c7228e851c42374419d8c1b01ee0a2c69a81ad0a7a382c65b80f902921d5c652824f1a1216d40a5813701520da44a280d91d2a177c09d80a700de014c37685c3077e1a5c3d8809c80a7000453e80a71a12382c5418a81080e004419d8dd1029a388402d80e1005a3a9c7548085138a1a5c00180ff027101460008011150200cc00680d70e7501361348a7a802f00040088a810066029c0a680df0aa21e8c3df8017072d00b603582a901b5008e1bd8e21036601a437682850d4e041a000ca770c3229ec02d8001005a008c1b7894900760edc3e9402394f6147c01181ab1502139c00882fd071500b60088a8105fa29ec28f8a7714fa0004011802d0aa2092c07281ab09ce038c036402d94f6099c40386190a3e2a040088a83128a22dc0998a190bbe1bfc080816502aa03740a881168047000453b861914f6147c02d82c900460dbc2a8856700761c5a011ca77000229ec02d82c90c32147c0088a8105fa1f9c3fe8023005a2a0428f819d0022092c07280e30cad00b64a485670d7e00ec17483c902aa24d430486670cd217ba011c8070c322a0c4a288b71432177c32c813b0e02044a000cc1b185e29dc323806519e234242da8a7d0c32053453d851f0516156c0a4859100222a0417e833b1ba23884652819d00a6089412c83b10002099c273878f0e9a078c69a81030be2008c1bd80a5005a0dbc2a88e45009a383409b80690dda0a143e8879b008a1b743538e270db603841ba8e94809b053445b807d058a1172016c01100021e1454040238022147c30c8a83048200141b7855111121ad2002ca810f0a0042000cc1b051630bc53b864700ca156c67881490b2234242da8ca500a6089412c83b1029a29ec28f801114fa1864540833b1ba2388465b80050be200b41bd80a500020dbc2a88e4500b2053453d851f00021544722836f0022306c1458c2f14ee191c032855b19e205242c88d090b6a3294029822504b20ec465b80051ba217c401680a506f61864540833b1c42016c4b880231a6a0d2c36e81b300d21bb414280511c1a1a9c71386db00990166742800d06d234d41a586dd036601a437680591c1a1a9c71386db01b205ea02cc14d00b622dc50c84990eea1dcc22e4051829a22dc03e82c508b9013607080d91d2900060088c1b051630bc53b864700ca156c67881490b2234242da8ca500a6089412c83b114fa32dc0028dd10be200b4052837b029a29ec28f8a8105fa0cec71080511c1a04dc03480011c8a1bb41428061001a3a5469a834b0dba1a9c71386db028d008e02d8171119605fa000c051005a29ec28f819d0022133453e8a8105fa0fe41a683db0046092c34080e501c60004016801115020f6c17e804714f6053450b802d1ba2306c6528a7d185e342453b8647196e00140328cf10b6a0a2c2ad814900a608940288e0d026e01a4008859104b20ec42f880a515020cec12581e506961b7435381cf050a3884713851f01ca038c02c8e9500461f9c1bd81770476026c229825f028d000616982cb03ae011c03684790002172426c84e300e602442ac850d02ae0afc324804d0cbd01460a6805b150229ec28f87e70022306c1458c2f14ee191c032855b19e205242c88d090b6a3294029822504b20ec465b80051ba217c401680a5033a133430c82fd06761ebc69a834b0dba06cc03480ab1c8a1bb439d863b050a3a543e880b314f629dc30c8ca519e234240298cb7183630bc3238a7d029a016c540851f0fce1ebc69a834b1ba2001436e801106763884016837b0156391403285b50516156c0a482250be206cc034859104b20ec405286ed050a0bf4266819d0c763a540a386db1c4e02843e8871b09c60a9439d85df128a1ff40bc84430876075c2ba871500a21a4445b86e91432016c6648ccb0d2e1d640218909072a171452789cf0c990146028879b046e0f9402340b39d0a01ac2b080b30cca0a040688ea706f210e419c40ab805a00445408a7b0a3e067417e824b01ca038c0af402d94ee29ec28f8011150609044a288b7005a0dbc2a888890a0500b67108dd1183630bc53b864700ca33c468485b50516156c0a48ca500a6089465b80050be2164412c83b100222a0419d8e0b026e02ac541814d14f6147c0ce84cd05fa) (ReplayFast.packedGroup 6 0x101c02981ff012d000e53e80870006031c14a863903fe07b45404003950201040218045006a01340ce827b12e2285c53e80870596000c020804312e2285c11c87730eea0f244a487488007000c29688090ed21e043b982e902ba054c23c804f02c2150c048821f00560afc31c80e901d60c32001ca7d0026151c165837b0082010c02280351c1a38846de800f196e083469a8253185e03c404a81490eae13743da804d194a1ccc12a819d12e2021c722823f00060b2c263819d04f6285c0b587730aca0fdc501803d006e17dc00e861102ae117c1c34003800602bc0ae862d0b92056c0a9847900a23a5404881910182008c6e885d6800700d47068971142e3914174849914161dd45188a2b079215bc281899d1ba224f44a38e950f2e1f8c08e85d70046000c056800680a719dc170851a80a304740f9860d0ad900d626b88b70069013635e89d10592159c4b88a1705d2126450587750d3e15bc429867e808b048453e40439502009c53e404194b229f41b78a81002500b60098a80804310dc016401384f606742cc8013070610741fb400f950211d454080210aaa29f40078041150500b61b4802c804329f413380211501010610c88b7004e114401dc015006b1dcc01940319c421ed4045814e801f2a0453e8087059600c400781ff02e6013a019c0150eea1ec2012c3290c5a0092018ca7d0356021c165848b0aca0fdc02e8494804b230c1948629034d008627381ab0e820e2c0ff82010915005e070829f1d2a0c040734015916e1eaa008c39f08b90026063863903fe146a001c349068a03b4060400180b6000c2a58555000229ec2a884ff063e230c018848711de024a001ca81002205a46788d09183603dc2da828b0196052465b8a810022000400a805b14f6036474a8a7d05fa0cec0048e0d000606742f687e709fe296452a8a4f1a6a0084267875714ee30bc17f86470c32189c29c80331d0a252401287d1077632941a580bd0c7e005c0088a8105fa17b420e80130e6e000a00bce45024e005a019c001150229f400a805b14f61f9c27f8a59004229dc4af86190262004417e87fd01b228d450b804100861f440ac401781460da4353839900590056008841b15021cea004ca7b0002016c004854b0aa2155445b87ef146a28644a2831f12fa1c3c49787750791002653d8017001200440ce801505fa2a0200ac0110dde060400a4009833a004400482fd1501005e53d8017000229dc50c805b146a00444a2834f0c32257c0ce87870c7a0f3c0e98363045a1ebc52a8a4f0c0e2a040a88043026200cc3e185ff0c6219d4138840f0316032408482290b5e1c9408c40338002164c02d401780220d3c0ce800983f20042001ca7b0002016c54185df00122864458800306de0d8c18f89450466239c32240039502002453d8003002d00860b78010802f2a0c00880330e761f9c3d780d714f90056000805b00220f3c315822c8013152c0ce82ab1501000e53b8a7b1506177c000805b00222a0400a8a350632286445889450c3208cc06c813b0012201c09980030daa02042d781a70d8a218452a8a4f05de13d2004c001150628642ef823311ee29dc30c88b1128a257c322813b0022016c06c8a3505fa29f40ce87e70ffa0d8c1b687810012293c00b86c5022213c41778114802f29dc00082ad02361cf405d401588360044540854b0e75000e00080790559000653d8a810006139c0008a7d0a3e047c13382a3080e004417e84fd05c20ccc1cd805f0f1e05b401985c9002a150413e8642802b29f41518075003e0cd40ee816704ee0082001c0030a3e29ea001ca7d00060034540400589be015a001ca7b002a000c1b78034800701146848001000a004453f812d1a6a306c07b805b19e216d40018779017204d46188619129200ec1db87d2800729fc00a8cf1006a15042a3800506f638846e8801115020cec69a8c1b01ee0a2c0d6853d009a38343da8001025a39147428369008a201c53e80f31d2a32dc07c81490eae34240a6805b0be204dc03486ed004600b436e8ea71d52109c07784a1138627144a485a100060d0c046401594fe00541b7805114f900560228a7f00b62a040008407000a00444b88a7d00660b2c2e482c9100e03cc14a80a7002e1c7446688cb05d216dc3d0859503e2105c35f801503b2252410a8721027a03d43b586c0808b342469a8c1b01ee32dc652824f19e2015453f8053000a0dec7108dd100222a0419d8d35183603dc14581ad0a7a013470687b5000204b47228e8506d232dc652824f14fa03cc74a80f902921d5c684814d00b617c409b80690dda00b40118ea71d521b7425089c30d2e000c0228cf10e1101562da814a806b29fc53e800100222a04019800505961724169819d099a0a5420382fd006a035c0eb80630132156438c84bd097e058404880c302ce18c404483e50822066c4a481410421014e53e8a7f00a60dbc02840538002004453f8a81006629f40538407000a014c30385c91012182a029ccb7183632941278a7f002200141bd8e211ba22a0419d8d3501ee0a2c0d6853d009a38343da800114fa03cc74a80f902921d5c0968e45080e05340298cb7183632941278d091a6a03dc0a58cf10b69014e2f880530a8e150400b871d05b6008c36e8cf1029a285c02d8971000a2a040008a7d01e6342469a80590002)) (q (ReplayFast.packedGroup 5 0xe7450b815d007e00dc34f82bf056606f411c852d14fa105423b831d059e0c5200aca810006036454080070006002417e819d099a09ec005800f0a8e1504009836f01f60134542401380920fb4008819b003e023c10981430215001e0018a8105fa003c2a0854701f60dbc0ce84cd009209ec00483ed14ee04a40088a17073a29f403d860704021c8c0de88090e3a001a008c2d303360a740b181c903de01dc1038336801f2a04007400b916e000c0058a8101b21e34542800f06de00ea005ca7700162a02007c01314f90026008819d0006065c004836f002e1d2c53e4009800600440cb8009001e2a0c45b8a8101b22a1400a87730065005e06680cf0de1002620d80088023004407d836f00062a040078a83116e036454282c90065004653e8a810025003e5408a771506002e063800301b22a14005836f0e9629f2005c0c714fa06dc14a80150c0e18e2004c19d0a960024066820a8013152c0c44003800629f40068a808007000c5418009116e29f44a080411502009c00a86070ee61dd401983c914ee03543af82950ec603f4095400994fa152c016400380062a040068a7c80072a04005800f0082000c0128a77001229f2007ca810f19002e53e80271501000e53e8003001a2a02001ca81000629f453b80a7052a031c01481250596172407e812a80130a5404382cb0011000e540801d1a6a000c742804314fa021c0208dbd1c8a003c65b82cb0ce6002c05880b502d60b244be85a9091615941fb8ca51c1a0314086803719e215ec61784cf02921ccc3ab84dd06a23a546e8802080170b2c53e8087005e29f42638087059619cc00e8d35006a002c53e8035194a09ec04382cb0ce622dc174815d0aca056c0b08e950056008a005cdd11b7a003c65b80951a12010402180331c1a329439980031d0a002c0a58cf10b69002e710837b1c8a002c129810f08161d5c26e87b506d21ccc3cb801b00d21bb400b86db1c4e175c353801900423a5420987b90c32004201ac0410ace0ba4018c61908ba00d424340239b7a34d40078cb7012a002c1298733035e383400e80031d0a010c722840b0eae13746e8802186f638843da87970046006c08e806907b21bb4010402386f638843da87970bae00c405b8022806b252404985d3100e1684082402f985e0a54004401d824229f2001c04314fa021c020800f008a285c4b880030ede202411c827b033a00744b88405062e0ba437a887b119a07a43b7802f0c6a08bc026881f0b5a0e3c04f80bf054e012c19e8759038d00760038a808007010c4b88a1714fa021c020800314ee031c14a86390c0e07fc404823900a62a02003ca77018e) (q (ReplayFast.packedGroup 3 0x3c1b780fb0a8e150454080050006033406780c714ee00440038a7d018e29dc0268026800f0fb4003808f076a0b1c0cb83f6800f000c024827b033a01c417e83ed053a066a002c003150200240078007002a09ec02484cd033a0bf400585470a82004c07d836f002e29f4043800504f6000c02484cd033a0bf400981c107da005c53e80870c3219745428019011e0ed401c810b058e1dcc3ba814500fe054c22e806708ee19c428c842a803309ec0ce807105fa01241f6829d0335004600182fd033a1334024827b07da00441698047003e023c15f856507d605ac0188196802f000c1f680710c3225241db817505fa) (ReplayFast.packedGroup 1 0xa7b0a3e000c000851e8007000c540800d14f9000e53e80030aa2034c3a5400394fa2a0400680090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000004080002000000000000820008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000004080002000000000000820008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000004080002000000000000820008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 107, 157, 175, 182, 205, 206, 219, 234, 243] 0x8040008006000004080002000000000000820008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

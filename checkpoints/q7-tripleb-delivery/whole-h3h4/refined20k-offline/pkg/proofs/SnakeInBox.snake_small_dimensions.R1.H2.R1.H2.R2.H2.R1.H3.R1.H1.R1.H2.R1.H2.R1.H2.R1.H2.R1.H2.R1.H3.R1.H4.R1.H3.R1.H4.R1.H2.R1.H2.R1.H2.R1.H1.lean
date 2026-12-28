import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1b43582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x102a03) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe61ac31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219c32849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1101b9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e879) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434865) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c63867)) (.fork (leaf 0x115195) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21a433829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e478881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f47a8bd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464851)) (.fork (leaf 0x10616d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4e01c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x1622bc54831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19626c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1181f5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb0d5a2b2)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d44a835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17a2ec568ab)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x112a23)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba344668cb)) (.fork (leaf 0xd219c32829) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101df)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x11219b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x1161a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc568ab)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438841) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469853)) (.fork (leaf 0x1021c436851) (leaf 0x12a824))) (.fork (.fork (leaf 0x103145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc558a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xba56d236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3184b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17a2e45a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x101163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f478881)) (.fork (leaf 0x15e29c4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10f18d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39452865)) (.fork (leaf 0x11718f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043f841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c71867)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2ec578ab)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20238460881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x10f195) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x6704e)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x10218428821) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb60b5823287d31ba45d586ea87c722944538b1087bb20b444a43af960a079c1d741dd83ba08ca1ecc20704650f1e57f8897178e22521dac26715f90c5e18b8b00875f141427b426384c62bf21d2c6b50d860ad21a1c34315fd04f609e866f16050e7e2798b04870f2bfc119837b104e22721c2c7110e2e0dca1c1cafd04ee07b413443818d021ba21bfc78706f50df644c8bc311390dee45488a304650de62c888a910f10dde29184ee86e7247c1b9436b86d20dac1164317862e24041b9c92304650dc63798ba70dd90dbe29185250ec90cde204842316062a8419b43578212042c118434f8a4e13ba19bc81d141226fa198c8c7119608ba196c4ef06570d941b1822c864f226c57f4317960223f40ee8900861f3e447d0425f84be37b2183c25f1bd50c1612f8de88607097c6f3430184be3792078c0f11a090bfe0788d0285fb03c468042fb81e233fa17cc0f119f9096e12d8cf685ef096c67a42f584b633ca179c25b19e10ba612d8cee84bb097466c42e784ba335a16fc25d19a90b6e12e8cd285b3097466842d7855231ea16ac2a918f10b461548c76859f0aa463a42c784e63162146c28d18910b161468c46851f0a3c61d42af851e30e2130cc2b055e098460e42c3855e3062160caf7106d0afe57985ec857b2bdc2d842bb95e6165215bc30b09310ad63798b930de10ace1af822c856319ec37842998dee199c36b427d90362824427427b9bfe3804136c83505e62bfa12fcde10002378a015c0fb0056040212ecccd0472333a12dcceb0d0e33b212accdb168a33720b9cd071a1203d60b986a515f503c667c823d19f503b60768ca48017002c65a8ca501ea002c14e82a9196a03c46358c7b191a002c65b8c95193d03d663f8b3d190103c66528c611662318a005c2b101e20aa463e829d18de0a6462f828d189e03d412d825d04be09b412a800b1f3e3e745ef400b80162fb212ac25517f509b613d8c0484bf09b4609425d84be308a12dc25b186503d613e8c4081e30aa414e8273051a0a3c6488c9318fe320463d8c6b18da318462d8c49187603d4130825d1836307460b8c0b01e2302207acc2b01ea3092158cc9519450abe1578c07046a3022157c25d18150aa6638823b18e50a76139829918b909ce14e82a904e6098412e8c2d185e309c60d8c1d182e302c0778c0885530a3c61e429d851a312a14cc299051e09f461f4299851a3132147cc35000630da146cc43046e311213ec25b04e630c212dc25f04b6308212fc26d04be3042136c27b04da300a13dc27b04fa3e747cd8bdc84fb002c5f5427b84aa2fe2139c25b04c2307a12dc25f04b6303a12fc26d04be3002136c26d04e63e6c7cc8bda84e7002c5f4426d84aa2fda130c25b04ba303212dc25f04b62ffa12fc25f04c23e647cb8bd884c3002c5f3425f84aa2fd212ec25b17fa097412f8f951f262f5212fc00b17c5097612a8bf084b7096c12e8f971f2a2f5a12ec00b17c9096e5f9825595ea2fba005caf117c100260048b8b001509460048b89001509360048b87001509160048b85001508fe0048b7b0015001e0048b65001500160028b21000d08f60028b1f000d08ee0028b1d000d000e0028b1b000d00060008b19000508e60008b17000508de0008b15000508d60008b13000508ce57b8af3161908c657a8af1161508be5798af7161108b65788af5160d08a60058aed0011089e0058ae9001108960058ae70011088e0058ae5001108860058ae10011087e56c800a84332b14005420d9492002a103c84d000d07de425800683eb212400341df908e001a0eec845000d076e421800683b3210400341c9907e001a0e3c83d000d06ee41d80068373203400141b79016000a0dac809000506be403800283572014001419f9006000a0cec7fd0015063634d800683171a6400341878d2e001a0bcc695000d05ae349800682c31a44003415f8d1e001a0aec68d000d056e345800682b3195c00141578ca6000a0aac61f000d054e30e800682a3186c003414f8c32001a0a5c617000d051e30a8006828b184c00341438c22001a09fc60f000d04de2ef8002826b176c00141318bb2000a097c5d3000504a62e880028247173400141218b92001a08fc5c5000d04762e180068237170400341198b7e001a08bc5bd000d04562dc80068227160400141078af6000a079c579000503c62bb800281df15d400140dd800e15cc00240d1800e15c400240cf800e15bc00240cb800e15b400240c9800e15ac00240c7800e15a400240b98006159c00040a38006159400040a18006158c000409f80061584000409d8006157c000409b8006157400040998a92002204bc5470011025629c80088127136c004409189b20022047c4d5001101ee1fd800880e70c04002406d85fe0012035c2f9000901a617b800480cf0bd4002406585860002031c2c10001018615f800080bf0af4000405d8576000202dc2b700110166159800880af055400240558246000201ec121000100e608e8000805f046c000402d812a0012015c057000900a60178000804f00b4000402580560002011c027000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2cbc1ca419795fa11745a78268832b2bec0ca8b41032d13de27b8b04889b1134081441d883a2bfa2ecc4f7160913be2778b0489f313e458245d7800e20022eac6d915f5174e000880e8ba326fc581424d849a2b1a2e7c005109d151644a8afe84a309442a240e381c62be22e6c7c115f9172e4818b008b9323fc58042c980020b222e3c08d15ee18122e2c9011601170e11f899686fb0df457f45c1913e2bfa2dfc89915fd11062208b028b7b08e40924401847e10022ddc23d0d3916e611b806e81cf039c57c40df81be2be2070c0e115f103960728af8806308d40184447888e2c0a0cdc19b15f516c60ca8afa8323064457d45af832e2bea0ccc19915f5166e11c86588573001c15c433d867a2bfa2ccc9c1160516564e18b028b271b5457d45898dae2bea2c3c6d115f516164e28b028b07094456d4345868a2bfa19dc33b15fd00260048adc8b031f0c57e457f93762c0a278c4f1160909ae1358afc8afb08dc2f0457b8f8a2bf22a5c7bf15f90b7e3dd8afc85a300242a5428f9606289427184d28487090c1298768808301042c98afa815b0b7c0568cc3197632e40888af8815b0b4457c8c9519320a3c63f80ad190107860f0829b04dd064e0c98afa8af30c64190822c8aef030c05f822c8aeb0f4c4b183c28ae70a9c02580fa8ae334ec37f8d3c881b1034116456f846a21542d585888adb2be4055810f01c10ac637b82b08ad70dc428486fb0465151e2a38c288a7314e47b245698a723d8a168c2d1195d05de0bb8c548a6314c463245679602207c4b788fc8acb2c041e9881f12090d4672983511ca9158e6c487751b15158675089251d45157e43e887b144a2bec0208af88abb1c340ea8233000a08c22adcdc7054a37122accd971b122d846c545579ca622ac72a4555925e2c422a9c3bf166e0f222a8c7eb0f75153e31587ba899f133c51d8afe8a570dec29582328a9b0314137454992422474588437786ee2c12219caf901ce2c940714359899a05a424d43418b1a21d2152c7ef054a2bf216acafd04f21172132cafd04f20994163c20103fe08b2154c43316090a7634286e884e705c422e425d95f604ec141819284b72494580425586822bfa09ec2350b1104ee09d813d15f503c633e876f0ec503b646988cf045d03ae07f8b2f0209033672983591ca9002e12a854901e2096c1468ce904ba0b54163800b04e60a741548cc91972332c63f8c9501d631fc65c8c51019a2be2075cc5918da03b463f8cb901d63182076cc7b18d231e46478c9f01da32c2163c2c71912325464e42d5992a0b5464f8cb30016332a2a4c1731a2509566938d250a92345412a8d168a930a3467282f705fe0b9e0b98d10851b0b9c2a482d119660a3416a8ca08a93331c1688cad194a331465d8b3f19710b461468c9519390a3e1308c84851b09841638c8a84c30b442a4854d051a0a3c2a382608a9b05dc62b45498a62319a2a3cc2500a6309a2a1cdd3000e37522a0ce0d000a383a29fce1b0a7e386c18f8e1c8a7f2bfc42b8e1c8a7b3b5c1fa8ed48a7714ec5818f37144e3cd229dcf3509523cda29ccf6109c63d7a29bcf8104a23e0a16bcf8900123e2a16ac2c7191e0b5c298829d18d50b1e16a853702ee0b1a29bc53118d105de6288af900f2314a0b9cd0702ee341c0b98afd0d5634220bbcafb02ee3422299c6850fca1d9a12ccd8904b2362a298cc61011a318a297c23b046114b61758319059114ae40c887c8a5325b44b58b108a4b138c27c45238ee21dbc1bd45198dda142409082328a2f2c0c4e08bbf1385143e283878907c5142e47d8b0083af075c58745098dd2056c37645078f161e341bd44f58fe619fc37444f3810608c2276cea11d4624dc58042b386b60aca15bc4c3056d13ae27a8b0480d70e44035839689d31b4c57d44e5809a0cea07ac0f50d562bf2271c5091609137e24f84ab161d04ce1218133043902ce0f2806e815f02bc059822c89bb108420f822c89b712842568b0e89b322e4461823289af2c044808bbf1205135647e8b0089a726f458144d194721ba2263cf19141a3c6a258c3730726086e49989390465085e10b8b2b0435121624b8b73092112064b889811621014e02985af15fd106e293841a88ef1c6438b8b1088eb1cbc396847390b208ba238c77d0eee2c42237c781162100ce0198af8867f0cfc57f446d9a82355a124cd890492362a235c98312b911a62fb876488cf2bf435087c488cb1054261848e88c724145804461906628e41e3445f882a1314247445d84ca2bf222dc9fb178627fa22cc6630cb1115e2478b7d092509167a482451e95051e09f81470c8d11565ae826487b305141ec44539e323c6c50c8a1b0465113e11988191209113659680fe889739dc74444499dc208fc77144379ed610da222c81f1605110e4c1843f86ba0efa21ec41509dd10e657f84cd067d0ffe1ff8f74886f0ffc7b94435940e281458843f1931e0fc457f443389f22d6c277426795fa099c5ac8262886306ec0e38872885f1dbc3b4442d95f61b4c0b086d083bb053c0ee8232885719a4119442983ce13d20eec1dd03ea21ca213c7250cb10ff655f83fc83bb053c0ee44258df21bc2211cf1908ca3c6a20ec89f1726227220dc1e709f5101643a8bc710e50ffe7b7824d1ee10ff6342875e87f72ddc1e043f9944a28b458184090921)) (q (ReplayFast.packedGroup 6 0xa3e581881f0cda0a3a3aecb0104660dcc2f485ca8eaf1a143018abf0ebd1d4e58085e90db11d3e58186b90da91d265808aa10acd1d163e684668e8702c405a822c8e8308bc38c813c8e7707f40fd86908e7319f43b34737899e130c2a24735960a149c154468d86f61df434647318d6205c416f472b960a138c0f384ea8e530b7c5d685cc8e4b07cc0f886908e4728e414e47198d5e1ab411747178d621242387c16d04591bfe1f280ab079514662a285bf038e146237cc6a90d4e08ba373c58d027902ce1af80b10165058e09581630b791b8e58085e715421b6234cc5770d311b7e5818aa1103e174236ec6a708b11b66580881f0ce910be33e842e8daf08cc1bd88290b811b5658185850b2a206c369c66b04651b464cd899d045d1b3e40a85d28d9b05f40b48afb0f9a03d42bd46c7894a1aaa35fc5f70ee21aee3b48ba90ec9178e40985e28d67266c35946b99412282c11946b7902a178a35ac311016a00da359c8170bc51aae2488b5109311036205840c8d4b00d405a8167006100e617782c8805f00e401784ee8d3f2c1429384ef0d3b07f40fd822c8d372c1428281f109e107060cd81bd837a0704118469987ca0f2a059c08900ea02ca01bc0370d2f05fc01846958c4615f2349c96f16011a46191832504591a3e4b18b008d1b0f8c3bb837a836f20b42e941ab835606dc4fb468b837206bc4fb46899d623a5473c8e808ceb2c044b184d48ce72bf435087cd0b01186657e86af0c5e0b7a201c6cd0d72160215bc4a508060ada30bcefd1e190c0e7788ecd0605185673e8e968c2739f474846119cb239ba13dc27b1c85183e7168e428a8738b4724453f8a8614fa306cd8f1b4918266c78daa8c0f35946bc46059aca35fa17cc2f91aad05ce0b98d328bf3346c699455b82e634b22a0cd1b1a590c0618086191d750c0618086171d510c0618086151d250c0618086131cfd0c0617986111ce10bce162855b1cb50b1613d85411c8909ee13d82c505e60c046fb427b84f638ba162c5f9058a183c6de45f98be618246d345f38bda18146c845ed8bda17e46bd45ed8bda17cc6b345ed85f217b46ac42f985d20be46a142e982e60ba4697417385b205cc68e455d8e0a07342ae45f195fa1abc3f586270f75109e356899d04721a0433284268b6f1fec3ec45b58ff618322d9c7fb0b6d14ee4ca85f08a73290c2da453795ae1e4229acad70c0d0b7656b85b2855f14d416e426184c232a4157853b19810b6613082d90a6e32aa122c2450a71186e30d85388c3f091430f46718c36187a337cf171e4d197678a8f268cb33c5c79246579e2a3c9232acef71e11194e77b8f068ca33b14183464f9d3e3ad2326ce9d1d69192e74f8eb28c933a74759463f9cee3a2a31ece4f1cc918ee7288e648c733944733463785fa38e212fcdb104bd18d66d9825e8c67361c6cd46319b0a366a314cd871b390bfe6af8d708017002c6a742f780163532130c2f704c2321a17bcc8319350b5e7bb82d685cf3ddc7be40ad815a34da161c0ad1a69002e056800b1a710a361618d1e815b18a417382ff05ee02b41468ce68c530b0c69146218586348216bcf7b05ad0ffe7b683fe8a733d7429c461f9eb614e22b4cf590ad118767ab8568848b3ccc122461b9e6209122a3cf2f0a8d14f679685468a633cac29843079da60c1a182ced10609112676784490a7a3b6a224c4491dcd186675286179d1e185673d86139cda184672b855b9c82150613d8e2a85fb37f417e42fb9bf60bea17acdf905e914fe6fa82f284f70c0429f85411be609ec70145418a82384229fc53f1c3d097e6e1825e85b7370416d42cf9b7e0b3a2a1cdbb05890c0630783010a8636e42ad8dc88a87150c6eb460f9b4618266c686059aee17e66b185f39aaa17b669f82f99a560ba60b98d1885b332fc15741738a7605cc17c82e919be32f416c417382e6342a29dcca70a6f320c64b4177982e05da187cc1502ed0b5e18782d70a6e3e1a16bc2d71f1d0c3e187853b0a6e3e1229dc2d71f1909161228f470a763cf2122c2451ea1151e2a38f450a763cea2a3c2451e9d14c62988f430a763ce2298c2451e990c1e183853d1dbd0c1e2248eea860b0c1429e8edc860b11247744303860614f476c430388923b9217ec2fd060609ec70543038a82386217ec53f1c4d0bee17d82fd04f6382217ec5411c2d0bee29f8e2485eb0bd417d827b1c0d0bee2a08e1485eb14fc71142f385e60bd413d8e0485eb150470942f38a7e388212fc25f05e6156c6e842f38a86377a16dc30705b6156c6e742db8a863772167c305059e156c6e642cf8a86376a162c303058a156c6e542c58a863762161c2c305fa02b467182f4858705cc68742af855e0bec17982db19c10abe0b98d0c82ef0b3c2988177058a0abc16185468bd7010457c440f881e267c58145e59e7e133c7a0432d960a14841964149960a149c1964125847205ec0a481248aab3a8475184ed0aa9178e000885d105e203a2f0cafd02e20b522efc2370bca1782037c23700ea01ba2eecafd0fd6153a1f5c3eb12760f12296c0010a59101e11c8407025a04922edc237014a021403744d18096013402984d115fd116611c845888c308dc044806e816708dc059423f847e24b44cb444388c22bfa1f8c3f108850a6614c8afa86cf2c141b3834e84fb001413e42698736) (q (ReplayFast.packedGroup 6 0x158c1eacd7d1b250b6657c8c9505b10d2e1a583d4925719ec51c86eb175e1bba494c6f70cf21bc2493c8dd11c208ba2bec8e10c0215f2426c4a3109915666cc85591aea35f248fcaff04aa2da419f40c1818200c220bc41700711ffe424878304651a8e351856e817b02f42dc41d395f609e42d841cf839e074c58745b9810e16e22c1c0a5014e08b226fc479046228643ff449f91ca3c0a200c08b121d0f7e3e78a230b050f5624f84df0bca0f541ef8400922f18bc316822e922701e433a40fd81f62cd407e490f872e2da41ca490b80a210e247fc8ff160524165008ba713f5240e045839692030124226407980f22be247ccafb095e23e2339c67315f923fe2e88ba10b0923f649c86b911f7000c1d3823091f300fc0c948b18092040a449c93304651ffe00182328f6720c42e9444392f6110a373c12b042b0a0c10a46cf90b21b3a0eac1d515f919ce3f2861883ab1f94339402b83aa00ac354c06b046107d643e811f03ea08ca0eac109010204020e6cd3b1a7a07340ea82308cdf0fbc045839080af064c02b85b08bcb04340878b0e85b321c416c455b8c4e1aa42d486e6884708f411942f985f2179421142f996061794789866f11621eca0bbc8911a522be40bb8c950ab611b444482f88f7317943ff88931cc639d472e87b891e717943d9461b8bca186a328c7ff0ca10c0e44987ff060514c62f2853088931ffc22446219122188229fc7fd0a7d0bd63fe82f485f71ff417d46378ffa18da161c89105850a36448828c82e7223c4488172815b224405642c591221ff444782c484f7223c44887fd04f517b6448888f0bd90bce44788910ffa0bcc73748ef911e22442ad45f3911e22442f98da491d3224444782f885d3224444782e885b3224444782d884c32244447826085ff002c17f46718bca19c2122c5e50489187e2f2861e8a8f17942a3453d8bca14f232ac8930ca9194e4498652860b1ffc18243078ffe3b1c18348e791263bca472c8931de9238e57c80ab079a038a410c8211601237e57c810b0076039a46dc14d0b7915462a88afc91b303d40b88afa8307060c0c2822c91af08cc35c882913f906ae396872f0fca1a140d5822f0e32044c14e48d195f609e40b88192919328ec24740e581ca2c8c07148c3905e20322e2c5c91776171245fc0ab020122ee57d85d5174213a21d4c4cd02fe123a1d0cd8904ae362a189c3a107522c3a186c30d062608b2214cb050a4e10a2459c13b0cda0872458c4c71e4122be447889105d215c423648ad895e05c444fc4911702124a1a6c28301bd0d2e1a5834d161d22764bd895c913701e426a40e195f2038459580e491330d447238e291c61225e72e8e5f06a238a4307488b8ec22ec43af430f8fce1cbc18743fb90a221541174197816e09dc0cb43c386220f3c1fd83c285ef0fd44c1833a8017224417b88971a522254445800a912f0b0c0054895908a3452449ceed081e3bba448ccdb02763372447c17715f11ff63fe8b0091170a3405646258c4a17f42be416f815205bc36a48898ae2345a443cafb006a129c442c139032521e658085e91272142a022c045006600c21ebc3d7079521c665d8111197107660ec89fe9017258c40546d5809a12a601a803083ef2c0c11986d5103607dc43e4267853e099a0edca2709522c0a0aec87703b621d203ec15d0dd501c603e807083b307644fb486f95fa09e40b883b490db05c4434c4a70921219e18d886587c2154a431c6f70cf21bca430c6f70cf20ad23fcc37b0ff11ee67398e871d321ee2427c37b0466206c43e47f78fee21f2401c8a910050d4e1a9823085332bec37b866705322e342ea484d893a2c3a425c6f70465108e789866f0f663c8479184231e163c3a424cd890efe362a234c37b0a4611a2187c5fd0ebd098664a826082ef0c3c0208176908f38c472347159a761c5469e48459a76071469e48439d420eb475148419dfe3c3a3fdc29d0d0a1fea41fcd3b0e1a34f241ecd611ad120ee33c86f1030e1da241bc6790ece061c3784835828608ca27dc50509f52096081806b06ad08fe412876882a305443bc83e3047e2c423c1cd890f06362a10dcea104363a8a412c145027e1712223c139088d20463b2815d0ebd203e231814f09a9203640985d29017208408f41eb85260ed20f4c1e903d608b2404c80315f6129c581881f144e047a403caff0b7e2f0419348058b4616fa401c591145a1e9a330c661045d200669d87051a791ffe76486931d951ff66f788211be1196e32d859a8ff7045c37847b98c9e1a243288ec10ca60c143dc47c78eda1f1a3fcc2330a5620643fbcb8d10f51fc63358a0b0afd1ce63b787388fdf19b457d47e38bce08ba3efc59b045d1f6607a8afa8f8f1dcc58847c59d323aba038c0710b711dd618d87748f87130c24c47c1809e1a923dfcaff06f608cc41385c08f7b161c08e85888f7728941bc47b98cae3bd43d98f030f6f3c4479047b587ce154a3d9c6710a7a0ffc30e82e7086e0b5a3d8c77104651eb66b48d7c8f4f21dc5dd88788f4b16b4221479d8bd2241a3cdc7710bf61d923ccc001045d1e5e26981790b0904f62c5813c8f2319e43b787668f1b06340af8766889f207c08fc875023e21f218bcb01062e0dcc2f4844e8f1305c43c3c4a709091e16580881f154213523bdc5ff0af91dd60be84cd091d) (ReplayFast.packedGroup 6 0x26f4308463f937a18fa225c9bd089505ce509817284f7284c525827a8bdb284c52585ec91df284c47745f39426292c2f942e994260ba2130ca1304c111b6525846c85ff292c17f400b9496002c6af8d7287ff242c1ff4437921610da531c9bd1ce529865258d5c94bf292c6ad4a5d937a39d252dcaff10521b5c5c8832694b316a42a2450f960a13f428984f886ff143c1bf83e28087010c01843c9960a13e45af84f087830f0459d83c88f631dbc3d84a5782721414220443f8aee0efa179c3e5087d0b1652589bd14260b14308894705e505661248d7482af2c04581881f02ae08bc07681290db1055e0ab815909a5295658282a903e20caa529cd951ac2181a127c24f161d182630482ce94a3207c4fb4a4f824e16f24a3ce3d128e38fa485cf6715823da22accd830ab1095e4858afe84a7095c1298230949b07b43194a4b9aa207bc6a94733895e1aaa0f7c1ef0e662bf24e9c40f13a52926582835d0a4e281a501cb05140618ca503cb05140e13ba523c2eb045913ee29384fa928325444a08462927f253c49f846290bf127c788485d90ba217c1174a45960628242c2470f82ea1c3a521c60d0a7d290657f8a391052217c2d58326947720a41934a3387322ccc1cd429b853605c413c80a904dd24162048505088d081e0e48207120928b609d85d09457284c652887105d1289e0ed84928d8f10243634a1586da0efa16cc2d9142731fc05d8c8083bf06ec0ef890494231c2c72544479606129c2234a0d81560f1227dc40906ba13ea503cb7f09d528162048632940707b43998afc8b932c042858bc90b911e26204878893ef2c044b1846293eb180c48d49f3895e124a3f9c17502da0daa3abc7f30ead09ce57e827515fa07b41394423874e24cc21149f1808200fc43d4777859e364c6d446558eee16ea203caf901c2039c4b4889a829b053420342cf8caa0b3a17ec65505f914fe32a853e85b7195416d46358caa18d212fc65504bd0b1632a82c484f7195413d42f38caa0bca211c42304610b8e17182c893df1034252849a8187030c025803093db2bf40f68277111d11d642d8474892b129c24a402d873600b41c849eb863627a6266845693cf2bec01f88d093cb07cc1b2808700dd278e757868913c31584746483d9b2e15642b1883c91eb0dec29585910f4d23c60a788f511e207d2377c5a50ddd258633d87010de123de47b8bcf13b520ee41d8b99106d1c6e69d871b1a791ef62d687eb0a11091e35082470e2d16263de89610b11277e281825091ef23dc47a857e93bb217c2d5854493b723dc47a84d28e8b27dc5e789f883ab1c7457e87e503aa2e743a244df82ba212a1a9cf191e36286c26f40cd9ca6395406683528f871f0c5a684648de71bcc3788053099e0cea2eac5d5171a16224ebc7cb0fa22c42376c5a50df61bb24eac0050465274e4db8484939f12bc0b88484848f12bc57d4105848e0904587407f80fe041212acaff068a2ca412a49cd8f921f742c049cb9ca6136472a49c98cce1dbc37b85ba938b0a943f2838293871a0c2cd49c181160f941c846559b6e0a246da40ad8caa02b44df8d30815b02b46a449bf9a7634f45aa8d28937b39ac1b08e6889bf3c6426f8f1a93772c0c336881f137315fc5e784d2936f236438b8afc91b709d4062817103c11066267848e83c7078c20c88da93632bec020828303351a3e347887c935b0f2c1e883cd161d26a657e87e50d620b7a176c26d05da15124d3c85b02791f0e20a87c2934b05d42c746238c46189c11749a395fe01441f3833a9343070c0df8b0e933f345c2fc8afb1a8a351c4228d290a81115657e80b704f22bf422a83b48feb1fd44c08999957600224c8c81301da174a461c5ad1185239e7558ead0ac23a3430948e595f61bdc334858888bb2bf413b80b708b9230e3f9829c912336241298d8a911f2bf422e8b3904d521463f382de8c672c1428289368c5318cc3148d891b1636045b08d748ffb09dc3c0c1ed04dd194e72988c11ca9194657f86bf06fa0dec346867d0ece27944f083c682a31e040a844498ca21122183c30708910bd61838652859f0b3c17a42c38586352232ac0ad1a951126472865486072394782430188923a9c75f42fd86061ff4447889106010bee17d87fd05fa38ea393c2fb1c6d1c2e17d8e348893112447343059d860c12383cb0104361c2c383855485130a2457c46d78dae2bfa36ac0c91321163e05386d4869b2be42c6858f069a2bea35bc85111851a5639385e70d29178e46785e2862b266c35b4037862a00da363c3110d8d265e2718aa282cf012c0b346a38b1a1a8a26fc47b09bd17162e28b008e531ca457e46b3919e1aca15fc079057d0b4e4108af105a517e631085f88afb1c842be4995960a137427849939d820c124c8c991160514663f2851893231ae433585d0931f19942cd46ef8df61bba208c411082608b22bec5e70af9262e1f383ca817702ec57c497782022c9c08149738ca2194a0b3c0a702ce12a2474c2e911d211b44228d28820b0404594810492e33aac4b6c8e71d7a11224b5c96505bd212e37d884a92cb1cbc396822e92c3062c119495f8aae2bfa4a3ce5316ea395249dcafd0d421f942c0447390b611ca49bcb0509e22de42ec493595fe260c2d685be90af1d945d2876281cb039457c431f863e215c57f492d9aea)))) (q (q (ReplayFast.packedGroup 6 0x19ec4fc432d8a4229541964b198ed22e643c8492d831615fa381c92d153d1c06380870316210a2e5c184f082cb09e40b2828a962f09842a04b159c962c4e73089de87470d741d14ab386d60dda529ca531566364c236800515ad2c3601f83cf01bd2c2e27f85e48747148427741cf875a0e8c0e745ed9c5217b2584c58f160f25845094a5f884e297a57bc0870205298655f88330e89297e359891694bb3a6c7574a3f900e04543d34a17811625da2b9c5770ae5074669d81d11a7917b62a18acf14c6155c71f860e8a7f18b444e41599ac217b452181590a7d26464b189f704b32e542e541cb83960ae2127cd891b16096412746379a7629d469e463590b202e44c8445d95fa07b422e42fb8c6a0bea12fc25f05f50ffe12f863685cf0ffc173463f94ba18fa4f2ca5d1d0d277e52e8e8485870b0c53040ad815a298216dcdaf05b512ae6a38a5e869712ac1a546f3856a1bca311c62315f921464288afc8a9f153c57e492b93be2c12162c2c515f914564cd892a836f231c0db429b8a2a2c120fcc1f9053513ee0f384fa91ef23dc5814445895e076c2538445080927764ee8afe8dab033c36a47f5947e1fd23e9c2890fa5189646986248e3f267438f4905920a2c0a4b0c0a513c907560ea8afc8ab721542ad48bf8e5a267434186dc857b014c15e42c184da0b0244ec9631139141e2f28507161d18062f288be87fb1cbc30087e507f9240608589008fbb1f744b0478b8a921e2c2ceca17049904f62ce813c95eb01d42ed4af389c614142b38b029573141427845f385c20b2229fc5f30a7d2a465488f1895172afc3f28a8a8fdb2ae43f64af186ba2832304cd930c1120761b986b9103a08ca208c505082213c2135cafd04ea07b413548a1915216944504aef831627e23dbc6570f6d2b562368604903b20ac40e85ce95171a1444545af83322c8c2d7499f933e297a531ce5f14c514061bd893489670fbc56a41cf839e08c2015c08b1516014c57f8391005609b411e837b064d0946259850104a10a2e14f826e84a30f44145825090a31c74311c62310a12bb640c88a310f52bae35f873904652ba65608a06859f155c1674a07960a0d74503460d811a0e5a297c23d019911ee306853e88f33c6478d845308f611e42974ae786f628ea572caad07c51b4e369851695c72c140fc8a0695c3022c15380fc95bf037406580d111ad28361f28a0c8a9f1f9c2a7498f86063c42138c27104dd183655b860c8e3f1c7c4c742d595fa02dc16a4a5394a609246c94ac787ca2b1a526ca4d160929be582852114dd2b762bb82f295b736b416d4423875a108a56ccd4514bd2b5e41f87fe95ab0d945634ad181020eb41c946258bce1892567ce5d14c52b2e3bf87688bbf17d42ef4ac98a8211b24edc1f103e608b2432c35d10c91d46020803f10e91c86581881f12c61e14550875113b627da312c7210c492b1e043839095232a4478d4ac58cfa282c335876f0b752b0e2bb85b8957b11b46b54ab788da181a55ac8370a55194e7298e550ca622f45884ab394a6364c23683a1039915a67508ea31086108a21bc569086d2ac67198e46884724e42114aaf9cba298c740408f811e02440cc4897912e298a554c6b913f92a9e57f82e506920d0a3dcca73000a1ffa11dcd3b1a7a073411d8a74859f3a346c0883d1b5a0b6c3858d7d1b2618ec7258da91cc20b3c52e8e310c7e391c3dc4a539ad6294a551c2cf1ad636a4529cd75125a35f452944f387360e5c17284f2953f36a41674a9985d60e42549c2eb0591277e28984ff09d50a1614289de896b2c0c2828139096a104422048f3960612d452b40bf817e021c07d47b78f6e23ca548c47908f608c2133cafd018a099a547cb05082218ca3dfcaff06e61efc119837b178220642e748618fca21821e1c0ab0785105e1b18416931f1a0c4c740a7810225da01bc04b014e00da283c29701fd0dfe283837e951b06b415c4a13942608b2545c08b01f9269e544861283c302a413b81e08d2b16744d34611953e2a6458845ff845e17fc34a42c58fd615445d9854a84f709ec162861106a30d447144a5794ae2c0a2ecc3d104a1145628a84ff0bb108fe3b8823e9513183c30841bb839206ec2314a879246171250cc82b14311fb63f68008950b0d741e786fe950719fc2cd456b856208cc2d0856a943328644fc4a81818a0bca1a7c35d069d29fe40f850a94fb1794075445b9752116a53dcb0304661ae40b08516911334a444448ef858e13ba444c8ef111106de40b81b694f3210c1188a719d420e9c7514a4f83e229c241ac8370a66076441a875e911311b444488e8912f38fc57f8e331c8e225a22dc0cb01a2116a240c48112b923ee7508ea3108623ec10d41418282293a522cb03103a2912495c817105e174a382c705125529de40b84d494eb1c14386823283c704ac0f14a739b12094c6c5445b8d72280422d88290cfa08ca538c12b0b7929be1ae82a894db19f422d4a5b847608ca03ec18700f9010e52d8232806700cc0214a6b84f61842534caff064e2e442e04a67943208ca532c7fb046507ae57e827103d5292e08e86ea94270cac296461d8c3a10da4dec4fd0a022c3a485c35d10cd23a65258a1311d10bf64de8a1314960bf217cc90b05f11ee64de890b0f7105de5098a4b02ed22be5258a13115d23ce48588f28c23) (ReplayFast.packedGroup 6 0xf6c1e245d98b5a13d431145bf9ac235d425587ad14a5163e14188848a2b0f9405583c483b327fc0ec878d046514360158b0488170c8c2058490848f0c4412344f78a1a1762279c67f122d0b5619182d480572bec0158b030812129c52b43d7879a0f5a235c70d0dd5105e1bd8416829b07ec0a6446189c60f220b1c7e50e3a235a015c02b02c6121c210841f15b90666348874308c1058e0cc802b15f20d740b18afb050605a423f872501062584348416387ca154a041cafb0106058a16acafd058e0b520ccc02b0332121c210841f15b9115657f89890f490906550824085371b541bd419995f20664015835d05360c8c1ae83250d3d0a6e1f28552843b1c3c248421784da20cc4e0419980562be4537835d103e06641f2855315e21c944b78b1d101d06661ae886715fe133c57d829b1672085c28a87e505061a1440f819908aa16ac2d289650dae2bc4055896112de0bcc3928691163a08e4095856711362c940918acb043911563f28aff0e4616fc357837b12ca01f42998ac105510666267886715fe085c57d828307ea154c245847f0332223459041998fca2bfc3428afb0e461bac38c82370d2204ac0cc870515ce29d214dc35d10ce2bfc14d8217084e145459285e7062b1d24578429b95fa05c405b82d503fe080434882f2848317a45434217863e0f942a94133901e07d4231402b80562be4099848703fa2bea107c9830fce1afc0b241fd92c2059c26e41bf8c5611aa032c0650d3d059657f837b0dae168c1be413392c62be4015835d0552144c07241059d560c12072c35d15f60a0c2668aff099612fc0b483e512c2039423f810481cb02ac57d828302d212444d68445052e06fc08682b91362083c07241058d22293c041c12b034e066202dc0a902c901161888732806719f4341837b0bbe08ba015c4cf15f62be40198045154204cc0158b73008a2bec57c80331542258c40f89910dc61e143a9807901060d7403c805b0a5a05d40b68743045a07f4230402b95fe297c57f831510a6109c37187530e3208bc59386950b560414293835d0f7a142415280ab07ca00aa0e7c0ab131504ce57e817108a9041657f837b148208ca041c9a5010607f426e40838842107c4d285830b71016e5508963103e1e7402d866508e5016e242878703b623da022c03315f2041402d8afb15f20a0c01981e7103e0414293835d0e56244c09983e116e61324293835d0e5602cc0f3892b08521cd45288503083e1084244847d09ba073c3a18083008a08c41d384f280b72bfc429881f0a4e0d74395891301662bec59c81e70506258c267892b08521cd44078503083e1084243848908fa13743a180350952037c0ca840700a60f341d8809100b61c14587837b013224d401541e38e4e392a0e7cafb121e01ac1d68231039e00ec0ca410583c6133c10b8afb15f20414019421794c22bfa0c4cead060904165b989a504560f9c5b989a50156132425e81e70506207c14d81050fe62bd42c78995135a244c5858241052a0622082c1e7103e12143c381db095a041448984e3163a13dc10b836a820b079c14d85e50506176c2718a510db223dc09d821d11c60412115c1e7084213741b58af4831308740c482b8842f04ac527822b042d176e0f386e706d60f22297c52f1395163e5b984e3163a2654244858e898307f42ed441b8512237a20bc5a5064d078e2618aff098212ec5c0803315f2258c40f8afb0506079c0f18b2b12260d74059841b0d22105c3a1822d02ea2c2c07248d78cf21dbc58c479d890a1e1c0ed84af0fe207d22dcc42109ba108e19585b884bb248c3ce403395f2133c57d8b35167200cc20f8421090e122423e874304ba12242438aff15f6108420f899880672cd457d8af916721f943428963103e133c0198175169a05b424587f3136e0aa43fd86f115821d1413682c90e8608b40f9806f163a023440781bb084500ce57d8af9166a00ca12ec40f062a284c3f2868515f60a0c11a80350062259412e85b100a61f7c38286eb0c5a177c38688d69427258426e44238ec2061c1194033899e2cec59c87e50d0a258c40f80ab1426298418a835d07ca258458f82a916421cbc560826d0ebe023409183990cea172c595872503e2124454282c9045a076c08f80330845284e59d8963103e2bfc25e84c916e612140ed84ad0ea202ac141835d14260aa40f88513165617942034b3b96721f94342831f10b62164429847515fe0d741548a9315821d7c1ae86ff133225842c7823903e22654117812315e52ce657e817108b92cde213822e96131f9435785a705391f7e38c87de9333163c4b0822c930b2b4c4c2899894272584509817516112cd65c08a6e9617140c58540e581ce039402083b7088a1242599cb990ed1269e71489a706012cc636886cf045d2c7e38c8b1e82f3076c25784a70b0a134c0bc81f4965f076c43a4b2d8d0a1fec37887010465078e0b681e29207149c4814273845e1b4433284d284d72bf40b88273167209aa595c4e3126d2ca6163827904dd2c9e57f883312f6109c5934b258e322c941174b2793ba08ba592c5ab15ef1f9414e40a5814a2bda591c8170f65166e32f859a96430aa456086850e892c7e154873515821f9414e86850ff616ac368896510692c7627184f085cf1a140ec42d785ce0b5a530c68514c1116e22d8ade9637)) (q (ReplayFast.packedGroup 6 0xdd6055897686db18b42be434b82d21252194c62b0651096618b837304b10ca638e87e70d9900de19885fe80670c6c019803715f101760bf8486806f25841f7840900a2133402e80370a19017643289631042133424c852d03b6017417b418d8e261522019c35d0065024e794853c80c7230458840338636018c0198af9006e258426e406395f22084019840f16062894148842100c6014426682a10b06258c46a83ef12c2063411686cf046a05fc01888bf12ca17ac48b822f0bbe1014049887281fb11dc27440339606208457c82a100660c7c18587a5144a1ad445f88b880672be401982a105522c0c02884cd0a2614741f7896106da00dc194805d07160dd411680fd02f60a5c1a5849a868f1d845da876286530fbc02884cd068e0ca424c436d899a176c41089630a5a017417bc33b068e214c455887c85a707cc037407780ee039a157c62f0c5a2cc2150c31b0f6900ce0198af885232c0c3348a0b0b31024e26c891e809f07bc0f6857a806700cc18d886480671f9c02780330812018c210874306360d741f082d3055e12e41e583cd07a2208446a8b03144a258c26688bf012600cc2048b031042013c20788d5063628944b184cd1292202c43a887d0b1a014417b40938126255c43a858d0bd601440c68b31046e1a5c26e418d84da1e7419d4093960628944b1862b099a238c4ae817d03da09dc1378853092624ac14882a109b612dc0288093123d013e019842100c61d0c18d83cf009e0dac1f083ca82bf057c0c68760806718ac410803312a620d458188bf11be0c6c5424033863618ac41084cd006618cc41a81f312ae250c29684990d8e01740ed836d10f900ce18d84cd160622fc019831b150900ce51287750c5600cc4a4894b0cb61ad2019c96306ba1cd43f382a9158218ac41088e312ae1ad443a887d075207bc0f881f30b1a08b4000822f0bfa177c187805110221364019891e91c71ca423a895c91bf289445c48d78a3a2c3a46acb03144a22fc45ccbc911a603b42398340906b18cc526865a873f079c293839e85ef260c58188bf144a18ac17b891f04da22e43678b3112ca177c35c82330cd216623fec16913e51e960f881f30af11ad64b18821126e18cc2718b0313ee1b64099866911ed1a6655082728cb707bc3f3872887ab35a41acc3d5153d0b562578358815302a416a407f821201fa2edca29093109fe13f84068a9b19dc32d452d899a0ea4243848e887f0f9c21f450d859a27bc243c17b0459013e02786b488ff0f841e5436d80a20f9c4d188ab068d0b560be829f0ff90b3e6c982da841f28045d489fc83fb1c2c58a40e58fb61d9a02ccb05005607f41078af900b207f4582802b17920db423e82a90a260392107caf908fe0db41f2855283fb2c1402c8af9041e121c0fe8afa841f2d442488af90e4a2d4457d82830106258434841a9933a1a0c4ff413795fe214c38e820e81ff06a407f411395f2325451540bf864a0b5204cce610c7d023e40f8a5680f738f457f8d751c520b3a02ccafb160a026402c85db0a9a14340478b0506da1cb409b807b15fe2dcc1f3855315f1026658184a70812295a03dcb05147a2c9400081af1642121c41a40598bb628f42a687e50f4a0a740298afb011e1434582836d0e5a04dc0f788cf179203b45928b0901de044c57f84c9097a2dcc04c8b03111e0164244841f0842266457c405995fe026458183ef12562c142788b210a5a140c1368343090a05b438786990aee021c05f807b02060164587488f83b612bc442c81f10e91e96047854d0a1a2c141b6872d026e07bc2ed8a3d0d0a1abc38c80ed00021a2c56084ef090e108456e454d811e07bc57d8afd02e209d4447426b903e21fa047cafb011e2c0c2538b050812295a047c50d04d61f94582836d011e1a142a681310ebe2b044428b048a9b14342ed826b0a9a2c141b6808f0f4a2c141b6886715f11e9651e87e5160a0a7457f85ab0da21e9456088858552121c20f883588422b722a6c08f04d6143458285db15f61534582836d0fca1a1441a81310ebe2b041548487083e108456e4835960a0db451e8719000206bc590848708422b722a6cb03094e102452b441788121e1a108c41715fd023e108808f0bb628f4135850d11a6233c46a8afb164a20d438c840f0912270c09d854d15f120d65828b1f11e5084657f808f0bb628f413587e50a1a234c467871911062bec46a86850fca234c46787190ff62c140f689cf081e20d456084eb110a04ec10887df046a02f426e488595f612bc4f38af88a9b2bec14188f8811f023c286826b0bb615345b98a3d0fca234c4678719053a1a143fd8b051792235457d81710f122c0c40f8885081e1b44242811301de2cba442c83515820aa420f842113322be22a6c7e511a6233c38c888281332c1420487870c6614b40f9870e811f176c28688d304d6233c38c87e5110628f446988cf0e322bfc3f2829d0b561a143fd8b0511aa2bec0b8827503da24ac047840f0da22212047c8350fbe2b0409d82a9011e0f94062854d090e026414989ad15f122165268b02910725544a982de84d72c141358afa8f4b1a143fd81d98ebe07643b345b58b8e16d4476479d90a6220c43e478d95fe38f42ab8a8883b3050c0ec46e7973a160234ac3cf0781188e1888a848bb71434582836d0a422e0415443db879a) (q (ReplayFast.packedGroup 6 0x1e4091897f051222ec4b4885312b922ee57c88bb01c526e64dc8b0295272bf43f58466950f2c1434e834e88c72c04462846294cb36046cb49c98cf22722530c965028524c6581864304e515f6350857c8ffb1c6c498434587c20d12185c4cd06161ff221ec43d1609296e58284ef0d0a273a4fec5a313f9294e26784cd13f220ac38c8a6494a304642e04a4d863611923b5c2330f6217ec3b5467795662c122cdc6770b3528662648a1881d708bc23980ea9433147c16845858b0a2e8c2cc45f3899e125a1c2ca1904650b2e16585f2831b0e140c642e385960b8a520c4cf11d91f6647687d9091d28f6336858686873c4432c834292d71f944b5443d8a4210f20a1c76702861d7a3b0c76911be1d8251ac58d050d13a606580c715f6212c2c884e88b43168437d83709437286c58d4a2b80a60134221491b8bf6248c48d404395fe1afc39c8469008528a62bc848e943b2afc41989f892631c5452d81cc832f07b40cb425584aa2bfa1bbc1ef06ed23fe55087731262287412648878b0a23fc0ed888715f50ed615287e50769284e0ed84cf092d222e560868511151e6e3cd837a924f076c24240eb924e0f72023c04701d5059e192816693df27bc1794a0189c613e222fc31f08bd1d8e0ed876293ff27bc58249fd91520df24fbc42106d527ce20786aa93df10541918325058e0e8a402caff115220124f3c26d078d275e4b188848f870c6c3e142d580620b5457d480d87f62032145cb05051613aa4e8cb05081229324e7cac10a421d122c3cafb0df2161a3c0c2750f0127363f2846687530c841d4408f9042023a4e1c03115f523a6582841514dd235e28988d690170b6440548af915e23a457d49bb95722c124dbc9d913a20f1a4d2c37b06f9268e1fd847311d7219c57f444388862bfa161c2c31a7602b41468d171a2a2d4c69e48cb86c223aa15dcaf900820aea3bac3cf0ee916562ca8b0081fb03f457d404980922bfa2f5c3090bd5196e184865a84b30964580427384e62c0a29fc8cb0a7d1c863908b008187017406144b7896e2c12208c411160908460648210865b0cb458248c190a60c7c1df46cd92f62302111c2230d990f764cd83dc868b0d1457f4215918a08521cfc39f16090b5618582d48fe31fc458143a387462c12120c24116011fb651b87ec93232944580454b8a962bf23e0cb330ecd03ee15280fa8b27164c580431d863a1f020f2c1e515e9261619089a48c6b027c31a43eb87a60faa12dc25b1d41252600e80190399037e02080de91f32644580469f864a0c8c1dd8b050d3e13740598af891e7273457e48ed891e2d3424c48e383de138c2784525958214922ddc6690b75237e0f78ac109dd222654a8a9b1621202e444880a91ab23540b4831f099a123a46ac85315fd23061fa80ab0789096e12d8ea2917b05a457d483995fe0c6c45e45b38b6620e245ec4cd1345152e2a58bb305bd163e57d82830272163c5a481909177044432348b9894a102435548ab8fce28d44c2489d960a0d7457147c78f8e1c7435d488782d2124a432c01700220cac2938390907b076c248483582e21ac457e4815936e1242280caff10a61402405cd2915f634542b88ac887bb20543d9439584da20cc1ca433f94721d12170c3a1039909564bd83dc8093095419f8049009a08c4170822c8fc700c457f47b58b0608b402580ea852315e414847a5889e08ca1a5c4cd0695177657e87190bb919be293866e8f1b214c47a47799ad2360c41e453d947229821a1cf210a7a0d0a205c169094e102a14ccafb0d420a622e2c13f028a17123bac96f02651d8e2628415092d1c4e0b484bf0dcf128424946e38cca1f8a367c31f10f5029e08480a68b5f16bc57d40ff835a03fa019c0750065030e116869101851b363bc868c8c3f38a43c643438c3e187416b433d95fe0cf45b983428c872c0446986e287a70f4c57c41cd839a15c457d40fb811a190c07d46b5872e0fd42a2458f8b1e2bea34bcafb0506221a0accc9515f2329443881588cc707bc0f6893a89ef07bc0f6872883c3060c0f044a38b2222ea018c31b0061121e2438b02850f2894442403180622c1210ac8531139018e45e806282f7128c14384f6806704e410a403195f200c4266845700621024019817f02f62c1a19dc33f00d20cea21fc36b087d00c60188b0486932be41418b0c868b0d241a2403180622be2296c44b0c9102c626e8734806300c4058841f0842196a058c03100660f841ae83cf07962a4c058852c8cb70f841ae838a89a72c0c331899d09a517fe51889d68bb7004c00b85da8bd70f3c1b581ce806300c457c45db884214b2148c9a5045900c6582865b081e0f842ff89631606289440f841f0bb60a4402889610062017426e895910a6030c12b85eb10e6136445f84750bbe11ca32dcb0500660d7454989610a590bde02882f68bff21945824517960619a45058516806310245818421083e221457c85eb12c2160c26e805d0061176e581881f11a90d1617283448b2b22e40994593918a2a544908a5087ef147c1fb82d08afb212c37a450d93362c8a25cc6fb0b2503f649080fc896f276c55c449583b61262243caa1090d10ae58186b90b2a29142154487960628944dd403380662c1207ec91d06e6164407e442d8b1a10b21a0c85b068111de0be86e70d990e2e3a183cf0795) (ReplayFast.packedGroup 6 0x2b46b64621815a35ba303c0ad0015181645786048bf322bc3034499915e35aa16cc2d90bf111de16c862084c309842fc426983b6133c24c4229944a189a112ca3304d106060c0847684430894110822907c6214c3fb42178a4e085a323c72f0e5a2c9205cc0b9101914fe4b58afc87e7214c29f42ad87e60ab22a7c54f16010d3e1a78b04896720c425943df953a0f7a31dc35d160918e65028b048c6f149c4454211818e08420bbc4cf02ed0b3600882cc8b3726742cd450d918e1432313c66d0d72207c55089c687bb216446e83dc8c1f2bec3e68a3c8c070f9457042038c52080a12fcadb04bd080e101825e8bbb098431045d99aea158c53245d5994a21c40b945cf806222f22e6c5d515f5038e34980e28b7f28e437745a795fe0f8c5888a2f0b81161e35086b10f0e2bea2c2ca390dda0ac41194033802a00344ed803285a326c422285ae855b0ab428e82d0852f0a5c156884c8afb25bc4b18af115f1020e04184968aef1854473456f94722c92220c0730881157635584990e2e133c3fd454f954229fa2a0c0cb018e1f94342857c8a0316045ce857a89eb129c0b48496836f23bc58241b5933606dc0da86b689cf29442a244b58e3a1f9c35f449b8f2e04ca24acaff115228fa245c2370d2111be582835d09f111b63588496867f1a1419f4465802e003c0098b0509ba2a1a21ccacf14c6251c30742cd96060054166440d960607cc4ed82cd859a12d21fdcabf13e90fc640d85cf12662c021dfcaff06f60df451c85a50dad039611180e507c50ea60b489e8873f0c4424d439b802a004c5614391881a1e1a1c3cb030cca1b7a1b7cb03144a145a1adc6ed174a1bba04fcafb013e026c512858d0b0d0d0e18888ac86730f9408043219d4224bc75143199c7e2bfc016863d06a21c2a189c49f06850bbe282839e85db12f437342c996020b240154197832e2bf2164c82109a90a4e1f2835b077d01a657f883906360f9c0288069087109c616385e084d30e64134808d15821d7a12acd290ae22ae2101c77915b5064e5818057032623f4516417780a60ce41e340f9852609c2040c80b0c0d019e581849511da1fbc4dc403b807a1a7201bcaff106628e44ee402d8c7218ec4a38e4a804b00946528261133e345c4708afb005a2114089846c805b00946528261133e238457c887102ed009616c899f04061fac2bb8af9004a2bec0f781e703e600ec0f7803705b2267c47081e703da367c54f81f304061fac2bb8af9004a1d5c57d829105d60d8c2bc83ef0d0a345c2fc8a4111da133425e84c91a52150423685bf1a7634f441f81d10d7e1574040802d053a1904445403b95fe28e4036862b04aa17f407c804f00ce05a401d835d036509560f781e70d0a1fac3af8ac106ba0aa20d9c7470552054e560853281f32bfc2d68a390d5a03e438c403b83da367c54f81e71aea2bfc4c18d611ad235f46c9803b003a0e6c429880480db02ac34882f280772bec1418a73007601b20a3c5770752015400a89da81f32bfc4c1882f10ba1512040c0810af22614148832b01f20bac560839903b20c4c25689d281f308b41958a9880cf28e44614055899a28a201ec3ef01160bac4324037806e009457d80f911d900e616c8540806f015401b8ca504c2267c47081b315f221c40bb403780ce2bfc02a8afb02d216b40b88afd0fd600942458b4d102a133c3de8d2902ea00f468b81ef15f20b644cf854111c2276c2368001129220fc1cd85d9006e260c267836b0072220c4ab89430e6e0bb441382c910421d7201bc36b006e00e2033c02515f6130c1c8405585b2267c47084e700aa329457c887102ed01561c3899f0406238468b84e71a521504236883f12920e6c02a802500ce0c64232406780ce0c8c19289da80cf2bfc4c185ad0c561f9469d8d3d0e122bec40081ed00ce2b4c5668491094e2c0c4298501126a17dc0a383e30c8e2a5c0a983211601019e31587e503de2be405585cd1a7a153c36d8aff130616b4429854504da019c12a877b0bb9019e2908aff130616b441f89350a8a071c31b87b10bee03dc3b4403787820f4c41f88010aa602ac1f3836f006d00e61b4852105de00e41f2802d00ce07321c3c0f905e602ac57c436f877e0fd431386030fca169c3238aff0d5e026c04e83c707f615bc4138807070e21ac3d8814702a6142c1b78a00806f2bfc2d683f1078e20b42378037160111be35684f48643207c2e4431986320c844ed4223914e2294111846f0d1915de007801713b5139e0128afb098a0e42270cac105510e4647680f986460c944ed40f786ba270202ac055004a2bec4ed84cf064623b202ac4cf004a2bec476800f001a1a42026cb03103628242c240259592009400880550aed009627384e115922b2c37a802515ba2bec0ba84a915f1009602980f901ee00940268a2b15fe0e4451c89e695bb2b2400680550d211bd65648011001a0154348857705e507160e286f49597345c6528261133e238457c8871192a22ba564c41f13b512ce136882f09662bfa1cdcd6103da079c6b48d9f1aea35f454f87b91b25080e0f68afc83831a442a9406d95f636241d082030381019e033806d07350096012804d07e22bfa55ccd3115b12ace0aa850a95472b6c0f68d9e8b0b161458148e183da079c6cf8aa29177133c3ec421786ba085a3bdc8e10ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b84562453184c62c0435986430a610b7635984b50b52189435c822f0da20e1a15dc2630db614f2122c547048a061416b42639602207c5508af915fe133401885cf15f6242c4b1830b0c860aec2078409083e108413186b90636221a131c90b0e3a207c550876902961aec2c182628577207c57f84cd0b9e00c457d896306162a8449386e701de0aec368859705ba0af425a84170e9d0c2e08c81150d9e0c2c43946cf86161b3c513446392c6118a373c03115f6173c16a88d5124e275a372c71d0bf61dc437245d78f921f6c3b685d68db710541d143159602179c3218314873f05a41cf4699864a1a9234bcac102851a262e789ea8cef172c4e1465389ba1a4435245ed960626741c345cb882e2c122d0c143046510e621c8e808af734c43bd4543957e1ce20adc15b15dd049609581248a6316ac59b4359962e0d6228dc7710bea1aea21bcb05082a19da219c31b0d7d103656786e686a72c0c40f86988697078c2bb42f19c620bc218ccb03081a26ea182cabd15a90be64ed8a8e85e31b6c2e542ef894e2c14204802900be295a15bc40910d10a261ae8b0484eb10241a54185886e3ca4298417f91da103c443410985de2c1203bcafb045a1c3c34b40298e162c12013c409082a2aa45814023960206140ba8afb02fe34a415b8b03160a2bf401187e502b218ac27b82f0804706146cf817515f605fc68a828d04aa18843db8adb1a52002c31482fb01ea0adc01c851b005a38cc36d827516062c1428284091df62bf4013802300520be4144807715f213ec54282f11c5217b40f787e50d0a150c3738e79060a3d542378a6f1d022bfc71f8ac11e163a6c0a18f290c9e14bc1a98a8902110c1634287e50f961f444b1885314720e943fa88610dda0ad43fc86c102862b9443b42f9856e2c14581817515f6198c178c505081224da15bcb051606061457e817f02ea009c01180f5173a0adc4298b0112c6102457e8afb05e2202c18242f18fca1a144308585056a0dec40c884d074a1b0443f42b796062bf42048011001e003415b87e50a0a18cc40581ef0d0a050c560846e856f2bf43f28e791b3e2bec68a828d04aa18843db8adb1a52002c31482fb0632112c71f8aff16063bec5808af915fa3d545ce8ad3159a102415b8b011cf22c0c4058b030a0a15846cf8afb1a2a0a3412a86210f6e2b6c694800b0c520bec18c844b1c7e2bfc77d8af915fa3d547948b9d08121d5c6528b170a36078c2bb864b02b2225c7408e9b140615ec14480770a5e0d4c1788f0b02122a2432d8e28856f3a3417c8d610c66202c02782890f9600e428d81e30aee3a643278653019216843fd89cb02b228c403b8897086615541a98689056d194e6ba85711a5200e455b81ef1df6114c3298555043628c415846539d5e0bd442e88490ca62ab43be853290930ac44248a311486155415b485d939608cc00282b71486362453982050216039a182c40915fa1f9434285051406050c560846e856f225c74082b685f3075457d42b79c7e2bfc7948efb16063a547558305093e0be415b89a71dfd2136282804f126d1ede3bc81d51ac11d5e3ab81ef126d15de58988990ddd146e2b88abd0ae2367c0ea851a849309243bb451b9ac21ef2288c8c5062d056657d85711b3e34540ea81588947146c2888b0e86272bec51288e51096128c11941098c2a15dc758830505ea0c4a03bcaf9021201da15bcf29056e1eda219ce331c7e225c7238e810dce3a6c32782f51d5e3ac41c8c5611d1a3a52162cafd0c560b120b6c013001e05b41c840e395f210cc07380e300822212178caff09860bc241cc5d91ac21de235fc4cd11d9176e18d85da8ba338c435f4263854a1f9413145819606266c2e8441b8836160214cc29915f520d6350886085331f3414c48319c66150a416c4a714ad209e41e89b88aef15dc580431d80620c7457d480d8812203207ac0f5106a2bea34ac3110d29206e43881730ef62b6c1678aa31b3e35f402d8d1509310e7e257839e819b03344af4275813209d431f47fd85b2095468b47099a521c223f5c7fd156d172e58986ef04eb251c723426f87ce2402103c17104ea09ba0efc20703be172a2b5c7eb0d4215aa3dbcf0b0f6d0e5e293835d072d1d965828527113909362a4824c8dcb1d943728346901b1a44436480b960a079c31c40478216011a403cb0101da135a255c9f91436299a094c12902461c4216cc2d915b212ac4df80388c132adc304480189c613aa3f7ca43039a2ada3decad50eee1a343cbc2490e4d1dee56c889504c10d1655b88950bf10c2657f830906891ca63948afa8137026c57f885d14b11da62f481450afa153a307cafb144a183a3afc40f14dd0bc617883ef09c915e607789d689cb2bfc2bc84e504591d7632387108b9303144f78b0482ab00e455b414b829605542e4460f8b1a183a39bc81f12c621f2393cd75156d1c463f2875e843b12bc10e4451907a1144513465594161c4432a4507879a141a1accabd06b11c2e4ed863884c3098456c84ab137e2c5a384c5dd1a6212ac12a8d17162d080e17f820284bf181c31086290bb2097a37ac4c314a505ce2ee81728ddf398c4ef46e79cc6279231fce630c7d00b6393802c8db71c9c72646d78e1600b235fc70b1c990b6e6ca82da8d1b365454f42c3858635b2313c2c31add002e161800a815b) (ReplayFast.packedGroup 6 0x2c0202bcb0115f2012c02b8b0500622bfc243840900f60d7431c81f30d3601b203dc55b0fce1c743e6850112c6189442986a7045e0a2440987f71152228c2708aea80af015c58040698fd6290a02bc04b160a2be4243805701560bcc19183250051015e02587cd0e3a121c57c8b0508120d7428783e5015605ec31c82a900ae0824392820b0a3a060435582a5093a29f44d685e503420ae202bcb0508120d7428783e5015605ec31c82a904121c94105851d08ae1aac37f84bf079a141c4d685e5052e2a32028cb050e762922025c8e9009500263f4800880972c0457c804b0c462c12025caf900ae012c582835d00a21194059869080a30f942a9404b95f22c1402b835d00960c7c1f2855280972be4582805706ba01ec0258af9160a015c485835d00a22bec0b483250afa2c14044806909b902263f3871d096a2bfc581881f05522b0439c846910fa21ec5118a1f1426010c0b28a690236162c08e898d12f220bc2eb87c7086a17f418a407b87ca154a02bc0511606207c550804b15f605a44b1805700f62bfc4c188530112026c34f80568137035c20786d50136029206bc289160a149c154409b92c6207c5508953101d02264b1807b15fe214c0258983051201445818057103e2a8457d8169160a2be434f809b081e1b5405280d7099e11f404486a5006a06b40ca4089883e2bfc429852712c62c0c40f8aa109ba1a74044824510f20aea06bcb030d66258c4c1862b10a62574469869f103e2a845138885137209cc33280f310a1026e5818aff0d66258c4c1862b10a62574469869f160a207c5508169107a23244dc82730cca085c04d40a5809a133c0b2407b80a22c0c40f8aa115f605a4266807b063e216442d8a27126101ee582805712c6014457d8af907c21334581881f154205a418e831b0866013426e887901120e5a02bc0511606207c550804b15f605a425a87e70c4a015c025862500a22c0c40f8aa115f605a4266807b063e216442d8a2704e501ee266804b096a258c0288afb02d20c6c026405795fe260c42988ab014a2b3402b807b0be6103c36a837b04520df2052caff1156214c4c187e70e3a12d4581811904ba0df4328829a80f72bfc455885313061f9c38e8b03103e2a8409b88050daa0b74328406992c22c1202bc71d12c62c0c40f8aa103b6223c39b87f1089e07dc11986d1116e22d407985010f922c4455688fe809b2c0c40f8aa1144e01343f887a480a32bec2538b050812102c35583250051012e580856315f203fc58184c71df23ca46cf8d17051a181c65282610c4218a458286231c520ffc1f280ab06ba2bec0b388711e163d540258af901fe2c0c5508b05103e1c74028831f06361a7c02b8aff0c5a18bc4a686b304521b44117837d0daa0e1c38f868306f626dc096405795f203fc5818aa1160a207c2be871d01560c7c18d83b715fe1acc32182290fca109c38c8741045e220c44d834c80a32c0c5508af90c46207c2be80ab07ca029c1ae8afb02ce05a437f871307a20f34028806903b620f426e808712ee042c08680d701aa235c02b86a880d32c0c35988531542207c38e87f1126204cc4a9867280a30d7437f80ab07ca029c57d816915fe01a426684330bb601440de8a270ca626e4052813b01ae03540cd404b9d6e219c28a85530646325424c807b142e012c34e80d30b7104b63d0814281ff0f940558b0506ba2bec0b48409094e094415b84f50a1e12fc26585e512ee03fc04385af025a1a421efc8a310460c9a1cfcb031542291435c86d2869f0d3c57f43958cfa195218ac5ed045d051e38a871b028d019627683210629012e582835d0a4e180c07b83e5009601942a9436781160f942b9434f86f628ec11943158e021c1a12fce3d15fe078c12f430b86ba2c1215dcaff072a1ad2131c55714d503466c5877f1b110336010801f0199031e06380c91395006e06880dd1395006600c801b0199097e2ab8b1284bb016c582422980b62c12026c48f144e115c207804c828f27540e6405b95f2016c0a380ab0e4a0bca0a3c22904ba016c57c822902d226140a3425d95f600c45804147828e107c4ed40fb8a8603ec078422996022bfc57c86b30b56109c0768315045d04664b383de822b046408a887282ff131420a839e80b72be40298b0100b605fc1148aff0b46180c57c417f80b62be4029817f12162bfc2d686028453133401885cf15f6242c40f8963061505fe02d8b01154205fc359864304522be4122805a84532bec30784870da2102411483670ea50916293805306ba1a6427780b309b905fe02d8b0100a62bfc1228aff1602258c40f8aa1118a097435c817e848b097c57c803115f6258c40f8aa10a4e13341a7835d08ca0c6c122425f80622bec2e785ca82ff00c457d85cf099a105c18d817e848b103c329888701121ae443c890e80b72c0440f8af904c6016c08c81150afa18ec055862307ca151a02dcb010b2e2be415d8531121638f436d8eb71d1a098c2ab85631aea2c047858c9508ee211473c805b0b5a098a02dcca50baa21c4311805b15b238a46cf862104be176431e881b089628445898e990c9e091420486328b2f2bec24384090c65151e460887a848b38a471e8e8d098e3be424389731a2e195c24c87031c62391c5678e8113c63a544c9849f1e223c841228f1d1e1e3bfc4b68eab0436)) (q (ReplayFast.packedGroup 6 0x1a650589c880373a8475184ed0642155449c893314622cb200cc0cd0036006403442939e3a0ce414943af901e10aa137c96504de08ba1d4c6b9109616ea1b6c68506d90e864c9839f90be0cc21cbc82f0add0e560a082308673131c77d4229858608a2182c3390c4d092618282490e4e1a3200cc0cd003229ca1c3c97d0fd900de57f897b006d0db63b887b1105212aa1a6ce3d15fe2ac41a64367906210e218ec27b13c20c721adc91d165907160e286e8869b155c206434b8aae06d21a2c841012507464b281d086731c242ee857a81273c8c04943319e42024a194cf011e1d0886794822084bb3ca430d40998132097218ec63f04b90c66225825c862b026432442fb8c7e192216ec0990c9509ee31f864a8237046c2ac41b5959e3a0a06fc0df15f1056e13d815a831b0d740c6408185ba2c12009c34501010036009800c801f003c0da429f85f60a7a181c203053d08064628a1483af2c045508a7683a30c0c11741019a7634f40e881d681a7034c08041ff840207fc406430d80fa08ca185cabf0286133c26687fb10761ae437a43038cfe11620aac15515110c064ab894b077d0bfe2fd877110ad01ee57e896500f505860b0892c85f3282c536424f9ac22c3c12781d108f50bbe3f2868514720762174c6b30add051e1d0814685bb10241e442d9845e259433f87c0826f358468a82d91ad22bec09b82e90eee0e846b087bd0eee051e3c1814685ab3a5400c8aae83bf077c119423b824a08ec58942bb8e1e1e1a0aac15514850ae65898577019a0064539877682ab34a40aa42a7854e2c02156cd61108629c415387ee847735840668019003629cc11d8608854f034444888fa84eb20dc2d0426f81da177a132cb050c721c9415b4263859e1e5c16d415595f634542b8815482ef28e434283e882b738f41318afe825b088c20e4117902a0d6a088c5a508d5040623b87fc81fb39e403640a787ca029a07dcca510e204da057c41f084202ba025c8c5009502be57e80af04c9012e55f804a81e32ae41ea40dd89c62652026c3cf061a0f2a025c83312f6246a021cb05009a2c0c580804315fe00c457d831b04e9010e582804d160603c457d84a702d2102406e810100962c04429868909ea102c24884cf064a2a1c02140f1809a2c0c0808b0101ba13ec0188409009625fc38e87e70652214c3638963106612d42a182a681bb2c040268b0301ba2bfc2e7867681bb2c1406e804d09f62c0a06ec04d160610240258833020225ec58088c50e3a2afc48d80dd15f605a442980ab0d1228e427a82b70b8205dc1dc80fb06f50376080804d1606102406e8169025a0ada06ec101009625ec580804d1606102446282b900621f344748833157e246c1b6871d022e037439c80f10cfa199c152817b011a04b4355849d03b60ab438e8abf01e2023439c87db0fd20a940558963106625ec566815b0f4628bc07e826f114a04442e142ad842a1e842c48a1d099e0c2c1f282ad0a1e1802088c111067104b61918325077612da08bc85312c620cc4bd812d06f60a9c3fc81170b3e1fdc07a85cd1026198215cc04d0d8e2c0a07ecafb01fa28842a4426f8c221e2c5884199815609ba063ce95018e2aba069c261112a034a0c6c3230e76066207ecafb01fa199c0c685cc8203040405582f31609056e57d87cd0e3a199c39c815b0f461732080c04d16062c14192832302010a9e57f88f50ff2284c273429f9c7a2bfc2ab863c85373aac18042938c2e3c7a13ec3030cb109ce24f865884bf3a6c758425d9d32193212bce991d61091630386308017002c31842418c0e18a2114c00b0c51089e17f862884433d54338420b9eaa1872104c90f0575009e207802683fb0c6458241f785de2c0a03dc07b15f900360068422837b273457e41b580220d9a0d6c3df15fd06864fe8afe830320b4581417f844e088205cc0a3017105ce2808afc82cb19a41ca413782361812092c34b04bd046e16c849881f72afc07d410192c20be2021caff131227f438e8abf0085034e0b98ad8813f112c325405b87a60f3c51a404d960a027c0b3804d0456027c06981010096013404f805b01a6059c0b480ab10660494464836b07ca154c460897b0d7e1512080c6bf15fd034e04f804d02ce0a9c055804b06362bfc02d8833024a1a441b580850982034c51c83c681a70fd44c486cd014b034c080409f960a2c040268afb09f6121a026cb01013e00c457d881f014a0c742e784cd0636012c5828aa101560f9c55f86e5023615d4026813704ae289c4dc87f10cca136440e88730b160cc43c285e70dc611cc00085db087d04de18d88c113ee1afa08dc31d05aa10842f5409f960a2bfc580804b00b6027c29e816915fe20cc055875f098a10540bf845f0ec628e42a284950236090449185e9119a0fac2a7411b89ea0e7a04fc04b15fe2c0457d87cd0cda22fc0da809f023608bc19885e70e922bc2099cabf0a861e6a096caff12f6214c4d2412583f6049208dc6b306da08ba052c31b0751012e02580a5090e2c0208cc1db092d03fe191829281af20f4227404b80962c1457d80c5009605f414f8780814b012c4e840438fce010a04dc4a503b6015a044c829114609f203dc7190aa101b67148aff1c7a155c0fe405792c61e32025c04b160a188c57c404b809601b402b8b050a4e10241d7406d890e) (q (ReplayFast.packedGroup 6 0x2bec4c2803b07de00f435686af0d62022c2938b03160203b440f8aa10c8623e438c8b310da209b425986d507262b44258829109ba0e9c001839480cf019c0348afd001a1ac43508afb0d3e0ada033caff00d22bf40068b0316021acc3218718801b202c580896300fe06440348afd00862c0c2438aa1084e2bec0738085173a0034033836106ca0d8c57f878513221c3c148873d084202da042c0e703de2c042438afb00d22bf458184271542190c03f808b0a4e06442a5862f14be245c0768b3115fe00044c8826d09660fbc042898507262b4426e870f05220e9c1ca40e79602121c57d806915fa010c58184271542258c03f819102e6039c5ce806715fe00f44c2800d06c20d943c2899109ba1c3c3a580b681cf01a40c881731602121c57d8afd1606109c550881f0c86258c03f808b0a4e152c30c8a5f122e03b45988aff0002075c4c8826d09660fbc148870f0e960e4c568842103f6050447e8580816f249c47b400d9602121c57d806915fa010c0c8807f1606109c5ce806715fe261401d803d0c8611cc550881f12c6149c277866f0802103c21084dd04da21e436a8583001a18d403c822f0a9e04f444940679606190c2398aa1103e258c045852714721acc1178235027a16ac28480670ea621e41b0820880cf0d3c35c837b04660fbc414808907e212c4481833506660d9426e8066810b01a42a582c50176240203fc06915fa01fc0cd8b030812161c0cc8b0103362c0c0348afd00fe1ac435084a70812231422a844300a602ac236817d092200ac1e483b90e7610ec22684ef0b5e0434087851f012226f203fc06915fa010c0c8819903362c0c0a6816f08122c04462896301560c6c1f3825102fa05b452088ed1316071423084bd079a02145668957079213f44de85e5000e0a0414a807f016e0b2401580791042039c47c875113e208342a4408580d22bf402181910332066c581814d038a10242a582c50c5a18bc1e484fd137a179414a844d010a014c14883810f31053657f883310a625ec51c85c1114e229457e8b01088616940b7840902fa118416a867b0fba0ad40c58187029a2bf455588df07c61f3c0b9414d93f20534566824d0b4d053657f883310a625ec51c85c1114e2bf458084430b4a05bc204814d0fe60ddc230817311e60b543e783e30a920dfc555859c83372c04462881f11f2022c293892512c61e1403c864300d22bf40cd81cb046a0fbc14484650982291c1ce41d38e7e1d340b9414d829a0adc192873b086d072e01b819a82fb0eec0be41c5855628620cdc42701d506660c8806915fa2bec14c86a10f9a05cc0f785271602231412c8a07160501fe204819b06360f9c055819904a205f4476807f039e0f2425e83cd010a13f44de82bb0bca0a0416582310496072a082c2f50209066e26483f6832301a43f28afc830b2d340c8417d8fe60ada05fc2f1108e1f1455789931d2a25c405f415385ea3a54082c657020a054a00dc01b0ad228dc3fd416f95a60e1a05fc307131e09f405f415390be02fe11080be823309740c282d6817f0cc410582d6816f2bf431587cd0e3a2a4a057c8471d1a0f7a052cab106ce0d44557408589820214052409580822bb2043c143072101a60348b01017e05c40438b050f122c0c550881f07d5021e05f8171016e09e41da806906360bb458083e10d0a2c141ae890b0f1211fc58183d107a60f342438aa1103e190c0b78095084e268c057841f09ba0b1c5948087001a03e4151807911ae26b426a850b118a0eac48740af9606207c1e9831b1482121441e888f13721dd43a8813b119e03b40cd871901de071204acb05017e07e4034831b02de242c3c48b030c862c0440f8aa1090e02dc1ae847f079a0f440b88279076a0bb41f086850bc221bc0f58271015e07bc15188d7135a0004175811909f20d4c04a885b044a08043ba40bf95f62c044e8848680d3102c0b8817d0ede01a45828765056e07fc05f8ae904cd01a60be876f081605c45818069141619ac58281f906ba2c0436f8aa1103e103c4dc8119107a0c9405f81b70e3a054a0bec40b02e205f4132413396021c7457f8a390d0a2afc4198a8b0f8204cc17f82110eda1dcc20e876b0f7e25d44c38915141e1844294831682fb05f457f8a390d0a102c0b880b704f20ed458183430a7a2c141ae83e5074607e44608b01090e2a8440f857d084a0c8c19280bf058e1c741f4837b077e0e442af81db11a2074c09d8111069e08cc446833714b5109657f817d1606102c5808b051502190c1748b3887d31dc40a188790d762b0430643a38c462c121a1cb03081605c405b8279076a0d0c582841503f227fc1d185c908a207bc1f44423823a21ea1f4c3e915fd102e57d8b01090e27421efc0c70192095a06fc07901bd09663368b01144a258c40f83df04b10f564f6896103050db6560836d0a650b561ea8b0084af3a3473c8b010f8a095c16a856884d7164413540c79cf20bc44238e7916021f1412b80c704350fd658b824887bf0f7c57d43eb882e1fc4493840f0da90ba621382e887d3214c580881f12c6047c39b884f0a4617a42a781450d75046608c883d00be01621efc59109710f564b18510878f25ec4298963009620cc51c88a10ff10e461bd852b0f4e169452543218fc21092133c71d0a6505f60be804304cd097e52e839104bd) (ReplayFast.packedGroup 6 0x4400a8b0509ba1ccc2578717059a23b4267801700022bfc196832b0e6a2c8415488290d0a191c56087e50ff609d2012cb050022005426e80f915fa2b4c5668017004a01640128b050022005426e80f915fa23b426786bf098601540088015160a137407c8afd11da1afc0128ad3159a005c01d81e7029101565818905030214142c38abf00c226ec1e481ef0fca1a1402a405995fe25ec4298059065a019202cc011002a2c1426e801706d60aa45608aff160614144dd808103de016429940658022005458284dd002e0dac57f88ed099e20cc5904059906604b202ac7fb106e050c1c2403b9602207c2c984c3118a258c2678011002a137400083fd157e1f94342871906161d140d58965105628d402c806111c6118c407835a804b2c0458280030022005426e801706560aa456087351aea0cb47858e8d1c52358407c8afd11da133c5ce8ad3159a367c0008e7900aa03d45a88b4d1a52023c34287e504521bc43fd83ff00ca00945698acd099e1cd43f286850de201943748e7912c62c1415485130a3a2b042638b2104da041c5128d170076282417381c7039206a44d58991127e03b4077887a8077133c3f286850dd2014c7148d611a5208a41ff87fb058635d47858b050ffe299456d86d70a5a09d40f781ab0c8e2594501893715fe38fc58480ef1df2140c25e8a11194a21ec1f78709162e0cf43d6823b06aa1ddc3e2824f0075041e3f287fb0d0a1ba4090812904e900965818efb120a01cc3198a03009e050c41b82750d8a114c25589cb1052345c0128e3f051a211c31e80e7155e14b456d8e95018e041202ac963160a004400a84dd002e0cac1548ac10e6a0cb407c8afd11da133c5ce8ad3159a000415b883d09222c0c40f8145152a238c07980550d0a1f9459085330f3a03040ec899d022a071c21881c9020d051600b8b050022005426e832d1606207c4b1832b099e00044dc813b010a015446a8aff02a606c405b4129835615e44b241218d0a258c50481c7086207240d481078e6e041c4038117825211ca08ac2c10b661f940a18233106e01f438c86af061e0af2060c1150dd6048406040f392c62bf457f844510a61cdc22788a301ca0f8c111867d0d061f6c35d8233028a09bc09f80f31106135a042cb03103e258c1548ac10e6a1a143f28b21022e1f943428b03103e26e409d8963129e234c447873702a61c6404281c7053a1bc40778a6114e9045e40784d5037604a438c87fb0de2058411940f981222c12071c04b0b0900fe020803f13ad031603c80e280332abc00c80a48183047443940b785a22bea054ca4d113e111457f409195f2051c581835d03da03143118091022e289405b8b01103e053457f83e7054215d40608623028e2c0c0488a2506ba053457f82a11602207c05b80c507ce15d41a0885901f2138c0ab8951101e25040e78af30152134c117812302e209dc0f68b03122628944dc88b30cd207741198041000a101c1ab89c50d0a090a060c9d70082054c2718b1d083e27143428961132a060c26880c082e3045c0f6816d054a0e0c103879309d103e61ae814d15fe0a84311885912a202440a38b031602207c51280b7018a0f9c2ba83410152045c0f6828b09e213ac207841f15820dbc07c89c50d0a05b41ea81d108ea04a40a181de82db1bec08a8370829b02dc06282f31602051c5818623103e02444b188530fee05342718153960628944dc84d30cd216520a6c0a90122045c0a38b0306ba07b4062828b09d62b0451c89c5053a220419f40b793fe0c6c57f8323064a02a40a38b0306ba07b44b080b707aa13740f0899504722c04271881f0afa054a07cc1e503c10246054814716060d740f68afb11b62ce44748091064a0c6c1918aff12c202dc26e82391602207c2be8b2b02a5024657d83e503da031410382a302e203e41ae83cb079a053404881ed06ba24aa048c9ad09b6124c0488195006a03642dc415394721a140db8b21158220bc323856f0e2204c409484d4829b124427884ff09b5045e46c86a108b9032e3fc80cb11ea08cc0ed8269022d051e1ae81ed081226ea0a0c83500ad010e0218af8827b0984694857107e904661af8ac681cf02b43bc8a6505c22ae205ec3d3017a2c02068c0d10f061fe2069cd61059e051c13140bd9606207c24d40b7864a0c8c0f48691056601d405e4093848a09042b18d61015902160208afb050606144d840338a0a00ca03fc4771ac202b457c887101a6080c3bc8adb005a3a3453c82fb1df6155c20687c511d23c2c73c8aaf1d2a0412039c90500e60602033c32901260a4c08c404380d2010c57e405f881226ea01ec505010100ee1b38152801b2abc0a9400380d22bf400181d515f600ec4c2800d160610243f2871d02da161c1958173036500ee57f806915fa000c0ea8afb001a2c0c25384090fca1c7451c89050302258431c81f100ee004402f8a55065a15741b6400d80d22bf4001871d0fca0034204803b0b0e05cc0ea8afb130a05b419581b2807701a457e80431602190c1748afe801b0034580896300d22bf400181d515f61f9438e8985084e258426e803b0d5e05cc0e987470f0a14cc1b084e08077190c58086d101da08bc39080010e1e249a006c06915fa010c3218b0105d22bfa001c06915fa00343508afb0d62019c20b806700fe01a457e800d0d42)))) (q (q (ReplayFast.packedGroup 6 0x2458184a70066102438b8181104201140ba87f30e1e07f41e4852511c6000401289630fca26a40b98959122e087c3408767043206744cb8aa50b6e1f4c2018082808b2c145818009056d00de5828009006e2c0c15b803715f22c140018b03081206044108505010200242538717027200cc14180910156038403e81750fe61c3c20883c9000200940f785c50cea258c48986730fca048c022821305b2106c129403795f22c14055807d011a002401b802500de1fcc169870e80df01bc0048b05006e105447684bb15f203844a18957103e226c14180ab0152227c41e84ad018a043408784a305520ecc06f867480df01bc57c8007001201f404680e1160a00dc4a18957004a207c14180ab00f60b4c38782b70dfe15942e28153010a103c21084dd02f20a4401a84a915fe0c042d880530e09021658282b71482124441e817913360212062c04101d203142b3407b86ba2c12037caf90c462c1201bc07b12c601bc40f80e100fa0f7401b806f07ba01ec0708af9160a207c4898091015601f43e189910cea244448681230e320d243f286730d0a0b7c07586d112b22a0c2cd89fb136623c201bcaff006e25ec51c883307e6214c45080eb0b821c642cd88a304660dcc09f890680f7258c396847500de038403e850d122e2574484899080df2be440f80071a522c140018d6104520b0c0488d9f0156038403e808d00123a341ae88e907ca188c4b086ff07ae3c2c714896907a215942b38e790b8a131c1ff804503de18e44958ef90eb61d643aa847500f635d46c5815315fe38fc5328d17130a2b6c14684dd0dae284415488ed1482025c4e7810104da2ae41cc87ad075a1ddc15c852f108e0c640578aaf05ea3a5432b810504420b5c105833110be06243098a8900720ab2022c123057e17bc29a85c70c5619142f8804500dd038658080e100fa2c143ac872d000e1f941b08af9011a02ac16981ef0262002446780ed0e3208d41f2899509ba0aa4520807b0a3a2c243748aff11da014c25e8b0b0205038603e8131160a024458088cf0e321f94441407d80fa2c12041c6cb10e901f60048af900fa020c01289610e1d020e03e87f302ea2be406b807d000e024407089a90e5e1cb40418b030fe62d340ba80f50fca2be4004868501620d1c37f8a8512c225a426e870f160211d415488e31482000440f855d139e03cc0a5829d045e08cc07781c710f502c605980b081e71f9433c815f068e061c0b586f104d215fa070c07d0fe605d457c862f01ae03844b2800112c21c3a070c07d0fe605d457c896109ba1a1439a871081af2b04154896109b9020e004807d15f2000c019870f004a000420487f30fca26ec01e82a903de2b0439884f30e2101f6342835d00122be40558b010fca23a403e84fb08ca1cd4581840f083e08ac4cc823509522bfc26888531472085c35986ad0422083c48b826f0d7101f657c88e906ba00240558b01150a1bfc4b48961000e1f9403e8af911d20d740048b01150a1bfc4b489610fca261426e876105522904560871103de11d450188e31606207c49389cf01ae04540a5812107d901f657f8853147201ec35d871115820aa4207840909ba178c58182350952207c56f805309a201f437586ad122e09bc119837b084501ee51c81ef0c8e18e43598b0280df01ec467895c808b255c42c807a807f17fc2b54009960a2be4003831b15fe00241dd83250d0a23a451c869f03ee258426e82a916422b04417875c8013001c04683bd07762be400483bb064a08dc0918131160a07dc26e872501b90026474831b15fe28e41928b0503ee0b4c34884dd04720e5c590400795f205a414180f9160a03f4580881f000e0c7c188832506460edc1de8725063600a4083892b15fe258c01f8009011a01bc34884dd02560aa4595851d02a602dc0e180830bca063c07040099602001c188896306362bfc07c8b050e4a24ac34f83b7020e0c941918029063e03f457c881f050605a445589610d221374527812b05522cac3438ac10a3a054c1a380b7001215b44d0403f8622258c18d8aff160a1c9449583b7020e0c941918029077a0c7c57c881f02d2258434884dd149e04ac1548b2b0a3a054c05b81c3034a068c53e400992c600fc2af8a230445001e5828af912c22c140038421008a2c14003842103e205a45278b011656258c0a281a7091d001e07e8af91602207c582809101f205a409483cf12d20ec41e883cd025a08b426e80010e6a0aa456085130a3a26840a2800715362a54471894d028e2bfc4c086ab107a03ca003cb0501f204a409684dd0552144c57c83cd07a214744d08ac111aa08b401283cf076225a407e8b01103e05a40a28a9b152a051c57f88c90e26235c003883d0e6e00241f14147899a249c17582f6828b051407e8b01103e23540b48af904ca1aac41e81531372111409d89b0828b10cc57f412d82ce2be2094caf901f21bfa08acb05132a13742718826820f12b414240fd82d2099458140f986ba2c1206ecb1d0db101d603a80dd12250256392802513b5023e392869100ea0e6a040cb03094e04e4220844680cb2bfc2ab8e3d1c523a3450880fd0131018629587f90466076c04a858e80b3138c36c814f1321015e19d835680ab289402b40199ac2006201dc1ef03da06f2012caf901f22bf4012803b160a005c00885ea8077) (q (ReplayFast.packedGroup 6 0x1ed41718230807b2c1400c803508120aa428e8ac10a1e05ec01287251602258c4748853032e004c0008afb0d66289440f88bf11721aac51a8379080a1274137806100820be44d780ab07ca179413f89ac806b2c14580896310a6065c009800115f62c0c359881f117e188c51a87f702fe09bc452837b02a6059454a8a9b11122b4c240402596022c1431c8b03103e000457d8a250d6600640cb88bf004a2c0c40f800115f6258c42984e30c46054a012c4f1081e107c21085170e86009411a80750b71009658286391606065c009800115f609bc3118054801f2c044bd885300322c140cb800115f600c40078b05032e004c0008afb006220cc4bd801903de079c392803d02f61024287802505521aac1fd851d071e0e2424e85e506e9003e31c8b03144a00d429380b10e6a10a4395800f081e01640d0842a806b000457d8b03144a0f74009821512c6214c01e804b12ca1eac3ca842d006900f60258abf002608545698acd12c6214c0008afb1606289440f8035141619a433e857f152a188c0728736806b28941bd826b10390096419897b10a60854490891d159a2b4c2d387cb0fb61a84027401986ba2c12009c00903de18e401e803515fe0c6c71f8ef9160600946ba8009026a25544ac80011a2a0a3457d862b0c5e1ebc3cf87a9003225946528113192a367c6b0887107ce098400980fb015a04dc41c820305b62c0473c81e3005a00c40928d2902b22ac4052831d04be23a401b403d95fa02445824037902e3c2c36884c70f661a142e98e8d04da3a5437981050df61bdc10d4035960a024457e862f0012259458186b316010096582869f07ca25544ac80bb00022bec1ae86230796009200cc0031609002600c8009158225544ac895b128a000457d8b0501220d7457e82a9175218b4317840f084210244b08b030d22289445f80350dfe08bc4ec80bd1602205c2cc84e3050e13ac36486628033188c5824009960a188c0048b04801b211c00c400981222bf4006800115f6002457f8b0100621a841f3831b12aa25644ad894506ba1bfc01286850fca24ec0a18711123200d45818505081211bc1c6801b8de6212c36186c102b9003671480011a2a024457e862b02262bec64a8ca5051a000c6b080ad10e2046c07d80d31b3e04dc2e8800915fe39e471f88470dde2c040188d2902b20d9c12f86a104820ffc016831d07ce0c6c317862d12aa25644ad80bb1d1a0d7437f8e9511d23c2c01286850fca050c388808d0b8e182c29c8037007a2bf457d80310fca1a14350800d0f7229cc37d82e50de5003657e8afb0d4215c46948d9f1a2a35d429986850fca24ec0ad819d02861f44309801b1396062414d82fd001900f608588b0806f032415e8862804b0d7427d84290e6a2c0c271840f144a02f2006c307131e1974033400996020d740008afb12b225540488afd000623a40068833004a102478585610aae38a468a862b02263254652828d1ac202b4438811b01f6034c6cf81370ba209041ff802d128a00f434d8d75011e012c2fc800900621aac71e88030136211c06884530cfa103413d8a430c3e0d2c12f80351df6041473c8614806b18bc31686d10dba0aba012c62f0c5a2c0c36882af0d021b72006c09115fa18ac001896106ba3a342ab8e29000234540898afb192a32941468d61015a21c408d80fb01a6367c09b85d104820ffc016862f0c5a25644a280bb11d23c2c006840f0da21cd41548b031df6144c34d869107ae39e41788099001227cc0188007052e200c71e80cf047a011c423845300fd003600188e91e16024457e862b12c20d7474685571c52000468a811315f63254652828d1ac202b4438811b01f6034c6cf81370ba209041ff802d0c5a25544ac80bb0d6e245c37c82390d021534348845907ae2c0c77d8e790812042428782f10132001c2df82ee801320d43f286850286032a003ce791d1a155c71486ab00620a5c4018e3d008e086c42380c708f20032000c00115fa0244582400196022c141ae807b15f22c14055807d011a002400382d30002107c21084dd052212a457f805314722bdc0228b05000210542108af900fa023405582d3083e0a4457f86b3000e1c645d786a1147201ec00484dd0952014c01a8409081e207c1f2868508b617d41c586eb12c629d40ca81db018229ea000caf9160a01f404680ab05a601ec022881f006e138c0708009000e2c7415483c90a4a238c3f28025160a2be40f8804500020a443598afe804b0094123871711761f6438c883d094212b404b85fd024617d44b188e907ca2c8428984d703921794299868502060304029830c804b001c3f28b0515f207c403d8045103e02440048081000e1f945828af903e201ec04880ab00121a040a180250fca050c3b380a1013a2c140488173006e011454d8a9515f2207c00180ab01c225144ac806e804b0b7c4a58957004a025447682910952133c02985188103245c16f894312ae009404a88ed107a0a4410e8235099e2bfc08f826f156901ee01b804515362a5457c881f09c62c1400180910156038403e808d001203d40ba87f305a61c3c26e8995000200941e4852511c61f944d4867302e625144ac862d122e1a043b3814300df1b440ce87df03a226d432f87d30faa1f5c29b853b0f1e0afc10284d7069207d2022c03709c62be458280030122) (ReplayFast.packedGroup 6 0x2bfc2be82f307860c7c0058ea11d4624e43f28027043623ec1bd85a5101228e4342829d0a820c9c08880f50d5a20bc2d7856f024e122a013c04715f22c140018b01001615840388afd0e3a1f9405582f3064a0d74037879080172c140018af901560bcc192831f01fe2c042be804715fa2bfc0058a391066084401580cf02c619ec0138a8680570c7c57f8a391066084458083730056014403a8b0300f2153a015c04715fa1f94099400b80ca39e47468aff0aae38f40238d9f15f22c1400183c31c5201c42b180431a5235d400583ff0c7a14b401585ad194a0c14384883915b601b43e289930892014c57e871d0fca0f941ae80ab0d0a00bc019823d0f2210bc560808d00d100ce5828b010afa2be400183c315e20f341e880ab05e60c7c746807115fe00ac2d285ad194a00cc0328e79008e367c0218d29060a1c2441c8adb00da1f144c98aff0aae38f471485631aea002c1ff863d0a5a2bf438e87e516022b0428e85130a42050c0808f0b0ff201f468b835880670d7403f84ee805f1024019402b80d6011c57e8b0500e21c7402187e500062be405582f3064a0c7c1e18b010afa2bfc0178ac10f2228e414e81770d0a14cc3758143010e148c1a781db064e0474417887b0e32208411b802b09ba11b2017c06b008e2bf458280710e3a010c3f2800315f202ac179832506ba2c042be8aff14720a74356802f00861a140238afd0e3a1f94580823f0a36050c2b78525105e103c05c402f805e01bc3c8402f95fe010c51c804715fa1f9434286eb053a03d40bb8af9000602ac179831f07ca0f0c1ae8b010afa0dec1c8834f064e076c386826d0b5e046401781c080d7011c57c8b05000601c457e871d0fca02ac179832506ba01ac037879080d739e47468aff0aae38f40238d9f15f22c1400183c31c5201c42b180431a5235d400583ff0c7a14b405582f3160215f4032806b0b5a2e4c6528709060a20e456d806d0f8a264c224807f0d0a0d7421e8081140e00cc277406b864a0c7c1ae804715fa1f94035807b14722bfa03dc083035e06e40cf804715fa1c743f2835d16022bfc0d682110f6208cc2f488e905de083c35d8ac107b2153c285807b1605020e38c82370262137431b82a880672c0c77c84c704e600ca040c04715fa1c743f28003158218dc0a1868b026216d4465407f95f22c1400180ab05e60c9407f89da80fb211c5578e9512e211244c780bf0cba0ce41a2804880e3000c57c80ab05e60c9407f83e506ba2c042be8af100a2149c232873b00ea240c5438b030d2213ac400807100f2036c06c840f091a120c40f854f051e064a03dc409140101ae0238afd00861f943918afe80cb000475b405d81160f94035405b8fca24a43fd80670465015626c868e807b0d7400a8055007a2c02019c4151e1600ca02acaf9000e02ac179403d8e4a2be4055800707b62bec0b3803d02d224ac4b0857d09ba01f4348403d95f20f4408340259c7a38a403280af12e600f200bc6570065005657c800706ba0f940128af9000e0d741f28553064a0c8c0148b03002a015445f8017045e20bc474842105522b0419f402592c2070200bcaf9000e0d741f28553064a0c8c0148b03144a013c392831f002e015411b869109ba01744ca82a909c62c04560881f0f7626e409d86690b7a1a1c2be8025109e04c40978ab3068d00f632b807a80670e7c0244017807a2be200acaf900fe02ac00388550106131c00a8ef906ba0a8434a8b011cf2005c02d83e50789005e2ab8e3d0086358465285dd015a089c0488d9f1c520ffc31e8af9000e3adc57d8d17108a09843bc8adb00da28440898249108e0c74557897304be264c13980490662217c4748f0a802b020c42a823515f2001c00a823515f2001c02180330052005c1b483e50381005657d858d144a00a400a83691602207c040408386ba2c0c2048af9015608d400380ff096d020657c869500ae21d434883d3078101fe11a80550ab62bec1ae816915f2001c0558a0d01fe0f6c1f2896107a21a4c58089db09ba0704495807d855204ac28e89a1016d01ee1d0804880eb11940c68af8809301241104035806a2be2037cb0501ad01a64128af880cf245c13740618cb62be202fc04515f101663118af880af104c34d4055832e2be2027caf906ba02c2025c5a50a81012610582d6808f01a457c4045960a0c44542404180be2c1201ecb0506222a1201ac09100130024000872880631f941d28140804b0d740558af107ca23043ba401980022bec57c8031000e2bfa007c58300921394197800e8007000c57c400f80ae1132003c853160a065c003800f000e254c58281970002004c57d86390fca13da007c93d160a000457d862316062c0451a88bf01d9001e4298019160a065c000801315f62c040188963004a07bc0f38725006a10241548ac1000e22ac2ad89830fce06fc45c8acd001e260c56089630bbe17dc0a186bb0d060544117881302fd003e022867d10221d9c111864106f9001e01e8efb00860064582803508120aa4560850f004a079c6ba81f103e61c940f78b0100022bec0cb8031001e23a478588530122367c68a828d1ac202b465280ab0c461bfc13083d70ef21eb41818adb00ca010402287830eee001a022c09b0d55010605580a707ca08f402080d506ae0b8c061404192ee023440882a5008e))) (q (ReplayFast.packedGroup 6 0xc1ae842909c62c0427d8aff00be001c0008963004e2bea003c00315f2013c05a832505e5001657c835d1602001401e88ea800b024457e8af90002001c3f18afa8007024457c835d00b20024580800b001a002457f8b011c7a01642ab80911b3e38a457c80031ac223a401e8d2904520ffc31e8e79000a35d4005800f15f20d7400e83e50c721c942a9400f9a2e0a340738adb142201b40198afb1d6e3c2c191832503ee00a4263853d1df23a344b98025002e264c3e28843054e0734078400d87ca154a005c001002600ac57d400980b238a457c800311d235841ae809115fa1f946ba80051b3e0c6c48583e10002004c57d8d150d420a3404983ff001e08d405a847f160239e41e980191a52095407387ad15b61b5c005840f08122c0c77c836f002a22fc512881f1c7e05b4508821b0572027c008800d12ae11d4004400d95fa22fc076828d04aa34a435085711c521f946ba8d9f050e1b0401c8467001a1cbc4b2825f006d004657e800115f61a8400986850fca0dc437886f300a6133c136891f0c6a14fc033895700a9002e0488afd15f2242c0078b0100320d7418d80b508fe0f4c0008afb0d42004c02c86850fca0aa4560800b03de00ec27b8011028614cc3e887cb0062255c56983710de2014c26782690832247c011873709b21df4031400b95f20d741548ac10636003c05a847f07a6242c0008afb00b201040058b028023024457e87e503de00ec27b81430d821b0c4ab84de801f2be4485809115fa003c00c8b00801f024457e8af91216000457d86a107c20c6c02c868506ba1f94008809115fa2be4485800115f61a841f0831b00b21a141ae87e5144a006c2048a03096e05cc01a800f1601006e02c8af91216000457d8a2501222bf4350801307c20c6c342835d0fca073c4b0806f07a62c0426e800b13b600ec00784f680232c0c2048a03003e12dc0b9803505d6255c4a1801a801f0bac4ab86f30d82275a005cb0101222bf445f8a25103e0d04076868506ba2cac06e811702a5000e0058003121500160488afd15f20014066800f06ba29c4008831b12160b941f08001002623a457d8b0100321a84010800f00220b9429380f6804335d43f286850de6212c37d801f008a367c0018d611a2a0a340568afb04aa1de456d82030f5a1e0c3bb802d1d1a38a401085d1062900866cf80031ac22bec68a828d04aa1eb43c18777015a1de456d8e290ba2258c57e87e50d422c0c77c88bf002a207c5128e3f0682211c03380ed081a095c0518859006e05540da401f8812280c34b82a88023003c1ae80110a4e0172008c00b1ac22bfc00788e9007a34a41618a391cf229c474680050122367c57e87e5002220fc02387fb15f6345c07a8065051a09940108ab91df22b6c181852d12e6007a008cd750016358457f800f11d200f469482c3045239e45388e8d000a02446cf87ff14ca2b6c14f852d00223be400e8afb00ca25cc00fc01713261f1402f806c803b2c0c57f88e9007a1a140488afd0fca28e4580835d15f21a840bb832107ca0ad437e80ab00b2207c51288c10afa221443e86bd114a22044dc874515762222008caff007a1a140488afd0fca28e41ae800515f21024501863900ae0aa439281f315820b8c13a86a100ed003e474804d0122367c021800b1ac2004469482c3007e2c0c204807315f6345414682550ef22b6c71e804b194a04f40f18b17060615c4580801d003e2a4477d800f04b603340028f0b009200fc0178b02809335d43ff8ab714860122026c091008600fc581840900e62bec57f804715f9012e22a8043801e242c57c403f801e2be401f890b15fd00fe474853c804335d4694883914ca2b5c55c4011807a2be457f890b001f012c57c8b01118a000457d8005003e00840488afd06ba0064028831b07c205bc3508043009e13ec23284290166004405a8b0309c6013423f856512de248c48e8921004e0c4c01f800e8087000457d809115fa2c0400c86a100a20f84172831b009600141fe8abf0d0a1f9437980e310960c24021814280972c04462800115f600140488afd099e0064350805106360f8402d800115f6024457e80590095016e02d83e10636024457e86a106ba2be402784fb08ca10a40598735016a2c0c271804d081e122423f856506de0fe44b7881f06e61f940b6405b87fa2afc34287e50dd21fec0298275154e010e0f780430c722c0a028c09115fa000457d8aff00b2012a024ce3d1d6e0d3455882dd12e6195c024833110be264c12f8e79155d00ae57f8b0500560054581404b8fca28e435083c7007a0ac200ac6a310a6258c57e80470d0a1a84359881f144a22fc39b80150a7e05fc03388a3114a07d45698acd08e20ea200aca390d422c143598089117e005402d402b8812141457f885312c61a1457e87e514721a8401e802b08de280c41a82b5158205cc3618086808f28e4025400d9ac20924006404392c6207c51288bf068203aa019c09f13c20262015c505005500be0f38a4880570d7421440179e162c0c77c84c7002d009e5818853103e054a005cb050d0a2be400180ab008e2bf4021800b15f61a8414c8b0115fe15f4179835d0786009c18f832500e21f9438e82b50df61fe40378142804f011c0058af9000602ac1798b010afa2bf414c802a80172be4582800301562c040238afd0086) (q (ReplayFast.packedGroup 1 0x2be41ae846509f61cd4214804f1606103c20f8b0109c608d419280b5000a001c433806108fe00041e98afb0fca207c51284d30d4203b40b683ae800f) (ReplayFast.packedGroup 0 0x2c14001809115fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048000002000008080001000000004000800089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048000002000008080001000000004000800089000000020000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048000002000008080001000000004000800089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 107, 122, 156, 175, 183, 205, 231, 234, 242] 0x4048000002000008080001000000004000800089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)

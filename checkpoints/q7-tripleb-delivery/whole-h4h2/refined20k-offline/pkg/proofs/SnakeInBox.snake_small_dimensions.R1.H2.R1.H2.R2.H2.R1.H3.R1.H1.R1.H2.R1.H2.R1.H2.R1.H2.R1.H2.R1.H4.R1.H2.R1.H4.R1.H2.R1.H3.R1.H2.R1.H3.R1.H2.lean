import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x11318f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x109159) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1181c5)) (.fork (leaf 0xea1b434865) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x1762744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43a85d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1131a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219431845) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10114b) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233c64851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45a89d)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10f1d3)) (.fork (leaf 0xea1cc32835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1822844f899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc4b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba15422815) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234466851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc21742d855) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x10c177) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc31833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc39857) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c457891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xea19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56891) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43685d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1171a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668c9)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10914b) (leaf 0x5702e)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101b1) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0xe619c32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235469895)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e899) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746689d)) (.fork (leaf 0x15226444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d44a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1941a825)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e4748b9)) (.fork (leaf 0x10e1a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1822f45689d)) (.fork (leaf 0x10915d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0x20220430841) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1c22844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45582d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63bc758cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045c8b1)) (.fork (leaf 0xce19431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac5d8ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1c382bc87230c4c1ec438f87220e3c15e44b39faa3f921d7c3af1c5d12be1d78e2c895b0ebc71544a9875e38a2253c3af1c4d0c061808d4689470c046a244918602350a245c3011a8112261808d3e866b0cd469c4487866a34da232c3351a69118e19a8d3288c30cd46984337866e346a22dc3371a31113e19b8d1688870cdc68a4441866e344a20dc00b1a1510661a78cb8882b0d3c65b4413869e32d2206c34f1965102e1998c9686730ce46434409867232121a3c34718f10d7e1a38c76860b31a41af830518b5101e1af8c5688072ca44544401964a22321fdcb250e09028659180a080c32c9c030405f964e017a1fccaf507d7229450243d9886610821ebcb2b0f1a2f3c3c543d3872e0af21e7c7150f150f26596850f077b0bc41b0407380e60af21d8ce411c860bce45382f316590ebe71180011c490e363fa87f70ff21fec1618375928e252c59f41a7834e2caa09acb270e4204d2151c29d05462cac38f87e886df27f44ff82be8693323c648809f8cb2027c59743379a1e0b4468843359a5a1c8469743319a3a2de468f43039a92057c6a543019a760bbc69e42fd99fa33ec5b88cd281f303e4673400b801633dc67382ff00160d2c1a78cf705fa32a465c8ccb00160d3c1998cf705fa33e466f8ce119a6331c65b836f194d0bfe65e8b6f197d0bf66738c9f16c63282005c37506020d3c65d834b195a0d2464e8339191a0cdc17f830306620cd417e800b1fc63f8460e400b801630aa17ec2fd18710cd619a8c4286630cc462843038606318217fc2ff18e10cde19b8c7e86030d3c1a5833306720d1c6678cd1197e32e46548cab194232646438c79071a0c141808c5918b631546248149188d0e3663486bd18c90dd61a7834b0666338c6728cd306da332c65c8cab06df325c6478b5d19210db66698cbd16d232fa1afc35f188a0b14623435f860231221a7ccaf05ca32c21a5c3330692326a199c34b069e0ccc182830118d631b46328c5918b631546248147188d0d3e1a38c7a86970ce4644434986920d1c19b8c7c86930ce4645434798e6000c63a433999020b24641433785fe0ccc63742ff86060bfc62f430386620c0c6274331866a0cc46204335866a0cdc7f08fdf18350cde0058c28866b0bf461b433385fe0c1462e42ff86060bfc626430386620c0c61f433186620ccc7ef8fdd18310cce0058c2686630bf461a430585fe0c0462542ff86060bfc61e430386060c147ee8fdb182d0c160058c2486070bf4619430185fe30ec18083031fb23f5c609430380163082180c2fd185d0bfe17f83011fb63f6460a43018016308a17fcc3105fb2c9c616400b9646307a004c0091786002a17dc0091782002a17cc009177e002a17bc009177a002a17ac009176a002a003c009172e002a002c005169e001a177c005169a001a172c0051696001a001c0051692001a000c001168e000a168c001168a000a164c0011686000a162c0011682000a161cb29164a2cea160cb2716462ce215fcb2516522cda15ecb23164e2cd215dc00b1642002215ccb0700150ade581800a856b2a5c00542b39526002a158c8c1000d0aae45f8006854322f400342959176001a145c8b9000d0a0645b800684df22d4003425d9166001a12cc8b1000d09464578006849f21fc001424d90fa000a124c87b0005091643c8002848721dc001423f90e6000a11cc86f001508ce398800684631cbc003422f8e5a001a116c72b000d08ae394800684531c9c003420b8e4a001a104c723000d080e3408006840319fc00341ff8cfa001a0fec67b000d07ee33c800683af19dc00341d58cea001a0e7c673000d072e3388006838b18fc00141c38c7a000a0e0c63b000506fe31a8006837b18cc00341a58c62001a0d1c62f000d066e3168006833318ac00341818c52001a0bdc627000d05e6312800682ef188c00341758bd6000a0b6c5e90005052e2f380028293178c00141478bc2000a0a2c0070bbe00120a1c0070bba00120a0c0070bb6001209fc0070bb2001209ec0070bae001209dc0070baa0012094c0030ba60002092c0030ba20002086c0030b9e0002085c0030b9a0002084c0030b960002083c0030b920002082c0090b8e002a081c0090b8a002a080c0090b86002a07ec5bd001103ee2dc800881ef16c400440f18b520022076c5a7001103a62d1800881cf14dc00440c78a6a0022062c5330011030e23280088183118c00440bf860a001205ec301000902ee17f800481730bf400240b785f6001205ac2f9000902ce17b800481530b1400040a585760002045c2b50011021e1598008810b0ac4004408382920012040c147000901fe0a2800480fb0504002407b827e001203cc13d000901de09d800480eb0434000407382160002038c107000101be082800080db040c000406b81860012034c0bf0009019e05e800480cb02e4002405b8102000202bc07f0001014603e8000809f01ec000404b80ee0012020c073000900fe0388004807b01bc002403580da0012016c06b000900ae0348004805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x213e216844b08511d0e0ae827704d91ace336851a8d33145c0a984e88bdf1cf43a182be88af09f4133441b83f207dc15e441588aa115c205c66d0d990fc6595871f0d010fb60ae826686fb2cac53d851486db04841084367806606121a7c199037a23ca1a5c36716590cde3a88753057d0cd616285ee86671d343a382be80eb01d405482bc86631c5c3fb87ea86030fc41f68b3c81f33a541be8e9680170cc44278301066a0ce46958337082a102c005833306960d3c6858cfb1a1a32f41b680f9197e33f434c8c9081f3325c65580f9197e33f43598ca081f332e46538cb7199a337c07c8cf28817102c663841b05fa336a20ac41b05fa105466f8cf500163432427c3031aa90cc66b38d65109e0cc46ab484f8672349c24384a308b70c0c6a9433988b6213c2098cf506721054670484f9a12104c6778ce71a0e33f45b98cfa88270ce466e8cdb06da0d1e1828cc286730c142058cc8860b104c427885106720d1c426830490a30d2464a484f8dee3292426c84d18c61874632484d965a2134632861b18c521365958c6500ba318a003ce15000e385a423ce4f000a394241ace5d106a397418f8e5e906b2cb44658e5e90673c5c22e8f18905f3de45358f7a8acf3e942b38fa2902f3f1417d8fc688333f340048fce882b102c66684190dee0d2c654440b882a205c1a4840a902f1bdc65348158e3e216c3f746f7993e19bc65046f199f633f437b86f10585204e7478ea31d4a3a5474b8e89175639fa021c6051646010a407c09501111f7e17282c08fbb0b9c18c82c68fb31c543c447d3911223f23d5c9d3139e2cfa3d4c567153e154a3d3c7f90fee139a3cac00106221e523d0c93d167d1e7e596891d124e18343bd82c3126e2cfa3bdc9350ef51e5616682c68f07287c507477b92760b0a3bbc6890bea17ba343c6870d120afa3bac6610d9e08043f647738a2a0afa3b8c8d708411d6e12e82510eb51d8e59587870e621d760df82c28eb72cbc3998c0913151d560eb82030d9d1cbe397880f0add1cce4c18b2e8e632cac34082090f0d1cbe408881509cd1cb659588630e321a02055c0ab05810f4e1c983d28e57295c5f68a5e8acf159c59840b787be02dc1f2472982ba13ec0c346cb8da21b2c393c6dd05851c9627684f7167910f621d843d0d591c8e5af82148e0b054c37cc1190366062a379c23b0232085a377c1dd01111bb646988d5057d1bae59884f508e6125a264c4c909960b02069c0cf01a60af2374c48309020af227cc4ef09f22cf2373c945129e0b0a365c6d1039e1b32364c985165d1b0e2b184710aa91afe11e82c08d731bcc37a8b3e8d43271c4e682c28d3b131c4c5469b8f3e2cfa108c21116b20852341c11b0ad51a063c18b2a8cff1d8c0c48b83030516ae2c685aa8cfb01e4160467b8c5e1c7c57b84f1140919e650d8a15167d19de27382c3110623ea33ac8cd13fa295a339c577077d19c65be81ac8cbb202459f46599426286459f464393ea27cc15f436586ca2cb231fcd831b3118f66e682411b9d175e36f86e10bad14de38b85368c7719843f64639979a1b5a31ac98d165d18ce4528a870a8918c623585d48c5f218c33387c70b3918ae57b87170fce1fbc33382330c5518b659581b116fe06aa315caf709e218a65048bfd1419189e38d8a048bf325042fc46259f1a0bdc7c7462396222c7a310cb9104cd163e14b858e8c3f11c42a946159dce0fd477446019eba3d7c50f8a21058517e637089ee8bdb0b0c444898c8bd711ac59845e98706153a2f3c423175e107a2f2c73914b5178e75c8ece8bc31ce454188c70b65177e79182f51e4917667d785d88a9b15342b28b308bbb0e5420f45db88e2152a2d2c5a51f7117662d28fb68b7316e4597445d93da117459645d795de2ba459f45d58ac6154a2e9c553171e15222e7c5cf0da517461348b8d04c9173e5e586d485b30b6459845cd93e2172e57b8717140917263fb87f08b8f2c445778861163d17162268b2c8b8727b430c85968b7f1a1c32045bd83be153a2ddc5690a9d166657f8598827314b409c45b987862e741e245b58586139c462888311f116ce52d8c1114b113367ae84cd1ebd16c6481890f11ed16ae0ef85548b5323d460088f28b4f26ec59f45a59f660be47da45a38e3e28122d0c8df11ca24822cfc7cb0f920afa2cecaf70b331c7c3f3458392c2160a2cbc6cd17ba1b3a2cac7c70f8a0afa2c9c8410d161a9a2c8cbb108410fe64f883f88b1f07c4132458392be0afa0d8c1b1165516063f88bf50fd115e60f282668ae31e0c5f387848adf24b44978b3e8adb1a9c5ee86a48ad7126c5ce849c8a8b2cb448f8c01123915064ea89dd165e0dfc21344d389a62cba29bcaf70fcd14d65348739150614ce4638a588a572cb41b48ba106c90da61b48b2c82430484598451d910e23d2187c30f06120af228dcaf90fcd146613c81e504d51456595871b0f05142e16887010e7a1bea0e9c3f307de0b020e6c1d3167a07340da878483a706e40e98784835706ac595450992422ff449244f193f227ec15f44e7926224ac16144e3965a235c53c891c89c311ac2aa44c7935a131a26fc39f07420af2269c28b1312131e4d882c2898b1c6c4fd86fa89872cac3c68be30f0d12fe2c68548897b25444aa82be89770e741cd82bc896f248c596428b965e26141458988896b) (ReplayFast.packedGroup 6 0x33c04981ef011116fe3ce81c910fd16be4b0864905921ef433485be8b5b21ac385459b95221c22296cb191449117e58c88ac855f2c5c38342ad855e0ab2223c45f088d104622f84108657117c19540498a5a012209bc59b026d018e2d78062808b16b40224305860a257a1afc30519d60d7c40b8d0288830c1422087a119d9159e3128566906720cc4a7499f9eb63daa4cbcf591ed5264e7ad8f6893233d647b4498d9e723d2a4c5cf391e91262678384ae930f3b9477c49859dc63be24c1cee51ded26067718ef692fb3ae4768497b9d223a9a4bcce931d4d25de7498ea892eb124473d43af9be60eba4b9cdf5075d25c66e58dde92db37246ef496b9b9637824b4cda11b69002e0058d9092cf002c6c7495f99d61102182c95f060a33124afccc119b110667de841889473eec20c44879f7a3f0222dcfbb1f8103360668d78880f03346bb400b819a002c6bd4339880e357a066c95f08b6128c24380cd067234a24afc4071ac525762038d6088333efc20c45a59f6216922b3cfa10acd253e7cf856691673e74459494b9f3622ca312cf770c4920ce7ba86248f3f3dc43cf46f79ede1bda257cf15095d12b678984ac8bbf3c442ef88331e39177e2ef8f28928f3b544a2cec1127f3abc49ece9910fb3a0c423c3b11cd9124671f8490891738f424544659c76119241ace3708c50ec60038835108e38d41d88e44908f211c7294835906a39821d7ce05075d110e7018442881b380420644a79bfa1022003c93b094e001c6fd887d1c15001e0038e189277379449ccdd1126b36ec490cda7109b365c417cd81091335b4230c3031ab11106680835e8607205c181848908c2348467f844086070c0c6a6481799d21e866608cd4869331541a444b398a60d2220cc4b30832205c7e5441988323f4a259c4b30f42205c7e447a188323f42312c6251f1620bc7c046258c4a3e523cfc79f1f1220bc7bf479f8c4a3e4a37bc6f71f0e20bc7be46f78c4a3e42257c4af10663c82257c5df1e5912b625688331e3d12b62ef8f2a895312a44198f1a8953177c7934491892212a41d88e4c8953211c72d4491906a39a2245c48b09220ec47254491908e3962245c8351ccd1196232848b07623922245c8471cad119641a8e6488c7118c23283b11c8d11964238e5488c720d473143af875e118c43e8e1288c7001c7104443895e110c43e8e108887001c70f440d895a103443e8e0e881b001c70e44098952102443e8e0c8813001c70d4407880e12440668d2508c9101e1818d5086bf0d7c24584630886348a1afc3031a9d0d2620686f7069210241af840710991dee3fa8b2d0ff21fec3fb879f11360b0c30689210ef61e823bbc5ef0dda0afc30987768d3726bc4d5869b098d1e0e13b811f0429191e44d87828c830b2432386408c9f0b2432786408fb32cac3c887d8924f0b240488088924b10cc42b47dd88ba1092391c0010fb9043e168846f022a043a379c23b02321c8c379461f8ac6187a491c3830ac6154a48fc2c50eed1bbe16480b101111a0e16486ee89972cc42658682923b0bd44e089ee922f0b440b1812d021d188e00486228c6718cc596491588ba1772489c2c90b7d16862d08b2c8b8f00242e3491194ca29b452d42a385320a8a153c867054d131616884c4921f33f43718cfa901f036416480af070a078c407490b87d22d841f145b78d522f4c35744f784ce2e1413542fb88720bec27b85b69213061c5ba8188920721a40048a8d13d62c7a2b5c56b16611e1e3c38b2a8f1b1e3459547898f122caa3c5c78b16550efe1df8b2e9103000444048ff85f22c22461c005118523b648e8b2c91d70bec2db468585ca1a12470c98b165d237e4c38b2e82671c845938132858f000416348d793122cba31bc0030c6d234617a89ee8a13142459648c1924e2cb245fc91f165922c64908b2c892f125c59846fb85a2043a1e0c3c1165d0f0e1e18b2e878f0f1c597446785ea119a1e2c3c5165d14e61648088805f0b1401741ad835a2caa183c005060d127e24f8b30892b1254598449b89362cc224cc4991661127624e8b3085ef0bdc29c41a983522caa2e0c2d10df50d8e1b18b2c889f0bec58e436b86d62cb21b0c3611659104e0048b1e868f0b2432042ff80121702066c44f019a341467d86e319f90336458841319ce0bfc2098ce7116203341a38cd91982103437b834908120d7c426840718a62d4c62a42ff99a6335c17f8346819b32f40668cbe8643076414c827086330c6419082bc917b037406d82bc917720fc32b86aa8143027c05047979afa1e5c6bf447588ea0af245cc0090b810f3e5958791079d1cc659584c30e621e4c16148b794f622d652e8c0314a921364268c668827104c67745678ace3ea2459c5671f4d22c62098cf086930d2464946f78dee328a3c2c785165522be7c18a7d1f0922a608e808304290dc674a83711d2d229e164838b101d227e6e687fd1b9d224e77389b31dd122366e688031b9d21fe3d281d105860014160487d9c12219c703487b9bb637345ca8dce90f33a544998e9690ef19bc05887e680df107c5b3842880db01bc03681a690eb137c2aa4873965e0dfc21983c68fa7139c3e982c290e3037c13841af835e2caa437c85b165521b656d8ad7167d215e1bf842490ab10945d2841e90a72cc416b8577092d21464d789ab167d))) (q (q (ReplayFast.packedGroup 6 0x11345968a831695306614e85d0982f29ac47b4c15859e0ba2609cb2d15061864476428191ee0a0447a4b458c0a056c017470d857e0ccc3868b4485d30ba41634c118c1a303e33685968ae315c45954c0b84de2812604c57d0aae1552602c31b18031134037478d96561e44389878c97fb02041604bfb8e4206b25a7c4e7169d2fde57b8b48969b2d3447e4bf58cda1fca5f9c37705812f9e2c58554966f0a5c59b4be184661fba5efc79105852f4e16882be979f3d947b384cd1e9a3d425e4c88511012f0e04e8ba2978307ec0e586ce8f4f199c19946e59b9a201c6e745818cc2160231dcec71db63bba1afc4e70f4e18ea182c6670fcd0bf618282fd06bd15be372856e865b0cb41978184977f0b942734bbd9ce63a2204ccb2f01320fcc2dc4bb59afa06ec6bf44059dce10147744af1858226e401c8a388c1f2cb44988af083db035c3078bb503da113420f80d704f2099c0ab868316fd2ede34d88d1167d2d161b78b44975b2cac38a8a0d04621e2a0f6c0d703da07bc5d64bb5965a035c5da81d90c1d2ed613c84f716562a4c30c8a24975f2cc45358b8a975b11345bf841e96bb2d745954b9d88b6128a5adcb2b07e21c7c5ad4b539afa1e946bf460f973a035c13c84f71656099c3078b5315ee113420f815716fe249c38f8876975336946d64b9d8c1e035c226841f063a0c5c5bc422f96561c4c3f7822f0f15183e5968a79165a035c5ce81e50c1d2e7613c8b9d165a2d4c06b81e509ee2cc45958ba915ee2d4a5d4cba10b1227c42ce871f140a1fbc44d8ba583aa0b0a5d1c11f041d2e862b28554973b2cb45a980d703ca2e745418b2b04f213da5cec0d704f213dc1338b2b0e9e1c4c3c5822f15ee1fba5cbc5ef0df92e464fe8b84923b0804400856f123a2cfa5c7cdcd1016373a350cee70d423ba25c6c8e30d91075e0eb81cb11ad2e2e08f849c84171fb410587e6970f29a452b41ff8c6a07fc3644b85910e2202291c52316552dfe18e831705792df60f681ef05792de60f081e305792dd659688b117f612da5b9c60d11612dc613e814f04d1178653485e096df35f43ce8d7e96d338c416c8e3296c738c44458e328dfb1bf42e04b6195f219b4359820b0fd92d7638f8a7b07e22d6e0bd878a8c1f29e413e84f71656183c54983f096b32cb422e860d0a112d0e3fa8b4296a707942a5856516612d3e16187d311122d365e488fa96972cb422e861911612d263fb8a74968f170415f4b45857e1bfc2e048998586131c44c89a896871fec59f4b419d962cee76f8ef2967306fc0c0878c966f05a41324b3580b2273a175c2eb058d2cce59684e7058622644604b29886e1082593c5ef14ad2bc65788b2c964b29ec1f84b219e8a2c7e7aa8f64963b20cc3cf85a51296116c2ec84a296371fe41614b19853e2cf258bc31d062e106a588c425174e1082578caf117f62c1a584ca6911ed2c1e596860f150612da582ca69160723dc5fc88f895e32cb43078a8311612bae32683468c6718643194adf8ff21fb2568c7f90cca1fb2566c9e715992b3e00082be959b19b430c86cc959719241a34ac981ae10dc2124ac784ca2e0c13545f38be60cd2559c7130fee1fba558c23304521fba368c6d717b21b42556c8f5034623f22f6cb2f09a6131c32a85ec954b17fc36e86ac9547131c161888911c12a8636d86630da52a7e0f28a9d8ad2152a54dc4f50d312a6633483468a0b14142744a9793aa180c54ac65710921a9a549c74f08ad2a4638f866d15fe1f9a523c841148d15ee2bd8b30951b1c845024a89837a068c3544a7d81a2035415e4a758e2e1fba338c1f10ce129965378a4994c6297a523c735107128e60c38b7703190fbe59782d507de0f1a402c16f02e20f4a3ffc4e7100a1ffa518c1eb03d2251a512cb2b150e0fc2508c5f706691d163a48745057d05660ac82bc94070a5c138476391da22c412c87628e771cfc39d82be8bf717ec19a4683872e03443414a018e962a0c52a49fb8ca61b6c35545c98e2e17224f7c2c309ce226c46049ed907a27963a0883893bf19843fc895f8fe22f943f6467181ae257a23acb2b0ce206aa239c47308e9274e59789bf137202642dc42cb85960b1a4e7c03301aa054401749c98236062a4e2c58d0a9207d40f982bc938715940f4854a93830b3c16349bf836606dc0e9412b82561bea4dec501023e26ee0c18b81030926e60d981b7058126ce23c89ad8ac615524afc29704fa053c138468381620244341494f8d260d1a4a3c323064a0af23ffc56f0ffe139a126c243049a2812127c24f048a28124a2cef31dea185476d8ebd1d8d24fe79f8f52927b3cfc7a744a99e663c3c254493b9dd63bf249ccec31db924d67618ed692433a6c75848ad800e3a1243fce6f1d0920d67378e8a894f129c41a487d9ba6379a435cdd31bd921362308dbc908f36a46de482f9b52370a181c3031b31033e0678d74902f356c6ba47a1819e35ba385cd5b1add1c2638389471dd91c1e23189451db1118e231893f1d89118e204893d1d6510261d8887d1d390ec600388471d0d001e1d8840908c6001c71c43b1876239c2204c625081224ec6ff46258bf224e46f445f9891224d46ea448988c224846df446188c221346d54461860620bc6cd430385ea12246c242f5819e11846b840cf88820c0c6ae409393a20bd42fc40898592) (ReplayFast.packedGroup 6 0x1082106c11f041933fe42d87c3148d33e678184ac99ef27dc4f8854a99eb01640174cf381c6106a678ca690c0623d2677cb2d10ce0a745958a830666185c3b14caf92a632ba676ccdd01c62c42675c0e3057931c63088c7098eb184463a4ae3964a0b0a227cae3089d33a644e8b5d058533964338ac6995f0dbc6574ce38a9614e466f4be783e22f9a657cadd0f6632ba670c50b057d337e23b8479057933764d689b308ee0af266dc5f10669262607085388a17043408487af0a150dee4c4898a86f30de41bd8b3c8c370bd4181863f176a35a202ec05d0c362caa66cceef0427320477f85de80d301a4035821297bf1aac5e286ac8f271e4c5ef4cd78e822104668883899ab217441c4cd18f821efc15f437b9d2a0dec74b43799d2e3a541bc8bab90f22cb2499ce9517563a5a1bdc93306f62cb249dc93b0951333e59e850d037206aa666c54b17661542458c6191161332e3a889f514a933264638a6b14bd2d560c68b5503152b2e3d8866b15950fae53c83ea998f055c0ad82bc998b29ec465c33314a90c7e18f88cb1659330e1078067042933066dc889f1b82375a629c0e1128d2c863cf8c7f1641204e7b2879e8d7f204c629418f836e063a11dc23b0d7d2fae1c485690aa92a065958715150e1e145f587888f232cac3c887130f1529c65388a8110a132fe33587c70a3521ee6ee887b1b72370259cc8f705022ce41614cbd870616343614cbb85ce0e044e047378c2e1cdc2fa833499731b945c782c2996f036465b4c9789e2325a65bc0af0a71328626a82c1143e3282183c2e3060d32d663f8f44996703d4077820e951b2a3437d4b9997320f0a658c6530585022e0458b3c995f2be45694b9f87ca2e7c1f1467d831600fc33e4cad85aa0b02655c85d0fcd2f8e5078be3141132a641f86570d4d329e3dc8add15a532963e18af715a5328e00183ff0581328600182c2993f228c4404c9d850a083a64dc117092d32665348a60851b0a341074c9795ea2b4a64ac289022600fa556c12103110a8647e8aad05420b0a275c4eb0a09324e0f884be992327544ee8b2f06fe10a2647cd7d1afe07240e882c08e4f1b6c393461d817e0b022edc5630bb5017602e861d1659323634686aa99172cc4279885299130b4c24a4c87823e321601b820782b60612102c207040a125a39fc56517cd17ee34a873f0c2617ea622c569077d309e17782c296e327444ed8b3e96d32cbc56e8c26963b0b646228880915f22bc58e498996e22622254cb6916e212a237bc8af0ded177e5b885de92bb12cc4ae44a796c6129a003c4b316c60d240038e8a88cb2d8c23245f989660d242fc8dec89172d8c245497596c625d219cc4b30671033e1a484b3019d033625980cc88c70d245b184b308c63b5a1d8c4b316c60d241d848ad869212cc5b188ac909b12cc1a4884c891312cc1a484888e0f0d245b184b30e0d10261a484b316c6102475847a1869212cc3d0462589660d243124c83869212cc2fc8de6860712cc1a4830285eb12cc1a482f4888312cc1a4844085fb12cc1a482fc88c312cc1a484611b8525a60058968906722bc4194567915e159a3cfc8af0f3d26365b4898c93172da44c544ad96e212b2257cb711e1212ba640cb691e6931fe5b48f3698fb1a3c34882be9117276c22742d991160b645974c7b825e1bea63cc83f17f100fe0c2803f0315059e0b181670579136e26d8a6b0b6531de071847298eb1a243a6833498e72cbc15f8c67110e1b22638c6890e9a2842637c16f02e20af2365c13f0c161b2a636c71f14f6093a635c44d083d31a63df87c11656216c38f824d057e1d140ba83f097f3217c3a58838970b22845c248df91be2fe446b4c6792b2256c15f4c658a2204b40d34c63965e0dfc0e985b898c32cb430c8a8711d9317e6e6824b1b9d317658a84f690af10dc42b45bd8b1a16f262dc15708ad316657b871f0fdd280658a8a008dc733f43718cfa98af32f43468cbe8c772cbc75f86150c75315614b826c847b222c1dd809f0d91025e04b823d042d2f0e2bb8bc298a73a045968ea31d4a31461b88e89189f39ac7394c4d9d3e3a841b88e6b10fd2fc63f48bf10fcd312e53c8a0511423122182c85d0f820c12624cc45188f0cdc52a4c45918a232415f4b2794d22c9a621c6610fd50ace15982b51419310606b827909ed30fe2148b11062e29f24b3c8c714b516462c88422880f11341bf83de801712cc4b3800b176a35a2005c40700152da679789f71e6112ce68e81211a3d0d261a4860509652d8e5b18b69165d2dc678689dd1e152a8e5518b2e8193032414e8b70987b057461dc50f09d130e63cb8d56986f047c0c24c3595822ad45024b2981ae2ca24e4c1b31391026604c83ef0581289e5158a27141d30ce337866d07c530c657b89f115a5302e441889711012c966058a0c8d9f2c94595450b857e190c38e850a8d9b05ec0d286ce829305240a386cc83471b740d186ac985f1b742ff8aa517a32f443544adf8cc22b7a616c6df0dc22cfa615c94314c623f2614c6db0cc21b5a613cb2f1116195c3644c25858618343654c23965a2cac541861906661d8a610c6db0cc21b4a026c031009a00ba5acc44d165a11742738b5913dd307e28884e897c327c457b8a790e2e2f845064c1d91f623f43028a6b0309244e333891298372124301856c9697)) (q (ReplayFast.packedGroup 6 0x1c5411984c29c1f09d46134b1b8fee2c6a706c1150df5382e57f8d1e9c13047c2b2849688cf279c609440988a217721d8cd931a9a315c1d889211266102201ec041007a119a703c63d1b7138166ec8da5108d181e4f888b68be7181c2f9486b90d61032701c1150a02061222cc1171ad9020e05f808305810bfe22c82fe9c03047c6b649339cfe24cc740487b9f562c047d6434f9b8e21ea125c6ab178e1aba0dec34f037a300c47d42478496091c1604dff8b122c0468f4dfd83ca25c26fdc74f02aa2caa6e8c1150255365659788891ba1364e6c981e71b2937e62b183890a9537de1ca858d1b79176e1c485da9b7b36f42a44b7b893e2dec24d4de58b1a36fa6f0c44d1bc218645964dd59baa37944ea898e8de732d47aa45e594d217920b0c74b116d05660b08158842f1bcc10b4df590fe21f643e84a6811302c41c280888ddf0af406984bb0ddd085e11d82c10136085a5b2c3e716ca0fa26f9c25905562f8a6f6cc570dc6186a6f4c29901be2b1a6f3c5650429025e08f8096971711c42b28b8a9bcb09741588be2812f0a1404b4de188ba11345968a8711362f8c15588be9bbf1154065842685eb315c67386e305e9110662b84409bab094414a8be28bd316342f44dd3951e3a326e8cb2f13aa195c3994b8b966213d45c54dcb919a233c15f4dc9857a370e05883de9b7f11c41ca8ba09b7b2ee42a743a987520fa23dbc7b50f6e0afa6ddc47112e1110637184409b0b2cc42bb84f5023e35ec239849c97ff149c2268d8491b7236c46e86a68d9b1d442e044c394162ffc506437d9656182c1be84c3057e19a43664d1b823e2cc2548c86315210fb613b81e507d9309e2178d1a840f00cc10349c787fe271c6134db5881a375c6f54dab8a8e099a6d4c1e516d5369e59881e508d6159466184c9175d368e31d82129b3727f44508d969b3307641364c8984ee2cc408f8783007e062c661807f099232241604d91822a125a097cb2f0cae3642087c12f021d103663f840c894f31fc253444398fe110a4b9cc7f12e50ebe63f83ae876331fc1d848ad98fe22b2204cc7f0811365e57b8d1e9b232cbc56e86c8984f309c16042e185c20b1a03cc9f114f2297a03bc07900ee062a6c7c29704c9015606e8055005d363606f868d1599157e2af88ea9b17218c38f866117e101961f4806507bd3616219837f0855280e13b8a029b072bdc38e8b249b032cb4284860d13dd2ab64ea86030d4d1afe74786be8e031c045564d7b823e09dc5bc8095041d35e6345883f107135de094810d165618646964d7583d60e7405789269753376c43d889f175135c658a83950aa535be2b28589072a07942aa4d6d8aee083a6b3ca6b13ee125a6b2c6111a8d2b364318acc9ac715844754d6190c61c7c3f94d5f9ec63cf449e4d5d9ec2352e7ae8f5f1442352a5f9ce951d2e03e45f94d5b827e050c55144d389a62cba658c0050585134e65884d28f7b184468a465f8e9e09dc5b546418cbe19023ddc7bb0f7a0afa6acc86704d5355674a86e71d2d354e433885b0a31354643386b29a9f1c742e04bc58f6630c252ec52309b229724fdcd13178a27ea37ac6f50bfe1a9263fcdf9051237da066cc7f019a2e246b940cd819a362a5c4cd7d1afe35ac5c48d689a9b3ab41cc8eaa9a973d7446f8f5e8a47148c6a4ca791659351e3488a10864309dc06f815d0641351616a8494805b00b4015c02b0319350e433885d0ba13506215843f08622cf269fc38f15391a563498695057d34f60dc81b5167934ee325834697d3297c5f48a549a73106c66f86fa9a6f0dfc2268d169a6b355c40b8d871b122ed46b4870a8c43035c13e82698c4209a2699c45516fe179a68bc30b1a2d34c65808589140934be57b87b316922c6c3f74d2d96560ccc3404d2b9656186468a4a0383b2280a694c85d0d161b4a693c867052e1fb24f2cb1510ba1a2c4f24d25962a0cdc42e8d238d1620e24dbceef1de2224c76989348b4f26dc2d34d2194f61e4c39c878e9a3f1c7c53d8a049a3b0274107491f8216247a39bc6ed0e6d346e21c8b3c9a3309e406b82669a2f10cc2144d159656218c1f84d138ca61b6c3564d1193ce303a5afc21516be085a48fc5ef123d1c1613b8704972b37341238dce878b2cbc1e28b5f078d2dae1338b6b04d925c62b28ccc92d725c44b58dcd1b9e37145ca8db89a1f337c2b1855283f71aa40fd86a69a1b09e4675c1e504e132ee008801707a60b9c22683de98d7045c48b498d99ce315c17e498b872631aa4a6ce95129a3a5a48ec809123912be257898c88cb12bc4c5440d881a119263fc0cd1b19263663f898c8bbf31fc7a344918bbe3bac780448b89162d8c2488e7c9903122c73c4a8f891639da2efc5df190112b678284ac8a4f0384675452394f6149c59545218a422cb4547852293df27bc5964ca186320af42398cba98f31a2c63c4c15862e0e1c60a46cb827a1b2a5c2c8c517093196226830b084d05960b28c64972323345c84a938e962a4a326c7b70c9a253a2eac9f113ee175459842ed88da0bb44e04ae58af62b92638c8cf18e1142e094850a91bf135c650439791be2cba0f7c1ef01c20e5c3774b2388da0e4c176879485b70b6459182da88030b64200481792ba205a685c86710ba09a2684c86705322fc2683ca690501341606f84249a070b1c15e4d0181c6) (ReplayFast.packedGroup 6 0x75e74a83771d2d04166268e28820309dc04681d9072a163413480e301c23a2c59840af8db6075c36b408d8486148c72786cb1bf6055c52d8bb1184229ac72781e5072a2cac38f82770a4611345bf830b06a20384212826b13aa219c07e8b3116b6047c2b28495018e03c4294852f0a62104422382ad011a04040828085088a025410c408d854e32dc057880f011a0f7c1f38b01018202fc2078ae2984334ac5964bb18d9637ec2918d2b0d96055c1ca8b2d089a17742938e9b08ee2cc2207c9cd081d1b2e0f28243165609dc2918da904da099c61380e301c21b2c5968bb11d520c2c5bf862f05a2044c4ea8c710316063415f8a6b0c0a14725d8cb2d089a0e5421489dd1b52079413b826d184e099c07080e31c9e0e5459585231d522bdc3178b311d0e047c51c8cdf031618146a68c7114d6147415f46cb965634ac59889b70c5e366c1994243918e393c0f2831f16561c7c2918b2d089a177434680df01c603844318ea91b2e2bdc31786cb16561c7c6cb862f048634b4362861117611b2e121833318421b2c5714eb596b62b8a759c5950f8e05d46964ea9936e2cc2613c0fd0a463aa2043c0fd01ce021c6134eb184ee053c5aa4eaf8552001465c4ead9afa35fc64782e51c693aae6438cde9bd736bc6f54ea981ce021c702c529054e0ab42984c8784ee321a01bc037030908be1178b2a9bd736e46608dc11c0902ae1f483e505c602aa30ecdeb081901961f480650c393a9e6698ce70dc621322a6c9f713e2153274eccc31cf1018602e80609d370b9c16340f18afa03c41f444dd907e137274cc57d0ab6153a6b1c2871ac53a4e0f282771662159408f8501092e062c23c84771d23065c29382709d17337c5d04e879662159408f850119be125a742c57d00c9189631284a695c72eb45714e8393ee39f659885011cb52c7e4c88cb510f72c7c43d408381060f9a73dca6b1cb5393e4fb89f11c9d21c613b81e510e139e626a84d70581306606f8c188fa7139c3e94e778bfe23da6d4c2771b5126de66f89708fc73b2476d89b70fc63bba738c695057e184c19a4e6d93e22c547364e6f93e62e12736c741193139a637f87110d9907ce0f98dd0940f1c5c5108a068e471c8c15e4e6795ba2f12732ce591269326e59885651935398e1ae82c69cc3051c15f4e5f857e1936334864c915b22b41d889211cbb0dc47354e5b9c122cc2653c9f1162a2bd46534e5990fe248272bc887193d395657f8b2b19d2347a729c1e51a3139463d787b1057d393e6fe8b309c9b26c41cb4e398dda386a5d8c5950b391c1e2ca8912884310845d88e3886930d243838ed3112624ea725c0050e4d392616887769c8f045c37d4c13969609646094e458bfa1b742db4bc9912e2f2264cc8c7193127963e189e48b831c642e04b7b96f62cc2398c3cf16560b0c30587309c87037c2044737820e1cda25fc395097d390632382c284e70a4c139826c9a771f0469d4e379ad238dc59544d989b22cc2611c45d165a2cac199861910c6170c39686610dda308a71fc1990d5510864ee84209c7b106c2a44e0b914a382a69dc66b1a7521c614e88709c7711742288c249c6f1e8471b4e3993ba108a717c64b0cd2253a5b1c56711662d8a5d2c40505820ffe77383ff1dd120560f48e2e845f08bc40a8b25174a1f9a71bc63f187212a2626ce81165a39d47448c4c93d327a42094c2598423092651c13f18492f667738ee9080a328c3504a818c96244a1becb2b0c162f641be479d96561e74540426f84de364a71ac79d0f4a0b0a719c14302821c9c36b8bcd18410aa66e682471b9d04de4508332826701ec1538133026e0aa25eccbd90dad38c63048cdb866e336c15f4e2f82261bea716c7270d5538ae57f83ea953b0e2454e47d3960617fc3e94e23898e263a1c8c37f07212a3600088a3151a149a70fcbdf0d5a37b630281849b6f388c1614d4d85a21c6c6a685269723254c4518b90852309d4148826c942f285c50e8b3e9b43387c15f4d8189ce36022e4c6670b91364e59684b7179a23026afc275052609b26a6ca0505e60b1a508c613142131fe3d8891298af24ec1a487e38c2a3af23f0c7e30fc228125b1c5a50bb22e72391c4bb0e45252e7a68f511abd22be4a585d88e130454293461b8df6149a26ec657152e38940c244d9823e136426e84970ac912ce6c98dec8953364c62b861a8693353462b8d9318fe12a45b1834909661c2477e487b90f622ba490cd4d1241001e6c98c5718fe001a2fccc571b2617e24becd4d12f9178e6a685e2819f315c06744639a9a315c6c98c7f08c522b662b8d931159213662b8d931099122662b8d9309111c1e6a68d9318ae31fc38347a198ae1e82312cc571b261892641cc571b26320a181cc571b260c0a17ecc5705f918fe6c9863e88c3364c62b846092d3364c4b4400b9b26002c6d08db68b4b21ec2d245d990f61762714cd4d1d69367e6c98d9e9b3b364c6ce4e279a9a3ada141cc27167a112421441b5850606d40c54e2593aa18143534e23965a226c4f78bcd096d388659689e70c1a2cca70fc6430e3a281270ec4e716e9386e59689e70c2623b270cc5ff0bee0b0c3218b24926f2cb43bd889b179a278c25b89371685155e2ab857d0aa5385e4528a0e9727154c5c9854a9c2b1a2c39386b096db10845b684289c27115406f841e9c23)))) (q (q (ReplayFast.packedGroup 6 0x1c9c34386ac931b199c61140c9931a11040648cd28a63084c7b28f410f3e3d442b38f610b4a14c238ccb2b10c61c622e1c8630b8522ce48583e9186611742cb45d98ace1bdc2d288b3090e176420c449f9662127c5bb849891d715ec2b186c88abb2dfc080443f8c262cb2147c4ff0aba10fc14788ea9db311e466f8b7f139d37460a68dd09257222449588fa9daf190c45a4ed5962a3292768c9df16920b0a2e2c8c7063e17125ebc44d162e1772198cbd706613b3e5808af71d8b0e546de4ec385de2fca37acb1b0dea2d0a760cc2d04951f7e7ae8f5f0c02135c26a87de991b28e4598426f913609bc5074acf959e149a4e2cac7051232320faccc704cd07ce0a681f280eb0e546fb89c503ea01d275dc1f11b793ae626a849e9d6f2d0c4f1877a9d53337c6fc449b89362ee424a44b399a6355c2594e9f99be1e52749c8a118c1285650a8c2c9c7f38fc3534e859442237a73dc28904d902066ab8b2b1ad62ed4040445781ae115a719ce8901193816463831f18022cb22b9cb31023e13fc2b984969bdf37ac31e8dd69bcf10c469e8a389aef26e451c47198e3235da6e4c46b1bf901966e48065166235ba6e4c4b100c900c61bf830107d100be018802d005d09be155826e88ff079423f847d01e1370e19988b49b0f39ec52f4d758b862cb26b1ca6b11552e766f784428b8b17142ee4639984a1c9c31c491d8872358a37cc11f1bcd13766c38d9c873b0f4c6e443678ab615521abc11318f50abe2df8d7e81e3149c13340e7873a370a046ce9f1c51020e40587e880cb020c291808d00ca039c58a8e4f1662047c4638285115629ac72d84771c0a00cc0c281511739039e04680651662159408f8e6f118e020c1428523196e0cdc1648e4f0117231c65b8dfb047633241b38cde81031c2c31f4065811a020c1428523165a01946fd8df51662047c2b28101072a0c7418b8cb7162a381437c897080cb2cb404680830a460abc18f835106ae2cc42b284dd162a0e5418e831700ca29ac45589f7123901961ca8b310aca047c1428e5b007e062c24a847919be039c04080f1187e07ac0488065086210fc10c80fb0115137618f8b310aca0c741ca83171aea2cc42b2811f047613740688cde9c0b0e542b285bd08f2337c53e81eb0122249c6de820f043219bc58087ad0ffa21743f64df5863e04026bac9f713e2247667b86f99386247226ec3951662047c2b284dd16560a14455823b14d6337c37c803f092a07ac0488683124e019410782190cde1eb43fe8b011a161fb252dc1e9123b07ac15e44dd8e9631340b042af965a020c080c3951801034e4dc8e851a7902360418523011a394c6fd814f1a55023672781e501060a14291808d063e394c6fd814f02b6055c52d84bb14d62cc472d811f0aca11dc66f849501a635d44938091018e09ac058821901fa0214702408d965a394c0ad815709763002041c395010602344fb89f10ba502360468b31020239bc04185230aca0e547198337116a2c540f2854e8203020c0468b310aca047c2918101011a2cb42268083166215941ca811f08f20abc1a88b7f07be07ac0278dbd162a399c13b820e855f2cc423b8479165a113429385dc820335c445a8df50475020e0468b310106393c4638565023e148c4558a6b1cb6125429e8e6f118e16345808565023e1a2c42e8e33066e284466882bf04ee1c746a78a0d0fce1fbc51086610fae330c46f4083811a04045988565072a148c59682af063e0c741a8808314d622ac4fb89f119ee270c26e40838aca047c72d84950a7a337c596844d029e1a2c2b28395023e09dc04142af965a02345988565072a0abc4fb89f119ee3a6c4e181eb1d250abe0468b31165a11342ee811f0a460abc4558a6b1cb611dc23c8526920f281c3e945b193ea31f446389d50c860cdc2fb8d4714b2305c2d88907161a2c4c4978a070fa6194c0fd891d0d5a20640e787ec8fa727543e944dd83d62dfa041c03f09ba083c6618215009e020a749c2bd058a190c719c7c1150122ae52d8bef14bd0abe2c6885d160223344678cd11502372c19b8da10e3a353c17987ef164a1f5c115840307f60abc4554df5919a233c19b8cd11501366e73c8f5e9ab3114445e88549a9b18fc6d74cb7916a31366b38a588477297c5358496816f02dc11d454d93920b02080c101011a2cac3a5839503be16342a688b7162a37dc5984c2783b21e0a610c63f108d2ec61bf80ab83a602aa080c523020202325cecb2b0e9634aa4e3c1eb19bd1dce2268d2b1659103e7738ee9080a103a080c3951c9e0402117c45101be2152080c1e51656216c3a5871f16b605844188b15045e2c046de8b30811b09dc046814f020207644e34101811a04043b949c7852e09b2407c717144218a23b9c14f118e275413b852303ca393c13684f710ce065c34680e301c23aa45988e93023e28e40c586051992344c60b8abf17c2139a365c6611c6514c65ce86f7088f22cc2ec4101811a053c5968277072a079413684f7033e038c0708b31023e337c37d852716fe3a6a046c523020237ec695808c888b0b240708d59068910466fa892086ef1634745408d965a04040ad815707a602340ec858d06ee3a2c598440f939a271a1bbc58d089a038405885dd06a20f7a1a2cb2b06661dca156c37f08510a9e06280e70315090e28083450309) (q (ReplayFast.packedGroup 6 0x3f426185b1166215940ef89f113ee333235cc52300ca03f426186f5162a1ae237ac523098603f403285b11662077c6fb46b9918e39bc6658e2f189116c65988e6f114a231c4ea8aff1a762a3419b81090bee38c408f85b10aca32dc40d81fb0dea27dc7418d67120e127a2d8cb3113aa047c19b8aff114a231c35c8b31023e27dc2b28e831c12359c2d846b99156283c50288c313aa2bfc59888a5118e22d44558a0f103229ac558859b0d71230e535822903f61ae237ac8ab141e281453582291c8212522d8c5b1093d1ae616185650c8e1252261c0fd19062c5426189f716621ae40f389708d731ae42618b31190628ac52189f313ea27dc07e8b15165a2754032852315fe34ec32182c50bee16dc0fd8c33023e1594741849905020b0c50382f3199a07ac0f484df16fe340a35cc4c31662320c5158a4313ee03f458a8bef00ca148c40c811f0aca3a0c24c86b903be333235cc9d515fe34ec32185f71a8e0a0458181810b360b0c10589a7140d19e650b8f5e8b37194c33286ad04021fb2261c0fd190620c429180fd118622ac5988c83162a019446c8cab0986077c6fb44c3845a298c5358b31162a2c4c5f78b0d15fe353c38e812109862c942cd871d15fe04345898b0d13aa195c65486f511b638622cdc3fb0aca166c24a8ae7143a19e46ac85ff0d7216da6acc9d5098e0b0c32981fb11e2263a655c8d90a4603f446188ab14d62cc40328e5713aa34ec15f82c50bee32a4353809f023e15947048cdf03d609dc1074ae58cda32aa46dc6651ba9236607e88211905196638d84c30cb2237a461c0fd119a233c668852300ca03f46418b1517de2c3471788c311b203f44108c8291b3233c46682bf1662047c1168aff1a9e1c7459284c307f6166c573867915ca194c1618e190dba16da366c87f12423b22116c711098608b436648c3919e233415f8b13161a275441f8657195222ec73488db0bfe23642638ae515c230b4393889d1426230a66dc5650a952b964ea86a711b617fc7114679856e2b9232ccb170dc21b7c32c8678990703f403285231906233c66d8d3b0c85336e46688b5066e20ac7174c839662047c2b28cb70ea6320c69d864299072cc408f8565196e1d4c6658d3b0d050b7e16f82c6986731f40bc8cda981f0e546ac4c038e3a38aa575c66b15d52a3657f8a8c9407053c501415182a2053415e44a79906129a43dc0d710f609c24eccd9b1eb9113e4ec844e951b34ec6d045f9874217e23f5c85b0df71eb441c45f989be337c0f945cd9bae21aa206c38918650a9e1c483d883c717e420640fd81fa078c0a78e5281fb078c0a780fd052e342207ec1e301fa27dc4f882a7166115ce47d8c0311e508ce57f8717098608cc3f542a7829e09dc5d181e5023e15940cf84f70a961bec07184de81fb019457f89d503c6053c29182771b522e8c0f2886701fa065c149819f04ce19b407080e30d1a0a9c0a7827703ca099c34680e301c219b45d1819710ce2bfc4ea85231662195c5f88acb181e047c51c8cdf0e3a1c5c0c58605151a372c6118a6b05010a9e598811f0aca28e466f86f9054e1bec10788750c0a15cc074852709be027c6898b3d0a962a947028b7f05d6213c2e68aa29c0b2cb446388a504de173431c4df38e3a1a0a6eac71d0f5e1faa6ccc5651a2f337c2a54d0984ee3662674cb2d114a38e2607c14f1746047c0cb8eb0974709dc0f2826c97232eb472a4b178cc61a124d1cb310ac60e3c67b498b8aca2e8a43dc1f7162e137c03740838cca020a28dc27703e2159437c851b03e203840718cdf0aa2087c2a5826d02ae137a434c99110f51a0e6e58e57057d173e43489e887a7275453383d28a372b1c133821f02ae056c26f8eba89a7337c72d44678c7e20ba222c8471d5a18fa14cc29903e22b1a1e9c84b089d0a8e1c48d1683c701944d181e31656148c674862102ae056c1e98e0508ce30043418b7e83c7268c4f88b2b00ca148c2228c0f0e3e365c4d383f9165a037c13b82a303ce078c0f0851b16fe219c4c58cc70ba1111629189d5165631c477b85cf089a2e444f88af5072a07c413b844518e23bdc0f8839501c603841bb8b30888b2b1c2ee842504ce219c18b8dfb175a331c45a81ef088a2a9c04f83b90c1637542694ce996563bdc38f88630e9a18443404c0f83b237a2151caf513e228144ea8b9116562b1c5b58867054637ec2ce8cbf1a5a2eb47788ce90bee052c32982010d592d765bf83b903dd268e03285231c9e2cac4d1845101be2bfc38f8d1f1c5617744d38b2d162e2b1c4338d09054609dc6d48dfb16ba37cc57149a3934607c46fb8b3093472a445c68aff0e3e347c431866d03ce2c944d18c0f0fd209dc3058e110586202c37c8b309be72cc45b1c80b0df119e636f87270dc21c5433c84c2917f1e7c37b8b628b9f27c457a8b2d08ce229430c89e707d622fc38a871b1be61c9c2e74efd996a3d047aa8f511eca3d8477cc79f0bb13bde5488ef18cd21652776c09119bd3a860f88de88cd32bfc45189f31a3d173e46986ed0d0e19a42e74467965a22942334b8d95fe19b4431871f17e12d067138b4119f12d464728b8c93c7062c5a881889397278c4e58b3e9a6b34d46ce4e299d4238a2775c2f3073908be1ca822e9dcb39cc7194ee3913e375a76ec37f186710cc213488b9616299c425888a9847) (ReplayFast.packedGroup 6 0xb0a5eac4d900c9128627a811f0aee1282243c9d5025d1066243841890372cc4235856503ca206c24f4bbb8b1a12ec2aa44578646115a5c9c57b15ba2e4a389c85b0f5a1c4a5c8cb3108e213d472d4b8b8d1a0a2412544578836115a32ac48309021952319cb2d13ce18ca5b6cb2d114a279c6304b678c2e351a4cac4e71b6d195629383ec8c6b0bcc4ca83e88543195472641ff83fe0a8431a49ef965a139c4f7860d0a112d1e77784ac9683149c2c74b1d852e342257ecc811d192bb67518b40951b3b0c6aa47138e261fdc54647238dd21c8a573cd8116590fc6595885b0e9218441f847458e8a2d1a07fcdb91b4a35a466980ff165516ae2b483830b5512ce13b820e81ff12cc42380fe95673a045968e7510fe3a24735837101192a8e0f285ba95431c7c59244a395ea385a22dc45b094505d60ba8786953b149c50140e78b1a039a2ddc3830b752a363f88bdb15651e6e660861c8f331e643cd8b3e939f27542fb8ca8902b2a745dd89ce8dcb2eec2a540ff90fa1b9462f881519fa33ec37880ff000a0aa23bdc77b0fd9297617e870a942f3a34508cea30d3927961c4843316d90e7e1cf83a10a4e07d24bec39512f902b60568538939f0e242dd49c7829e31524d3c7ad1af125f62c4854892eb18644318d1092e7053c5d14871829e21c248fcf431ea23d9c3cf8567090e106422386f71ec23d8c2668f3b12792476735887e920f0e0c18083e491c31f7c7b248db9b4a36b44178dee91b33b8477948c395fa27a243fc835011a38a443c884b9d0221fa2eccf610bb1129e6d2848910fa381c253482d97aa2382413c68f1a75206e2528550902b355c43e84a7171e0abe1578d7c86af055c1ab47e39afa38d46bf47cb889a1772078c277102a03c2174c39f05d11f26085810719dd1eee00b80131a711c1e09281070e0d1ede00a800d1af51ed642089e48e6f27d43da8e688e5f23243448a108e1b079468c46f588de0784635448b92e6122a1d7c3af09151bbe4b989748b4b0ebc4ba44878b4a121a22dc5a508b51a8e713897c8d3f389c766469d9c4e3b2a066c0cd1b3d110e6f884428d2736246ce437783be0dda341c30b17fd19665be86ee84df09bc596464f8f761c32063c753018d0d5e0ed83568bf729e473645f982121cda2d8c1df1bc916660a28d5a8adf11ac6b745038e923592261c107123d126e0928129163911b6234815309ea307a193c31f064d113e425844e83e711e40f944038a0624720dec64918fd06660cc81bc87f72e2c598438194d629721bec46d18290bb646485fa82cb059459542c787020bb202fc05d00bd03f609083fa812f0bcc201408b8fc618ea03ac09701fa01d429188cf16621d4c08f8565106e32da03ac0fd012e20dc07e807516620b1c291806509860df4164828503be047c2b2808b13ee27c42c6855080eb0b1c07e84c309362c545968b31072a300418e80748937148c03280fd012e1a4c1be42c780ca03f4163809686fb190c2d888b4858f1a4c16387bf06bb190c34142c795fe1a4c57286431be5025e261852300ca03f4163809706ba0df4084810719d1031e595861710b61b3a062c0c5018e108a1becb310aca047c1428e6f114a2bfc6688da10cd6193c0f2820e86bb025c261835902010b1e032809701fa148c163837d161a2c4c1ae442389362cc21aece6f114a231c4f38d931c3619341ae88ed12621edc3218e691c42131c33186550e5e26a43428aed0add0df6163806501fa025c73788a5118e148c665835d9c36397a163c09706b20404261409789862cb404b89f116620e542b289f71386152c0f5855c851b0cdc6e58a5884671f04335885b0b3108b638e8ae481ab0af4731806e81a32bfc5c8409781fa025c41880970a4603f441588b4812f148c03280fd09862cb411987c9162a2fbc71785f9045a1a74094810901fa2c4c5f78b0d0a4601942618233107e20643e581df012e0b445b380d501a229f426f8b7f187e0d7416384771661025e04b84550b8a22ac5988a6b023e15941468cb3063a108a04bc83f03be1a8c34f883b05120b44094810906fa29ac531828d1cb62cc4428800d1db2047c2b280970df22cac24a82410cb10df64ea86b911560c7c598811f0aca32cc588842309be11744e78aa106fa2a8a34ec69d05a203442ae469d8d72148c116869d1662206c37a469d8a4608b44558b3110361a722fccdcb0d062cc41628d65165617e403a8c008deb27546ad86f51c29206e04f865703be0a144c5469d93aa356c70a85ff11ba1a7203ac31700e91f2629188b51c5e16c2119cd3b0466079c3d687bf1b961a0c14288ab058a2cc4535811f0aca396c776820e84672bfc119871d15c908ce69d89d51b961a0c45582c50bee2cc4535828d01ae1ae4119809f0cae047c2b28e5b050a271c10742338f9219b411947c99ab6385237ac5ff11e21a7235cc389086e2c42146cb31107e047c2b28e5b19be07ac048828c8b631d443a98682898703f403284c30d1e1a4432186830a461d4445a882d104e1f2458a81df1bee2cc2261c0fd09861ae429180650b622cc40f385650dea27dc4f8858d0aa11bd635c84c31cde03f4291881b162a1bd240dc0fd09861ae429181e700ca16c46fb8b308f97148c02e8b5706891f26291812915fe368438e89a70fcd1bd63e587c918911ae635c852300ca))) (q (q (ReplayFast.packedGroup 6 0x27d453d86269957035c35c43e385e622941f14a0b9956187249fc447128624fc50586f694e70bcc4e042b78c52281415b8a73167d340e1448841012a056401f44b38e420c1207ac121096503ce07980f5030d33f659884f519f736445984c0d8e4230d25ccc1ad0e4211d442e8bf08dd72cc408f86ea92873d347a18f5112963d9c77c4941981a295a155c259055628221c6c94312820e323d7c28904fa1a9a2e0c7af0b810ea65978b99078101ae6d68dc71751019e035806707810e961d283a899df0c7c2f34cc180ba18641e44cb78d1a107a659c65713aa263a658ca6b14d2062a657c6ed1ce132ae220895d1ae613746d784611dc6078a64fc56508d6152a5b0c85d16c132766168d289907073c4af4c7f827e17fc70a46798cf23d72635c0911171319640087fe989b025429c420d907e15dc04d8289041930f6144811f19852f96144811f030923fe1f2845d11d9236e0db805308e921ae4638a6b09ea01e23f9caf70cc21fca31fc86d11fd078e220895d1ae61374385863f11b6369424481e31c0e21aa5eac4f518791bee18d86fa92872d0c4a1838c9633275430186a4948f217c52348b9823e327237dcb3108e22a6a1aec4bd06b9114e2788d4e86cb114c2c388b8816b0d9405a83608aeb217437d42fb8aea0bea45ec85d0f8622f2559c72717bd0e4e1c98bd4854b0a9440c41d785262c6207cc08d1566075c07c82a910f92d8e3c9878e8bdb2b742f648bd9082348a3ddc16909d1109e45e84268223044409187ba941713347b048ff91fe2cfa416c5ed098e20b244ac8951101281e25e8e5e9387133c17b492183d6249a425c84b124121362c28b3c9033161417f440b90ba102a388c4f1193d1bf638886fc895b3b4c0458945042612b477e459b8c0629a46e588f488571134215452193f22e1228fcdd70885134e4038cb1048d0a362698b3081ab0cdc76b409793ee295203aca0f17ca282a032c5230956025c032807501aa25544a88c56845b2bfc11640d5851a147c4638b2c80eb019426c8c4d14d6148c2558097115627dc290851f00ea2bfc4f889f313ea0e8c4aa8337166212f452c8501058a166c626852309b229ac25588ab012e148428f8b3100ca01d44fa84bd058a0e8c4f889f70aca270c2a581eb16fe03522cdcc7d13aa17dc6a38b0311ea0a042b289c3030225bc2a5849f0d4e079c0f5881916fe0af42cd82eb140e0b0a290c523095601945b184d9189a29ac1d189530a4622ac2908955165a148c42689f519d1285e5478a1695db2a3c65a8e8d15d92d8e598856f0519019659885230956136403283a318ca2d8c2ee85c518aa03840718d9896c713640328c4d14d6148c2558b63115627dc6fe8b3098cb2cb446384d90a46313453584ab1156393a630c821103e2952626c0971662396c23c84771899315e57f88cf1b9633441164c4d829e09dc0f28e9101f5273e2ff86dd0d511a4634889ce96f71ff4337895e96c7256c4ac8337119517764ad8959066e177255dc66d0fd92a2e58a8cae93ff21746124965971e317c74249638bfe1aa2465cac1157a2952426c95112aa2bfc4528da08bbb2b0455e88b48a5f006c2974457864a115a297c019003a2bc2294cea30d4512ae255856f166112ae598828d0746025c0a78277174607942b2811f033e065c27b8cf70316070c07180e10f76337c293854b157a33245ea8b2c88c7334c6738ea70dc60fc222fc68d0d950fc643e889f094d0cae2318c56851b136403a41c5894e213444f887c838713d407dc27713fd03166268a54812f0a340e181e7165612ac545871f012e1f0c1d18b311b7a2c0412783f119a1025e14684ab038613640e281e716562a2c38f886304ee232c1d18b311b7a047c2b28b0101f603142a58cf7049e2814294847708f20ccc696852f0a4e2d6c195826715c6056c04b899d17e22d8c3f4409796561c7c5808a05049e258c3b985dd12ca215422f83271232025a465c1c516561c7c4ac8eb313e22aec4654097960234c459280968f7b1ef459541c396620a345bd8b2b10b61c7c63081c30fce3b3c0f24c61965612ac5bd8a8b1662319463083f10c853196595874b1662216c59680c70c8630540f28ece98c32cac3a58a8b10b630547678c5584c22f5a61fc9f10b3930ce6fe8b3096f72dec59584ab15162cac4318e4f03ca30547678b30982b2cac38f8b5b16ef1f9c5bb87ee97ab0c5c74d4b7b96561d34146874718ce1d3c13b81e504ce038c07089b716611e9e431871f049e1e9c3f3459d95ee2cac38f859d18b22d6c5bbc1d5156127fe08f818a90372e3c359cc5f055d1486598846b0aca30542e944ab8a420a341d185890956174a290cb2b0a420a344ad895915822af426c8dc28c372fcc1728d548b5327542fb85a88bd736f459844ab88d62cc221dc43b18c912962c48ec519e62f5a1c0c56503ca152a146c28d09b201d2146c81b0a422f5426c84ab14d62cac252874b162a0e0433a89ff104e0a32252c52109b217ac5bd84ab16622ddc2f58bd51656129407080e31b1a218c59686b305d21c8420d8cc70c35129659885eb03ca159413b849f04ce12940ad815710e92dee3e387c515862afc6e58d868963231c3e944ab896212ac5bd4851898e1e8c4284c15894a127a174c31705d12ffe52f85b30e9a0dba5edc285186d2ac65068b251562) (ReplayFast.packedGroup 6 0x1c8408a844d02721b6c36e8b1504ae2a6c595885f18ca012c2bb87831c322f4c3da87c3005a134c3f74e199c322caa54dc26304c201ec5978e1b0a4e383439082d1153637441828dcb128138765978577023e026c03382189c3329ec4f88ae295cb1f0c57241399c321d2c595882b104a1b6c37086dd00f62cbc13182611c36149c6e881151c1a04e43908af713e22ac43f78a7714da222c5a1487385ae21ca70dc2cf072538663a58b2b0ea21d0440f882b0ea6209406b807b165e098c130869704ae380408f809f159e063430286a71c2f11346484acf84ae0984700809b013e26e400287271c2e098434b8acf16c1385e226837f137e0b8c5b283e707d219bc580820a959f160c54c8dd1159d3786597837f07dd2f4e131826106fa31ec2934b17948e2caa4d8c12b15ee12cc723475b89e61364274407b80f603840718df0826b1b6c4d88b1680f704d403d452b907e2c5460e89591ccd04e64be89170a5504d641f82610d2e25c458a8cd50ea61d446338e6680f7098403d8b1512e101ee130825701c2035c131825f0d2e159408f8cc3041e32bc42e839512e215bc5d087b50f862c047278a751c2e00146f080050f861ed404f811f10ba275c1dc807b023e21ac5f080fb007e08dc03f8df280f71d6c0508e19165a347c0518b2b027226e40d7872100f604d446788cd060a2f4a70cc0050eb6347c59589b903162d540c68a6b1c093786214844d1bc22cb4595886b1c11385e1ca8565023e083c04f885d1c0e10a44eb8aa50586198442e872713aa22ec08f8565195e083c04f8aa504960b0c40e880b12bd38564a9895719b538264dc80fa9c0f113471d8b2c94eb201c53a4e058c0a0a026f9ce4b058137c61ca83769b0f11342144d819c4a2ab40c2418f8076063a295cc651655012e30c8d86805b00b4295804b1b0137be6618ab698f7045c63d4d9f88f6367a2b5cb310ac639e46f7856b02360b026cbc2f305e2365a6f7cb3105aa3ae25e0c563013100de27d8473023e00da3aac75517821cca25dccdf057a12ec6f2c2cd1d3513862c484e083ab1fbc0ea87e68a931fc42a487e89aeb2c0457a8dbc8f272cac161879303021e225eec27713752c662268d7486cb2a5c424865717ba2c6214dc29b0a260d924a8c9f312a136de33289b113512d5e59689df16920d7c6db41af965606bc5ab81b0988307946204cd58f8633526efc15b0c41375e580871f17e137560fb8e0c9b8f2b442734d9f89f60c3461d4a7f8e42361a265c3250646367c4a344c989961322537ca6f14fe2d0a6cfc12d1b19367618987ba9b370b0c00289b88a1324c42844d9186361f2a6c6c2bd08e638326c4c8e90d49361e5958a830d012dce596893116e5359e1c48b2e9ab3059c2c746098c120cd26a2c9f11a4b29e452a4d119a220992083c10b020e311e4f88a79188d34464338d1099d7084c30a8eee8dcb1b942a744c996620b042648d6682631c8409887e699d329e45964c1f88e237f2542c27719d527f64fe836f0c262f6a24acb2b0c322a1c28a40bf817202fc24a45c7950a171a4f5c11f1661278e324824a8b8f27ac2e348fd99d223f2426c57d1099196e08d81b313c51916322865b068d23e60a98c1e879323e41e44caf8aca07943c14ca789ce142263fc289107e099a62bc8cd18ad30f66a28b3097db20fc61e482d905a2cba3d3cbed0f4d30763e18d24969b2d3460e473f83be1cfa505c337195d1c3e086870e88a7042422943038606282a388c13d18fd03e607c8b2c824b049438848a783ba229a632c7b91b0d2e060838b8097b7041c5ed4be588e227dc53d85e496cf35645974b3589ea2cc215dc2bb18c9236e46d8b2a95d721045f24a478d16291a088c00f02211d263a48b669287255457542a185422cba243c487165d247e48f8942934f21744d3495192a2395a56dc953194d230e18e8b3489a7202c26944ab8a4612aa290c9590a41222e56d888a88fb219446142e988fa0ba2413c955104d19364aa864c8fbb27743ee48b191622cb2524c01d0032323a1a9cb2b06a60d4417189b903591aae5368a48846f1aac1448e1e816f02dc11b4bfd83a62d92453c0b1114d2ade24e8bfd03152aae18b831d16fa0c5c5bf8cc7021d01ce53487390b6500a6054802900e500d61b5803506c1214e598811f0a02214a3d4c1e70af62aac2a542fb96021ea213dc27b05f515260f38b01156e15221b4cb2d06d22d5c1b549b585d6189a049c9b513c2024a6c3cb1518f13606020818c8dd72cc42bb8b31059e1baa6bfc471153535f62398a9a9af724c431b4d6f886a10b469e4d6785aa127a6b2c8e909ce23940fd4d459cf2351416044a188d20b0426482d509411b5639382c30cc61b525fec03f17f923e618d8b2c84b3014c0d5425184a2096447c4bd588d20c6c5ea4d478636384a5cbcb2d15063872387c70f172d33a65e388f8805726e4160802b03552f6e46783371a8d2e065968a7919d10a56155829511f9109e73b82c2850b11542134183850a047c5ed8b81030525064a08a5883532e040d44d5b93ee11c453c89669ab3026c1f983c29a7710dc6ef4d39872a3aea1e4cb2d089a0f22694cb430f5a257a5c3c741170d348e09d813d0dcd14160ae8291167a13e42824d1d8b6e1abc354809f13ba0efa095c1d902c6045c0954d0984f215a40f28d1c8c4f)) (q (ReplayFast.packedGroup 6 0x385a12cc017166108d65808721046a0c12093c127036606ba0c5cb2d118e27ba03fc60d0a1101f603e807f0315095e00b8b30840b20fc102420b830223020f1c85d0cda082a0c9c85d17e9059657f88271b41007e011801f023226e475841398e3e06ba09ac653026904b60db8eb08247207c41088b481531b844f086d2814726744cc86d281432bec430807794ee27a200bc01708ee11e4293406d976a078a02fc11f007d01262268bb0808b180c2c9403b8a022ee43db8eaa804f02a401382bc80571404015402d8e9629ec52a402b939226fc0e9803b1471005e0168261083a336c0168017165a0c6c0708b7f004e0c7c131826104be095c58a89f102c22cac6e88e0d0e421f0c051802b103e20fc63089410a46096453586f90aca0a3402482468057098401680e1002e2cb45bf831b063e2c544f88b8702c22cac6e887c304c6383439080d70146048c08a8af702720c2c20b825f0d2e095c60e80451156148c12c802b0bfe017c29584d30df1017e0168017165a0c6c18f8b1513e22e1c131825701ae1a5c12f84170616058413080e116fe2cac57b81151ba2383409187c30272307402288ab0a4629dc12c802b0c0a28e45e38cd50ea61c84051885d05a210745978c630ac6074c04f83c704960b645678b4d11160e32024c0bb175d00ae5958047165e318c2b18de1013600aa023c9d50a3901166e88e0d0e421f0c42e81d5025a048c08a8a6b058e00fc36e85ff0b6e092c04f8c62802f005c58a802d083a098466d404389e20afc450888111c6364a00bc02d083a098466d85fb023e098c4358a7904be098401680e101be01b402480d7082e009c34b8257030a00fc0c5832f0086011c031805f01420cbc02180450652181418f82d1002e3834193872100ee059442f85030c32064c63386810f3a1e14631881f0f4a027c12586db13290596706872105a22cac0b28af70272093c50540a18a4e1324052895b092e2cbc2b1406d863e01b2024c02d083a038418f826304c2097c66d806d01420122036c31b16fe0d641ad8d4505a227c43a58b2b00da069c09c8af7122e1c8462542b793f2228424d40a390ba3b3c3f740a181ae20fc016841d0f5a105c070802704c6098434b825712e215940518e470e42028432b867481432d9c6f080a10fb637c457b885d0fdd028608b883f04961b7c37080a0814700b4070831f0a4e251c0528079023e29ac24b40a19c8e0284723872105a2171c60d8a4705da276c59589b10dea2bdc15f84f111420adc65240a190d619f2024c0d701c200b4013831f04c6098434b825712e20124130897101ae00b4131869704ae0284051826112e215dc016831f04ae207c6a28c5310d638041dd8cfa814719d404f864b08b21322050c57704c225c40168417083a0c7c131825716ce3784050881f108235140e1832310d6047c700878300fe340c16040a184c2095c31185770f86037c06b802d063e098c130869704ae0b8459584c91c8e045c0958af708b21c8410a809f10ba1b2c12587e714ea1adc35a8ca680932cbc2b2811f041e330c04f80a10cea028c40f8841009235141898c5310d632540218aea8ceb2ab4712886b186d188e383809f1c011326070831f0a4e251c0008c4685c3291c435811f156d0816328824a80f7158c270404b89e630ea016c07b165e09840168563199900b63e1802d165a2c5403d8b2f04c6098412b837f040a012c3a58741165604e429382cf05c221ac70e8e08809700b4596820500f62cbc4638b1504c6098402585270dd63512025c1391c1a2cac390885f009512ce3a9872e840b00b459689fd01c2038c463807b165e098c13084b3005a2cb44fe8b1504c6098410288250ea20cdc00085271ba204547068af7122e1c8462587e70fde29042644205805a2cb44fe8b1500f62cbc13182610d2e095c2b1820519a912ce595885f0e96280430c84b314fe3632264c8a10fc112ce59688c7162a1bac6a24205918e20fc7008783023e081453c8a6085bf258454c41399c1a374457b84b2805b01ec59782610d2e095c016813905be207c5e18e01013e092a16fc07b165e04e42bb802d162a098c130869704ae035c700809f0136092c4208783023e0814264862313ba0ed411b86ad09ea18142fb8675147221b416f89b90c0e2caa436c52705a20afc4d886071655188e264844d0851132603d837f165d04c62b1838302610a56279851709d104e603d813915ee3194595826104c6045448b89f1107e1a5c01680d7049619246e88c1d0f6a2174706872105a2372c32886230f72385c5a484c9139e14041618295112e2822311c83f005a29ac53484c8827304e459744c981ae01ec59782630d2e095c70d8e170a4e1aa408a8dec826316342aa402d805a01ec597826304c2095c26489f1153600b436d86dd00f62cbc13182610d2e1ee4632883f165604c41638527059e0e6c74d44c99c0215dc08f8783040b026c2bb8a6b14d22adc16a8204858f2c547068dd10e42217466a8a29156104c654d802d14d61b8436f8b1500f62cbc131826104ae29a453184c90f72319459589a7104a28a4516886d0c461adc09882c71c1a149a516cb15145a158c569839909c1096659581b704b113267008577023e026c01f84c8953700b45318a670bad04e670d8526805b2bdc131826100f62cbc70d85271c1a) (ReplayFast.packedGroup 6 0x351c6c8831b01c2038c29384290dd21c8c17383b700c62cb418d844d02ba16241e48d9f0a1e2f5405982db006a0182031c063063611340f8829b16ca2eec06080ed01ee1412031cb3502e9018616e806300c1032655e895b12b22cac199860681032ad45608ac502e60b34162810102e6254c4ac895b157a2b145608ab518ce057c16680c901010b1659587a710c629ec2ce40c9829e0b1419a80e104ee2cc47438341137902060648d351b72355c19c80cd1b6637145d4800b12d6378c5ce848b176a053c7a68f6d058a3bec7698e6b1b962a3c66287db1ad602046f5861d1ce61afc351833b029e1c3219dc68713aa17dc5988f3d066a037c070846319be21fc34f8edf130e25141bd8cf9196a3d544cf827703ca15945d1811f10ce0cec4ea8d131cd630bc5a486011da23554256892b10950cee657820f198629d404f8c23000a0a045358ab6866b09dc2bc42cd8ade2cc20afc15f0ade2cc20afc17318ce040455a8ac1158a2af44ad89590732057c0ae817318ce0b1455a8ac1158a364418d80e10dd205d427a8b3082bf0b340af8b2c859b19540ae82cd10ce2e8a166c15d165a0b3418984570e5e27542fb86871a262f8451a84b0859b05745968a790c26390c27486ed17c212ac13782d9059a035c48a877515cd0b363438c290e4e381c16185f10c1231d42db8a3516560a245988429083e16a419d82cd0e110c9e4ea85f70f5d05d634c84e91656148c3d38863182905ce0b98c7118cd05ce595814f1639057e4358b30820305d40808ab515822b1455e895b07322cc40af8abd12b62564193415f84ee07940b984f704ce0fb4595815f116d05d60808ac1157a256c4ac836b165a0b44185851501c2038c25d8b3082032b0455e895b12b2319c080876b15821d6455e895912b6319c42081751b96295a080c101063e2c9c18d8b2d058a1dda080cc6712b6256419a8399089a04042148cb713ba17d42b68a95013e09dc0f2898b16610cd659682c50eed05d63b5875f0ed21d6414482c502ba2cd40f2826d04ce219c07280e10dd205d418f831b087e0cd20bac2c509d21ddc2918b2d14c2145c0ba417381ae079406f80e305a2149c07080e508ee15bc1bb871d14f21cf43018d830dfa114c244872710ce22d40b98e7b0b6d12266c18a0516ee309417985fd1c8a243448087950eca2c0a1b3c57d06cd0fc624483f086d70e644ac895b157a2b045968515089a2ad4562836b063628c465b842906ca277430186fb03ca0384071879d1662256c07180e113f62cb438782d90e460b446e5470f8aca0e644ad8959158a079427086031582166c596831b089a0b4438e852705ce17bc51f85730e1e360c37383690f251e7659885650b6229a447a828105b225bc3918aad17be05bc08b82890e4e09b4571821486d72cb428a844d164e17bc534831f1bea372c45a8cb708520b44598852313ba180c29382e708ee0dac1c986fd13f61e72571c86714e91e76373879c8a2b36443e5831f164d109e2738426881b0c2c206417b9656145438d878b02f62b8a0acc4f502b213a245cc479193503ae07588b894b700540068a5b18d528c61ca8c04924f0e5449389468eab238c3aa4927946221dc4934afb8f9a1fba575c43508492b3e3908e0c927f2cc418e8b7f19be33ea20ccb311e7a3d045e7879f0ace24fc20c41cb839607f43f645cb80ea172c5df856a9577114442b4ab182b2363254dcb2f0d862cc225fc9f713e212fa0b9c16902e61c2e3858b2a824b04a42c1812495333b4c31d4a81872a1382105c20b11d906662ff81990d4907ee30181fa94ff1eb442e89de948f372c58444b593ea33121ecc3950a9d004e009800d096a0f62520ca7b187d0cee19d833d13751ca613b8728945b2cc400a82cd1d0d28a63e38a808ce72cbc04a867294170f0c1e089dd05b223ea4fec31309d127a645e842a861b11742144295861a05a414a46098be21822087cb7d021e0af248dcbd10d590ef6291805d12360ef24edca6d14c629824d8c8bd14051bee37d8b168cfb074c160867d07d102b65be80ac8353275428441a78352069a4cece81165a1f6c4bd8e5d151d23464f088d0933313d408f820f013e08da4cac2d30581245e48b8b90877b2cb422683bc92f3053c60c49779a762cba497c71f0f1d24b62b28b3092472be455d491785b21b22342c15d04d1169e2d386848f2f2cac6b487970de923ce0358b9c8f1308c4114878883eb09dc0fa48c182ce363a08cc9dd162101f608c807d042922f600b8b309103148c455486d9c6e211a430cb011829210e2928818824f049c59547ff9076210c59f47e18a9627dc2388d248fb725dc4bc89331d19059646388a512a205923d2c82706b91e7616c88f28e77199c321470b950e34aa36cc4410e15197633689e70db10aee16c8496817324bc49682bb0cba1ffa059c0b301720fa239ace9316591bd66b984dc8da70e242a746b193ee27c4619467d85c6352233ac46b17cd188e18d8593962a14764f881608a13180c68344c98b1211ac491404b861a012a24dc8630cda2fc220ecdc51bb50d6e5968e7f10f238ca197c73516c506fe0df878e8653226c4ff4247848e0852193c73b11790c8e37485aa85db0dfc5fe42e1985a08da131c13b04c50b1e32b86b084c704f4651406d9ad62cac6ab806c84c31c9c102425f8636))))) (q (q (q (ReplayFast.packedGroup 6 0x32c35c8b2f0c161e3c11c819b034a1e8c34d80fd141a0ae459f87ab11a103f65218a2b1605032e42d8697019619b430586d7034a1e3a033c25700ce04644ea8d6680cf095c305871f0e96216c53d8aff030217fc2818a0d16621c7c09d813f14f6216c197874b0f1e1e8c0d28b1307ce11b401a82390bfe06042b982d9089a000c09e8669161a0ae40df8b2f08020e242b185e719de223c44888f7182e14b42d68a2b127e288c1648e790e8a019c07e820d0faa1a92281ca43145623da0dfc7a3167e06943a5885b14f61c7c0c0813d13c22eda0c0c181037d11b6467850287cf19a43e087bf19a2372c28143e190b6058a15bc3e117660f9a152c2bf066e353a0fcc3830d85013659784f50cb62f02007cb2d0a422cbc4628b3108e207e4450800102a613d453c8d93001e0adc026800f166229e40a988a1000211b40a98b310002314c070841b02ea0a94606446d88da30d439085ca856f0adc20d8ac5156a2cb42388a791b2624c42b1807b026230d4390826515622d5c3db42b7856e396a02bc09f00ae31fc2b645cb82ea149a026cb310a422cbc2b1847100020adc67e8526801f29e4000800f064a149c598847109ea11b42908b2f1142054c4fc804d0b9517de4ee84330d910996433885d04c907e659580010bee1a140fb81f90a4e251c48a861c8d0b2cb41ca8521153517de2c485f68c831a3411b461d965a234c39a45fd89ea396a2d1caf70b4517de59585f7165a2284543810b0cf614842d58b2e8bef11c459841c7838e270a265cce7121e132a2f8c4fb13f91776769808a8b6f2fcc5d543c98a5214ec1e445a985c21e5c6ab4579942210fc29dc9331d110d2e1a58ba706c5017e13b805e8a57057413b8270870b02c41c28c4c8a2b0c6c28b87ba8a0b219c42f826487cb16341ca83e489d3163469c44e383e232f2265cd4d18720b9a261c47109d112ee18f8b8685c30b8426e869317121b6225ac0df053a09920d3c1a7165512b63668eda8957117421244a990fa323c610449988ce36d41b484438c7a110a176cce70dc61e8200ec44d003a0b8c1764489863e10a222bc44d06163b721fecbb5184106ce0a78b1c809306dc0d9804887ef26e41fb83fd1a79114e4d7879910a1110e6dc8c20888312745cd849885b7370428f40cf85b613743498b8914b902964b480a48087010c59640818102033a21fcea50d391076752869e87933a9435143b79d461a7a1d7cc810fb50ea66408e8e87332a3c3ed4377951e3a3a1b5cdd908850da66ec861c867737146ee40cd819a36c2187c0cd1b65002e066800a861312a441742fd8952211a173c4a91b5d0b86220881685bb11044ae42db85fa205a166c3a914150b16084852a854b054c265410f998e043a14dca41165502b600680ac848f0c3c25d423b965a226c271422b8a4a0a920edc1db18f508561848de480f70e0c03d418393e23b520bac4791ba905ce2288b1882c716346eb415f88d61cfa09ac7c508a504964aa86408223042c092410992b628a2080c011145903de33387c1129d028658980a081eb23344a840ed82122e02075c10b17b503960b1811081ab23243a440c98f62250a060c961159502964b580a4817b231c50040b384fa1a12052c8f3075d01a646a806881030bf44ae40698c26130a020cdb9113e107201ac66d15fe3582016c7f90269009e0138101156a2b045628abd12b60e6401a8c67005a1d4c4d3402d8ea61a2c6e585f309662cb40208dcb1462295c0168b3114d62cac0c1856501ae2c440f280ea808331c44ea85f71656344c020885d19aa22f40a781e51b22295c4968b3114d61e0c5f680fb14ea366a020c9b1165500d60138abd12b62564020803501020cdc5018b2b00d212d46c88b2c810300d4020802712b2256c19b831f0f962cb45018068806b0104013895912b60cdc55e8035029e05745958069096a2cb418f87ca806b00d4562802712b2256c19b868b157a09dc38e8ab510ba1fbc4f581e508a601041688ac1073217144ed8081066e21742e284530e3a1fbc11581d514f22d6442e868b066e01a40a78a7908a61c743f7822b03ca09dc1688109083e10944ee80d516620fec493856f0aca191c393899881032cb43e58d9102322dfc2ee8a57166229dc5358a670aca03d410a809f101a0244170404184b2009a01ac95b157a2b1455a80270d16256419b8041006a31945018b2a80d32cac42f84948083217466a871d15f6114a01ac259004f2ad45608ac512b6020401a814f004e010413b81e5163a346419a8ba301ca219c38e865713aa2fdc56f87ef154a0b0c59887d7111215bc08f8453164a0aac51e8b4c808300d40a7808105a20cd40718a2d0a4d009e1cc8953020200d40138081158a2b0455a814f03ca346458e8ba310ce0b4419a852701ca09dc02089d503ca09dc598856f13161c7404f8a7900c10106596844d05ce0da438e87e70fde19bc65d83e70a7601a405e89b9191a346c020824680c32a945bb402780c200d40a7808105a22b0455e831f066a0384013852716fe02945968b31023e159453c823a80c30204168806118a60fb2030c081006a01840a78101166a13a459881e50e86065c0e1406386622d5a030c2d10902149c1f640358102256c4ac8b2b006a18641998a830e5900d6064815d01020b4455a8ac1158a254c1cc8b2d089a) (q (ReplayFast.packedGroup 6 0x2b2461743738c9238fa1b6c9d314710d8e6e788071b99008601180210b6d0d6609d813d1aa9006e0a181451aa9006600c801b0b6d0d5643c8a10858b39ac48e8835083909862ee821284b30a2470141a799f23e6458f41778a2211ec069416d86e60d8a079c57f0aa9034e0a985f08197137c0af405d80ba01c42c484bf03ca3b14598405d965e01c402e81e700f62cc2060ce07084901765988b2f01820e0c038858910ba20fc02e846b0ac618c403d80cb0d1607c441c8bf70efa315412d8b2d06da069c53c88c707d2242c22e86cb13dd030634580d3165e03cc0608b3081e71eb442e8aff15a21a8c5968a79118e3882060c56300e220fc3d6885d04ae2bfc56886a307121ae408c846d058612e441f87ad10ba2bfc4f88b1515ca030441c871d18ae05b419b85831815034e59780711662028e235863c80e31a2c42e807113621eb405188c714f227540bb8b31058a217403880a30c2627540bb89b114fe2cc43d6825914f205941ca84bf09ca231c2268c550d361f2c5888ec51d9e0d542c28b491da22d3c2588005111230ac5358261029e22ec14780f30862034a162cb5703ca3b3a051c9b100e20b1459687ad10ba22f42e2839513aa05dc59884e518aa1a6c5888ec51d9e16142be8ed1111206a4615814f04c2028c45d8605051e09f46f342618dc21ad435d8d29162629dc209423595ba254c4c74205889a0812115caf716ad081618d85e683633d747af82350c0101c63458070811f1eb4102407184c21eb40388b2f070621745988bcd14fe023c238822b1662023c238885d04c21eb40388a7f179a2c045a481b08457187c5fb81b194f2062c27a8514811f2cc45978563011e0f74130885d00e229e44638b2f0706023c2ea814f1662005c53f860d0c322f343d6805d17ee2bdc4f78b5916ee00343e5872104560d541ac81b107d10f760f283d8836326fc0d6408f9662098442e801700e2231c53c8a7f0c1a186430987ad165e0e0c02e8b010b0a15f45a48b571da22d6448c852d001a046400283dd0c8636845bb88ab029e1c8453581750d0619dc30281b1137e35bc4dc85b913d2023c5bf41b18362094c0c342058ff2320c10242f988ce07f2130cb31002e280a11aca1f14420982038c7ad165a01c445e8d9082cf00146bb4071965a2cbc17c8b31001b0e0c41f868f117a0b242968167001a05d4038823513650f761518508801b113416482bd001a2dfc4618cf50c9218142a086a685f31a2c17c406780ce0582024c58d009211d217ccb2d045620fc42e88bd089a2cbc1c1805d1662158c42b8c550f9604642368cf705f23b3c1ee877f0f022dda1eec05d165e2cb441f885d04562cc445e87cb0b8a113442b838302320a8c23682f918aa3b3c5a48cd305ba002c6dc889f12da2ed47358efb1e7a3b4c7b68e810c2a3afc7a68d6b1ae6137418780410dde0f7458a89ed1aae1b646a68dc10a3e26746e985e313020dec53f86011aaa26445088edf1de633e465a8f551eca1e7c2b3845b088e1bdc7b08f511e82084c54c808d1d1239cc31185cc87bb0b740058db9113e25b47358d7309ba0c3c02086ef1d9e2d247b686151e9a3e6453f8ed10c023554284897b1aae178c36c89811a9a0dec1ee462390e23a9a1eecdc110d2147c57642f9829e0c74296844d09d216340f9862300920e741a8847484572cc441f885d117a17142268b2f070601742b1814f10ae31543e58b1102322bac2368cf71aea0c7421683dd063a158c1c18cf7029e22f42e2883f09d21a1c2c6829704562c54445862304ea337405086ab199e07bc17c86be87bb1a8c56882c3113a347c1ee842d070635d40a78883181604444d08ec517e216142be87211ade06b40d7850d03ad0f7619b8839162a3b1475483dd1312015c1168e608d7f027c76046a395fe2d2234fc8311056250234ec14304c11a1e0f886868d370c2c45e87ca87d7229453c8a0f04520faa34cc82b1062295234bc41b1d9d1a4e28680308d0f0a5c12b82708d0b0c6c6bf465b86361a6231ec3890ac62f9a316c2d905ae23f20d2cb2f12a6069230ec74114d22c5452c45ed94fa1ae2165c3110595172e57e820082f339cc0bc41df83be33da2d6c64d06b91036508817915fa39cc73f840d1cd5154e37881c489770c6c25d4533802e107a296c4771c3505560aa81531a89140e67488aa89cb2c341e944c1863635f225fcb15004e399a25cc58908d6154a0bcc3a90af1028e4ea80a282ef05e40bb80a288db05e44b1440188f233ea1f3c58908f6154a1dfcb2f05ae158c1df41a7897213040d3436d9656053c4df862c865f22f46f142c793ee37ec2728a54857329ac29942a594d613d439540af851602bc1614239804e2b4a108cd691656339c66986e30f42132a100ca1118a210fa0fec63d1b6906fe73a8e81020a3a24763841d1dc2261c2328ef31dea224c7698eda8357027462241a58bda2cba0c0c83f13c5049621684351ade2cf428681aa81fb01046d2806a819716246b840a3907e0b1a033c85b0e9619a453d871f15fe0f9c236803500ce028c23686430466077c25f40a3940a2ddc5928e110fca090458d82c303fa08040ef8b31019615941b682111a9e0a9408b869505920d1c0928b7f074625dc05140cb8d16092c14486f880cf2c4c1f3803515fe1c7c53d885b161a1d2c09e818100ce) (ReplayFast.packedGroup 6 0x16b46e583370d2a17cc76884c70d720464444882d133609d42ba825b161a052404842758f9e1f44399427195fe1eb4116885d0c9a2cb407689e714f222943768643097a281c1058bc91da1098e42e868b0361096e4618455053a053c13e887a84ab13d44a388f88303079464f407f80fe32ac597407f800a2cb44638a790ce22cb44f3807f0f5a2bfc0c040818102137202ece6b00b9094e5b98b3284272cb44f3854484132bfc3518dc683f7100459841b18c1a1b7432e404d9b72227c16d4005800a01342388b30830f22f46c8418190ba2d5a026c04d1662005c50140a7965e0b3c4e083cb078d013602680a703022cbc5988017000a08142fd8b2c809b00140c08187165e2cc413e843706fe01320c3cb31000a13d428a8b2d14f2029c57b883f03022cbc1bf868b0f72005c463885d024e2d5c5fb818713dd065620d807a830f1f744e74181897e029a092c4f31b39029e0028c1f1661022e7a68ed3011624d41098f411ea22f3c3cf856708b6111c37b8f6112963d747af80a71275046e7358b2d1cfe21e450b4091871a23ea037c63b0a610176739835a809b054c297804c8067154c72c400580ba001401988bd023611341ca8b310e8201bc18f8a69128220a4274869f063a024202ec033117a046c3a0883d000a315422683950d36017420f811901d60c7c2848a690c06250447b88f5106e2a2454b81fb0d4e2cbc1618649024a1cdc3818643057e1db411f820904622cc45048139960236f208dc11b000a163469c8b30824f1a2c0a0869c820f3b4c0834125872a11342c482f1117a315458883a50dc9046e5988033117a21743d68005089a0e5420f831d012229fc42e87ad000a00cc62a8ecf1692355476285891e9a1a6c73588bd072a04642268efb1aae0ce4005889f1b7225b47cc8f6d1da6334c41f868b05c2273c18786011da2010437781251b82147c1cc81271aae0ce4005889f1b7225b401980050d3639ac66982e1061e010437781251b82147c1cc87ad10ba3154767868b117a0e5408c883f139e3b4453f860100ba2d246aa8ec50b123d34226841f063a0c7c2128efb1f323db476988bb19521a843028f3d02363b142c2857d1d9e0e540a788bd0ac635bc1dc8ea91472338c43b82530e4204e208dcebd0bc626041bd8869196a33e47798edf142205e46e985cd1d02046c53c835f113635ac49486b707c1049e5978ebf0c2a158c2f18cf71302033c6b5811b0b9a103476f8ef319f212bc4348b2f0c2a3afc76981791dbe3bcc67c8f3d196904966ab8cd305c22ed46a6887105e9046e6ab8bb50c45024613e81e50aca047c6cc809112422dec10c4107928a02ac76f41039da626144c08edf0c2a3af40bc40cf94f62a82055c3b70a76107204ccdb9020a1b8c0e24033806600142c68d39166100ce0198741165a29e453486b112cd00ce59880991d7e001408186151b72227c6ab8339001625b41ca8e7f165a3e647b68ed30992005c7a680ab1cd621e479e8efb10e2339c42e86e30d16033c187804100661bbc669897b05ce178c6e089810a3e0dec6e98a111dbe3bcc67c8cb510d206c461787dd04c502ae00b8563029e0e54439802b04aa36f41e6892481332cc432b89d5015500ce59688c704fa10dc0a7839514f2158c29783ef06da02644e9803301ca046c65888ab03ca268a081cb2f0cae275459880ab802e053c59688c7107e29e43d681e50ade1ac45428ecf04de219c3888ed0814f288426b8bd8811f3adc596404988a23412018ce7f165a2bf41aa4005829e1ee458a8c790092001414b808f06fe00c4226812701561632024c031000a2c5405380050062023c3a58053089a2cc4081831d062e11342c6804903e60d441ce4103917a179a053cc6513e2236c29188b4811f2cbc25f403196622cb44638030801b00345964057965a12dc5078a0504523592018cb2d162a041c53c8ccb00f200c441f89f10d16171c0478ad71552015c3248042811f2cb458a85c7000a1a2c047858d072a041c53c8ccb00f227c4018883f00ba299453380a7156a040c179889b1142312432481811d821b8436f87271436204431f83f510ba22ca081cb2d096e23944748d650d5230b450d80a3141d029e3dc8ad30086175c0c0408f965a231c4f88b150f722cbc56e823915d22bbc5968657006220fc03c868b00af29945338ec080630014338400d87c623fa002c0050e821ee458a885d1af100165988005029e22f45424005811e003402980590f7221745fb868b029e22f422684bf165e0e0c129825b032a067451c81750a5a181415e85ed0d06107c08c891b00ae0c7c3938989000a0a040538a6b0a99003657b84bf165e27c43dc85630d16319442e814f011e22f42268383107e115c5758ac9083e109408c8c2f063a00347688c1d110600c4002831d029e22f4226825304b60a7c1498a81020610b42be884d1ade13f40c386050ae60aac2868bfa82073374081866f014e21dc4dc872117320d4c3494103973e33741d5853880632f5c421827104ea0494081857d120e00c466e80a710ee1c841a9422b8e961faa047cb31165a2c541ca868b097e2cbc53c805d0f72005c4638d45104a2fdc11587b917ee2c5459684bf165e231c03c83950d1620fc53c8451157610940478d6513ba12dc44d88a105860dcc623422b8d96062c1158b590fba))) (q (q (ReplayFast.packedGroup 6 0x2c54303401d99ce1b8c638856f1df618547698d371cd60b746d280cd08ae01ac5958b31150611341bf88c70bc2047c13b85770f6e03146f18b9d1b5a35a46ab86d903b605e459d8cf91e7a0ce437783990bc60d1c1bd8e731eda3d3408586f303b2007410b8c27132e000c524824107e224747638edb19b23d047a88bcf117e3d84300871f10c60e2c3f940c58aee1d2c58a88bd018a107c58882cf063a2dfc1da8b7908b1110e2bb87b701be384c699831703c207d21c2c363172a2f62173cb310ade0b56595861913e22a0c0848d15026e0b52006cb2d001a2cac25084dd1661003666982dd1b4a033422b806b0886378c5ce8e7f099a39ac6e980a5070a2cb443c852909422cc479e800d1b5a35a45958ed31bfa2a1c4638be51aae1b6417381e51bed0b9e6dc849100ba39cc081810708ca09dc5988c1f1eda37247a68dfd08f211dc4fb81e51bc63694595852707ae3b3c13583351d7a2a84433874f175a2d6c3508cb905cd13766fe8dc913ee382a266c443166212845958b2d150e37f423c8477072a149c19a874f0ee62152264cce70dc621b2221cb2b0e962cb42508b2b01aa2cc42b283950b7a07941ca84b916562a0c42d8dbd19ee3b3c6ff8c15114233421b5c51f08860daa25fcad5047111fe13b81e508fe03c223ac2c30daa198c3468ce50b2d11be2378474895f1a3421044ad82de05d2250cb2b165a1864541800d10c604242908c7106890e1e6428b791911042e595862f0942042c1c344a196561c2c317833288eb35a423a8b2a855f147c62f851f06d62e3c1578c2088f72bcc481447588c61acc43e4473984211be5c7887c885b057413b857709ea01f40ae8277023e017c66184a085f3229c0fa41db892207f417c8c3903b509a65958b2d150626342e1404986fe0122006c42d04d200345988b2f165a2cac06a8383165a079c5978577193e153c2a58b0113ee33444508d1e885b09a400681e7165e2cc41ebc32508dd09a600687c304d10e2e3e383870b2909a61348b2f166215dc59587b7001a079c0fa800118e216521c3c8a109e20b5654385a2801b2cbc00682d503ca2cc4192c0e101c63aa216ac00d04d32cbc59885770f6e2cac5968a8301c631c430c8cdf0ade16ac33d862f026e34520fec1fd09210876598857709ea047c375815d04ee1edc02f8185004a11cc6c28b79092e22a46618cac807700ec429421b965e0b5c153843307120c5406c842c841b0c4c15340d9965e0e2c339409796561c7c543861910c615c2006cb31001a307c5978b31012e00343758b2b165a2a1c2bb81d904ee1edc6138e010a56087c10e821b15621864192837f0bce164422e83ab07c6151204bc00d165e025c58a8b31023e09dc27a815d0d162cac67f803f0386216c5968a830e3e2bdc62c81d50e962cac38f885b10722d6c1eb84d3041a16fa05ec997123d025e1f6800d965e2cc405e800d03b215dc2f4400d83b22cb44638b2b15062cbc59885770bc2047c13b87b7184e3804661800d0e962c5404b80d9018a0b3c16a8474801b2cb413b8b31023e07644638a83165e15dc1348ac703ea1d3c26d821f043a0b3c1c3849716da1864014800d0756164223accc7156d02f65958b2d08ea27c405e8b2f166215dc3db88c7150611ea248cdb91b8236d440d849888f72cc40f2833503ea1d3c0ad84db059e0a3223acb2d165e2cc42378b2b15062cc42bb874b10b60e0c236446f83ca15dc19a87b702b6055c66f8d3e88db07940c08dbd19ee2182230c68f0c85115e16e85a888a70ccc303441d9d2a3a5c1ac801b129a252420e8ed084a72cb44f3825288a32b743d98af70471111e2f78c98888329e430c833310c624ba1cec53d09ed0dce4c18cd906f63d044cb8f511ece0e7203fc07f18810d7e3798f650f3e260c66c837b1e820d7c7a885d885cf3cf47638edb168e0d4c3798373132e24d41848e5908b621f41738c210f3e2924470440f8032103c0d3440d9e7a069c59d87df19f2292400c83531842023420642ff8a4a0bfa21dc73b02c50bfe14f82fe88631c745f8442d8ac6345a200c9810801107642c8865167d104e28387ba86ab2bf473981031d120dec0468991020e0d52206c87d095a33621dbc879076d10061bd803113222cec1aa43539e7a0d4a1fac1a11ad50fbe5da86f487d30b9c6a58812873b0c241ce43e1976a02021a9cf4106a5069e4c08b3b06f6069a1cec39d08b50f7625e889887973b1c4c888d906ab0c2467c835508b50e9640982e6873b1e7c173435596420b9a1a9cf3d16620d4c5e7879f05ce116c2b3899706aa13347a643859cfe2cb443c897a86e73bbc248436d927a3d8a1afc5df13250d5665a899286a732d47ab43519dc23bd21a3cedf1309002e005896c8673002c4b543099f3220ca173cf99115d0b6e04f83468597333c595400d973e003215cc9ab08a50aae4398b2e835717f459840d989ea0ae2011c1ab165d0076011801c815b0364056404b88d2012a140c12508c109d61c382ca838f13f40e3427191722cc212dc441166107760ee838483b70494184417588de076a09ac15702e9043608681348063172c018412585c20b9a048c4690a22049203fcb310122001403f8adb09d1082e53c89668293082c13782c28123035c002807f04e20e543d6866d10ba257c3518aff045a0284326843b01ea) (ReplayFast.packedGroup 6 0x3a6c64882d903fd076e7698a690c0639ac7a68e81165a3cf45988d4b151a3d9445f8f611ea23d041308da31cb22c0c0d4887d1b9a373c4468cb9101a0dd20d3c09507760a3201acf4d1d022cb479e8b31034e07d47ae8f5f011a135c01a41d99b4a119c1b5415984ee2cc408f856503ca337c7438cc3023b2654598811d1152096a06ec4710529036e0668338810b0ae43c340738c8622da00ec6070e7209dc598811f0e8e1d3c53d89f10aee18bc38f8af71b96283415281e500be007201aca210c35006e595800d003600d406d81590e722cc4234831b14d20df406e860310c602141028e17089a01cc34680e301c2149c6608b7918de391c6148721167228fc2b840dd863603720accb3108d2143c2bb842d0f6e1bac0ac81e10631074e16c809f12fe0f0206dc03500362cc406d816f83ca176a06dc0db001a006c01a8b3102de0874102416f96560c6c10280e101c6218c317871f1a6e11346488ca105a229ec2b886110cf60afc11f859a81bb037c22a85e681b7006c2d88b30806b006c5988035183d02ae6a581a680cf2cc423881ab07f602ec27a811f0aca07940ae82771bdd00d600d80671656003418d844d1982218c01a87390d9d0216234804b02de0c6c2268805083e0854293408392723af45978f3d1662334c66c8f411ea22f3c45f8f6106da3d747af8a2109ae287c30d86f112ca0d22010ccd30041019e00d8b2f006a2cac53d8af713e22a8439c871f001a0c6c43187310f16194c36d875f0ec21abc25786a4806b006c598800d17aa2cac53d89f100362cc427a811f15ee1c7c0ae8277141a017c2b283fb03ca3a7200dcb3103a6372401a81d31662006c0f283d680372cac0e98b31001a3bec0558ebd19a60b746d280cd08ae00d46f180a500d62e74595801b00ce25d44ce85e31d022cbc33688630dc635a407f8ce711262bfc38f8f4d03a6079459885651eda3cf46d6811f04ee32bc0ed851b198600c46dc87e9130607f4405837b010a352c08283ca80cf00d40e9801b1662037c59581e50cbe2bfc38f8a7b0aca146c13b8caf1b522b1c0ab8867073e33dc04180d0806b2cc40e985650036003406d8389006a2cac59880dd071215940338b3103d607a400b8d3280cf205467b8066806b07646e48b2b006a019c0ef823281b7006c59881d3165e209c06d8dc900690a8e4fb806681b7036c59881d31b91036e595801b03a62cc400681e50546074c0f2800d16620c2c06d42a380ce27dc4b841d9889a0a8a06ec30b13c9036e3e5839501ba036c6cc4035965629ec42d874b0e3e1e2c57f86690cda1ef434580a10152334432180351d6a0acc40088090ffe2cfc5868bf883a72cc40e9856e8043369472c802100320aa40ec4201942208040108019055236d20e9c1d300362cac3348a7b152218bc2ca824d86661ef2120c669152231c42ca41d39656006c5988caf048231c412681d30e962c54303424d8cd2165401a41fd99a613220ecc6e30761074e13b81d908d6057c1ab839e807700ec59840ff99a60bb2062c01903a501ce3c683bd0f210076661807d1879006e598800d165601cc00d80ab165615941ca8a7b0b7a003466980ff03ca218c6f1832f19ee1d2c3e5846d063e1a6200dc073003a2cc40068b2b19a6006c055ca7b1bfa27dc23b84790a4e03143e5401b9b4a115c6d68b310aca0e542de8db91b8212e47a68efb1d023b4c7b68f3d05ba033403583391ad22cac6ab811f0db20abc245899d15fa0dc400d8b2b166215941ca84b914f616f43a5885b1bfa079423689f71d9e31a434c401b9bc6079413b801b19860f5c09d81f51a9607f4082401b966215941ca84b91e9a16f46dc8efb1d023b4c79e8da50156041410b81fd1a6e39ac73983551d12008400d844501f107f65978ebd03fa100210bcda50fbe1804524847283fb369420283ff070a12a2055cafd1df63cf459881f50c2a34dc4c08e6b06f639cc74480ab034e10345c7860083eb3cf45988b2f1d7a00c476383471db60dec1a88cf906a61bcc66c899702673b9c7748405061227341f4845a80e701cc10b40ff9b4a115c6d68d691656355c36c8490810b355c6dc80ff08dd01ce66982dd1b4a033422b82e71bc6029400e806b173a2674740800d1b5a35a4595838b1b7237040398d570db207f457e837105ce09dc598811f1aae00747408cd305ba3694066845700d6378c5ce8afd13e22cac1c5871f14f62bdc59288630c5e36e47a686e31df63cf40068d690aca0794657898b1986027c0428b2b14f627c47218da9063e1d3c1da8a54810b0f7c0428ce71d4e11bc5978ebd020a39d401881bf020e33e4379899718e23cf47a686f3003a3a047698f6d166200346d28d6919a62cbc75e89d51d8e022c76d88ad165e2bdc595871f14f627c47a68f6d1e7a2cc45c783851a963ad41af8747154e31ca039c9f116561c7c53d8af710c61ce43de859d0b2a09340394085995e07941ca85650a5a1edc0fa8cc701c6149c5d18cdd026a02142c2813287bf218c5248b530fc6134c2c043b5957e16721c5cb2b001a27c46cb838a86e314a41e48371189d0e2e2268b31072a1634657822507bd0b9e58a8b2b0e96181a10bcb310add031618f85e4803b2cc4595801d0e161d2c3a7833503ca038407189b6803b00345958b3119a60b9c5978ebf003a2cc41bf84430e96)) (q (ReplayFast.packedGroup 6 0x2cc45968684803b006c598827709ee03a479e802f1bc6334c16e8da5019a006c371814f04ee2dac67383e100d62e7459680db1cd616944ce8e811ba62ed46d68b3100c2271c27b868d0106038407184c1008e355c17a849906e2040c7398db91b820bf407c810708ca3db4084826d1e9a337c77d8cf90de6265c0458f3d1e9a39ac00d8bb51b4a334c371814f04ee2dac67383e11b5a378c5988061005e271c27b868d01062cb407080e30982011c6ab82f5093239cc74082dd019a01ac5ce8dd31b72370417e80f9020e3bec67c86f313aa262c04f8aa5072a3a2c2be8cdf01b616944ce8371020611947b6844d04da0a7c6af8ed3034e007429680c307720ecc27e8d6b01e20de442680210322098451c80bd007a3abc195408b9d7a022c0108d6b08a6068400080f081d325c423b84790a4d011e084860314d2011c0eb809f1315020e00d827709ee2cc45978325166209dc597811f0aee330c5968de31d0239ac66982dd1b4a033400d86e3029e2dac67383e100d62e746e989c71b7236b46e08ebf0402036c2d2899d0bc600bc27b8bb500c2020c59885770f6e006c07184c081073db400e8d6b01fe308407c8efb1e7a3d3459786151da62cec75f8ec71db62d1c379898108ca2cc41af8da31a96276405e813b003224ec10b8e6480a70e0c2c689b30a4e07746ac402f80c22cc400d8b2d00a61a1401780f513aa2cc408f868b0036005c09a8caf04ee053c4c58d0b0cda209c04f8337154a01140418a6b1282233c0188dca8107017c0748d8080633344116402f965a00c40298b2f01062cc46fc84790712047c34585650036005c09a8caf04ee053c3db81191316342c6cc8b7f0cda027c02c802f168a2a942b680e989a620744af4083803601840298b2d00622cc43428b2f1bf227dc5c388cf119a1a2c00b8277029e342c66b40539662006c0ef803180a600c400d8b2d16621a1407a80a113e21a2c4a9866d021221740c18c1d15b22b5441d812310e229b40548b3e8063006c596806116623bec02980f519a60b746d280db1cd6378c2d28953112627543718f4d1d023cf4066856501d23af408f8bb50d0a06cc4bc82771eda36e41208ce7041e330c27b81091ad60f843d0809f0d1a36b403581d9093216644ce8dd306e200c40d4898311b20dec67c86f3132e075c6ab80210105075e4f885ef164e2ab44678dcb0ece16546a740e996621594029801b165a018407a89f113aa2bd41c4811f0d0a030c4b981b3195e09dc0a787b710ce35b427b866d0212027c1dc83bb07661a340718aa519da0a3466f80e909fa075c225884f09120c5c59380f10e4206443f48a39007a134a09ac0171405014e0308b2f165a006c598852d026a014c2d58479153904d65988b2f165a14b400d81350b5611e429381da826b2cc400d8b2d165e14b422683890aee2bd4336811f04ee053c6578ba3066a1edc433852701c63374168813507b60f54390819d0322067c65f87e906c20d2c6588dcb100e202c20b86e70c5a0f1a0d6c4bb0a65014e050868b13e22bd400d8b3104822b9433687c310ba1c843f6811f0d0a09dc0a786f91ada200c406809f05be315c3558b71154a134c0db8053196222040d641db83ba2302010cce71d02118c01040c3850e13fc21a855e80c301845988565165a006c0f2811f04ee053c4c58cc3013e076c66681e10d16005c4108a851b022ab471283d9072a0a7c14984ff09fa1234242818d109a2c444dc83f701860c1a0f0c01b00c22cc42b281e5199a11e423b814f0a4e0cd20efc14f03ca0cd407080e3136d076e03081e5166215945968b2f0f6e26dc0ed8017063a1f2a0edc061166207941eb8b2e808f233402341a99cd6378c00d8bb51b4a334c37183e11b5a1e8423383fd01f23a047638ec91d7a06a413b81e513aa378c7358e81165a006c5988e0109ee027c3468aa513f632e454684108353355c253802081f33a041b48bbd01f1018658a81e5165a006c598811f04ee317407080e309823db40308cc30ac901860ef8ed31d0239ac6f18cd305ba3694066801b0dc6053c25a8ce707c201ac5ce8dd301b616944ce8dad165a2cc477d81b315ee09dc136886718ba038c070868d1b7227c42268bb51e9a3cf45538abd157e32bc4c58cdf14ea027c3838061003606cc55e82771662262c04f8707195e053c136886715ee2afc53a81df165a3bec62e868d16162c3c22681e103b627540d48ab283b7038459880e319be3b4c7408e6b1bc6334c16e8da5019a006c371814f096a339c1f0806b173a374c06d85a5133a06cc6dc8dad1b8209dc1368867165a2ed47a68f3d165e3afc29686150bc6080429380f113062cec072872103420dec67c85b703aa35ac37987a1132e12641fe8ee503b501866ab82f505fa12641b88e7302063a241bd80f9020e33e4379899703d20c7c51b8dcb19221c7403041e983d2275411e8aa5051a0e4c53580f10e4206440ea8a391c0a0b0a0f4c27704da219c7a68f3d16622cbc6d1852d1e8203c47a88bcf0e4222fc0ea8d5c83c3180c18f8a4d1b96324408687670ad9077e00d814f096a2cb4598827704da219c62e868d0cda02a40d98af704ee053c136886718ba038c070868d16162c3c2268aa7157a2afc1ca8caf1316337c69385370fce0b6c401880d0e421c7459f813501e2372c5318b7f0a5a) (ReplayFast.packedGroup 6 0x15e2023c565008e19d2022c68b1082391201dc3eb18061bb40a44037942a1c9a003c01d000e006c01280451662231c2fd8155023e005c13b8243065a1642003c01b003a0094022808303660424598811f0a02053c13b818f1b72378c77d88c7176a1b8c43c8cd305ba36940668a7913e214842238d57003e3ac45ee8243065a0b845d281bb0c0a0d046d6806b014a03a422080651b822e7475787df1ad636d436c83af184221f473a83a90792001c6ce803701c21642003c07912f2339c003808d076e369c7b68f3d1e9a026c769810719f20d7c76d8ec71d7a00ea041c8c7165e055442989f704ee29e45988b2f0aee231c155802b17d22cc459782d7086603641c88c770105011600d80250089026e07880da81072cbc1bf8433166215dc1898c8b0722016408b80a70a4d01f659782ab07a20162029c4690106057c1d08254804b0094598856e807f3b1c0838edb016d009600e80bd1662006c012803f00a6017c2b283950b7a022c42e88c7023e29e40f28277029e32bc67b8ecf01361a6453a405f83ca09dc27b80e101c626da029c01b16620074012803f165e014c03e88c714f22cbc1c4856503ca017c67b8d6280bf2cbc1c481e5029e09dc551805f01f63a644e485850169008659786011a9624c42ff802080fb0e2453487411ab62a7a029c03f165e2cc40f283d6807f007401288c714f2006c59889f100a62754290803f0d16171c2598b151156167c3558cc9188e0554533811f01f100fe00d80bd036600fc00d801d017100fe00d801d004a014c03e814f04ee2cc408f8af713e2231c53c856503ca25cc133898b10ce1a3407080e3013e337c01f8be1101e2afc5d78a5e807f27542588a6b007d03e63258237185a175c25f40f195ee279c45289531b6d02e60a78973066a219c22f409b93aa231c25884e719622d340dd888911e203a4161407d918e02e403e4053803a006c05e8025118e29e4029861d13e22c545988cc9115604d404d408b8d16022a04dcb2f06fe231c58a8155023e12cc345857710ba1f0c13b86cb0c5632c44dd84e7037626fc30282cd01d2026c6cd40db95ee27c44638a7913ce229425183eb0cda300c27389290c2618342c182c3056226a2029c1e5165e006c59880db026211dc02940db965e18540f28ebf1cd6334c16e8da501b6033400d86e3017a339c1f0806b0dde378c5ce83990bc62cc42bb80251eda36b47a6801d1e7a2bdc08f8bb512e609dc0a787b710ce262c6618267013e1a3407186cb19be352c07c81e513e2231c53c83f907d6094c390852d01e103e6769898101f227c44638a790c062fa45348069157e2af42d9862b12261d5c2f780e90b6903e66ab82f5093239cc0bc8b3b08ca264407c85770f6e053c0f2827704ce038c66f8973176a378c6d2835b123a14b41f883f501e103e67638edb168e1bcc7b288bf1ec23d447a08efb19b1009607c801d004a041207ccc1f1661009600d801d004a019c463807d036602e2074c6dd01d102e603489f1118e29e42908af7021216542238da10bde0afc5878b0b120a240437e871d0172310c4f74025965e009459881e50bb5022e42e86ca804b03e405e8b31003a17ec27a801b02a6047c25989f1118e29e4597837f0d1615dc00b81350e0a070c02f8bdd137e00943028d4315ee1f0c36589dd0c562d64045806d04dd04162fd806681f32cbc598816f03ca00745978b3108e22fac580801b02d215dc05e811f0e860fec375827707da219c0788cc30d1a1b2c3908e8513e218a2074c60d1af5022e4638be10e4e08dc04f81cb0115030e0f18252817b21c400d40bb966213f424b849d0176133c16040b79e9a3cf45988cf90de6265c0998372816b35bc012408b89ce0b32018c0f500621e92041c14d02e901f63018b04803b2cc400e856e80db0c6c2f3406184ee053c0c6405988660ab201ec0e50a4d0076596803d0039011e2a1812b07360e842938d58808b0794598811f04ee053c2808c5d031e03840718158807b0c2c59887cb072a113407080e30852091c1a1833f04e100be55282c2804b2cbc1bf857716ce3784160401d803a0792010c09b07e60b3200ecb31005e00847a680611da6007400d8bb51b7625c44fb803d004a3af434589d504ee262c04f804502c235ac6698d570db2369416e83ef1b5a3a0473580cd00d6076406d86ef133a178c6fb8db9154a3db4371887119ce01b47398e89008e3bec0fa40479b4a023408280191d5e1892012c03d13aa006c00e8b31004225c423c84770aca047c59683830bd209dc7008cc3013e0ee41dd8095008a01944db815100b211345bf842b016a00946bb403d80c2007459880211b7625c423c8b2d165e0e0c2dd8b0110ba09dc7008095136e11345bf8e171662380404f80450036016400b8047168a20742b64021803a00bc0308b2d004200f4226851d00362cc413b814f072a1be403e82270442088c11281af036e02da03ec68b13aa09dc4c5809f0f8627c457b823915aa2b6437c85650f6a217408f8a75007e29ac34580170b8a1aac52f894114ee207c760403d803a01840108b31165a1134597837f007a1f0c42e827715ee011e5988e01013e047c5af85771986006c345814f002e04d408c8cef14ea00fc5358941103e15b4125860502ce1c9a01fccc300fa00fc6f98236807b27c40d640218036)))) (q (q (q (ReplayFast.packedGroup 6 0xb7444f800b152e355c170830f01fa1bbc5ce839914f61c7c7a68f6d13aa0bd46178c711b16199c26586430c021e6c6e18d1f154239cc1278b8505e60b0c1d483c91d020adc1778355018a011201fc83f045500867358db919a60b74003889f00160b8418780fd0dde0e545988dbd0b123b4c77d8f3d165635ac5da80050db2378c0108d4d173a0c9406f879b07323af42318e7302f2178c48e83a9068e0dec01f4055872a113400d80070d1a2c4402a8691000a1a3c3218161165501566f1868d072a2cc46de858916023cf40038ac710ce00840b1866f0382015414e83351bf601cc0a586ce80ab29ec6dc8cd305ba001c44f800b1cd616943468f4d1eda3bec4ea865719ce1b8c1b286891b16355c321807305c204946e18d1f1bf60c3c07e804d0f36221c6368e6f05e631fc1cc8e7303323a0415b83a9079218041d68044807f3b4c01f40219656053c19a401b803600845978cbd166100762ac80f2803701540108b2f003a2cbc00d8020803b001c431844d04be0c6c1c48cb7185e1c7c3d9838916621b0c5ea8b0113e229ec5bb401b96560e24226831b085210d400d8515109e061c0b48d5f09de213417f85550ab2007202acb2f0042176c5984037918e01e2010cb2f07060154598852d004216344d9852705f100860108055165e2cc42b18037070601ec67b8a7b116a37ec226800710c61c7c7678aa1140a28345f882f30cde101c15b83f300ea1ecc697853f03aa2fdc00188df0ad6127c15283a7091101d65978325066900ce79e8b2f0c2a26041bd8f4d167633e437989971d7e334c744808d1d8e368c76d841906be24ec7ae89350c8e203c019402196620154595814f165e14b40508ebf1cd601546f18cd305ba2cac6b583ef061e2ed40a784b501fe35341a78b9d000e1e6c0bc8e7300ee2cbc5988563006e2a0457b87b311160ce42d283990bc63d347698f6d1df600846ab850b012a001c7b68055006e3b4c6b58b2b176a053c25a8b2f1662158c5408f4d1d7e378c7358cd305ba0fbc18783390b4a03fc6a6834f173a0e642f1807711161ecc57b879b1ce605e477d80211aae29a4301838319ee357c22686ab17d2148c53b8075000e2cbc285860315ee1ecc4458b2b029e14b407080e30a4e337c7068721014a219c5f887ef0cce1fec3fa838d16e2291a052cb2b029e2e8a03ac119158e099c1328aeb183633c428488f7053e01d40e98ed11a4614fc1f983010006071c33e40a183e62d0204ac01f1b96192460d4021965e18544c08f3d1676119467c86f3132e36e459885630706378c75f8e6b08c624747638da31db610641af893b1eba3d7c49a8a1d083a396419a8ba31d021a3443388c70d96008203bcb2f00aa2cac0a78b31064a0cd203ac17d02fe0aec6784037965e2cc42b1800700ea222c03b8b2b012a028c57a89f10c0e29ec3a787470e9a160c2d785cf0666372c5ff80010222228c60582a505b223c447188ef17c628140fd8229006e1de43b785270c6e31fc04d409580ee01d400387b316562cbc1c48b310ac6218c04a84e10535026e16186510ad9025602a8077165601d40038b2f16621d3c57c849b04821c841be847e80ef01540a7833500aa053c25a800700ea2be43d9807711161a344f888b514ee29b45d1808b8cda219c69380a9168501de02a816b066a2cc4597807705a214b4293407780aa05ac25a800700ea27c4346866d15f21ecc2d7888b1b961aac04588671a4e02a403b8b42811705ac5d14075966213a4003807500aa2cbc598832504ee13da03acb8d165501b63468c2e80ab001c03a806d00aa14745954075800a2cac3a5883f02c227d44f98c7d0fd5015600389a7000e01b45978055000e01b4597838900e9015659881f31bf61d4c3a8858311161ee41c4883f0d1616bc19b8dcb06de000441280a300e2325c05086ab15ae30b476086d100aa027c05640758ea61d442c187b9107e1a2c5b085af024e30746e5836f117a046461782c311062252036cb2f071215a4045807500d9022e5958cf702c101565bf824b0c920afc00082bd050a01544ee8605123501d60a782770d0d01b65978389166201b45958a9f03020a8a036c007165e2cc408f87ad0ad20e24345885d0cda09dc45e8a9f03022bfc23c80710fda10543fe85e7043202545bf405b927233aa028c61511b1013e30a8982808b0d541ac8ebd165e3b4c1aa8179081d009659588630535007e18f88c71c2e2cb200ec31b109e13e432d401b8902120c293806c800f079400d814f003a009400380450036007c1ca8b31023e14047628403036a013c0dc8eb0809f2cc44268449002e215200fc1011662140408f856503ca321c00f8277029e04b40ac8cc313160e1c0458051009e0b0402d89f7073a0b4c05f8a7908460f8c26a807481172cc408f85651986047473e404583ca2cc40038565008a11ac2c4855081070afc3768bc880d729a41054045800e2cc403587410aca0074052808300d600740038b31004a29e42b28b13161a1a2c42e8045072a3b142c68ecf19ee026c045801710621a6c42a8b7708ba1c7438b89ff0652052403a86ed142628643338c9c814b1a2c42e806919ae0e5446987e0813715942a5847908ee303a041c007166200940358017043501ae598801b000e37f423c84770a4e09dc27b40378e4e286c01b406586ee) (ReplayFast.packedGroup 6 0x3a045978ebd06ca178c6ab81250f3639cc0bc8e8900322e3476980451d9e00d47ae8f5f1b16101474240199d0239ac0038cd319ce1b8c59783651aae04943cd82dd07c20c3c0208b9d1d7a05e46dc889f001616941cc85e31ba62ed477d8f3d16623d346b5802108c6026444981bf1d8e236467c80b70de624e44cb8e59061200641ac803680a72cac6b48457042229ec5c68c7110c61c7c187879b1b823b4c0208e730a3e11347628ecf02c60ea474483991b1619bc33383710c86347c5508eb505e61f8c39c82b70066355c04c81f50c2a0fcc055403788b61f7c1d240339b7210fc1628ebf08c60d946ab4031966211ac4be401b8036001c019883f0d1608aa00dc007006600c400d8b2d165600140298af50142001c019803100c62cac029800500362cb40388037166229e44638b75126232f4052405380c62cac01b80531661018e01880070066006c59580050f722d840314037800e00c40198b2b000a006c57c8037000e00c40198b2b000a2cc403b807b165d00de59688c7000a20fc038868b114a00dc53c89f100ad01de34888271515018e57c8b2d118e222c3dc812710ba098c06182c31246024c537403380ee16345988dbf003639fc59688791bc639ac66982dd00ee3a843718ce7006602b45b78081061e0ce42d2897b0152050409e8601000e00c41b186331da63d347b6853500c627c46ab8f3d1ad208441408303069e3bec28f8e7300ba374c1e481070206119467c89910de63d9445f8f611ea23d042288da2815b00c400d8007006601dc056858d1b7e2cc2056c58d072a2cb430380370e8e2cc405689ad136611dc29382f8815b2cbc32b89d5004e2b74290828b0d9223c461140a99662159454040a7965a279c30c8b970c1e050c23a40a5965e27540d240778062001c3d9803300362cb403b8863001e31643178b2d150e11ec44588c713e20ccc4ed808e80ef2a0c5988c7100ee19ec303862f026d01de2b28a80806700c400d8b2d000e2cac01980a5166e038c07086e91662138c03b40a580c62caa050c9f107d501de59789d5004e2da40d54063918e0a5c6a2816b1745015614b8b2f0cae27540138add05161c9c4e289c6809b1ecc57b833117ed00ce018801b000e00cc09e8b2d118e1ecc57b8a7900c500ce0198b3108e2006c0038b2b02d22cb446380310f6601342b78b30809b27c457b8a7908a209bc5978727009a139c16185ff01d213d472d81bb023e09dc658862c809b19444ef886704ca2e2c136403380660154019801b165a231c01880070b5e0dbc03b804d165e01ec5984077980600dc53c85830085015600d80ec80670134597801b165a21e473f8de31cd6334c16e8b2b1ad60fbc18783390b4a25ec0038041173a374c2948ebf02362cc47b688c71b7200c4769807b13e200dc57b8d4514f229a40b58d57096a00fc5da8ce70f3639cc77d8032809b00c40038add0f66009c6184031806236ec598403f96562ed466982dd1ad60fbc6a6887101fd00c6026803100362cb40038395166236f46fb858900aa01c459580c7007d01565968a79114a1eb46de8b01118e20fc0758b7502ca082459785630fc233dc411805714bd013659880070062001400d8b2d165603541ca8dbd1bee2c042c4803f0bb62cb40028b2b0e3e1eb442d81d51692231c0028b2f16562cb406a803f150e1f4c595885b0e3e1d2c5178eb4807f20fc0b08461045500c65988c1f0062006c59688c71662001c1ca8ec51602162453c88a5009a2cc47628b0109d200c400d8b2d118e001c02a80df158e219c14e8b2b02c6199433589a50f9200fa02ac0f5000e0f4c00d8b2d114a29e4463897501da084c4f3866d08fa015472886c10ef5013659785631bf20c9467b82c714be382c1f58c7f165612d46888e211b2609bc393865111ca3622018c01b165a231c5988a79006237e419282c7066900c600d8b2d0062037c563829d1656197c3854031803639fc59688791bc639ac0038b3109d2227c66982dd1b72002c2d2897b1d7a178c5978ec50b123d347698f6d19ce1b8c1b28d5705c2049418780fd0f36013402e8efb03e9006e03b80070142006c0188b3115b60014595874b0b62181a050cb311bee00c203bc007003600c403b8b310b1a2b7401389d50cae02840fc891681430e5400d803116621634050852d1366149c3e58b5d16210286018801b000e01dc0138b3113aa0e542c6848716d2221c05080e101c63a2a050c9f116622b1c2e287cb052e0c745958cc5054a0b24146409585e20ba4073810f1556038c3e54077806213a459840318036001c018802715ba2f1203ac889046901ce0ae84f509b2130a01fc0f5066601ca018c01b00620c6c59889d5000e195c01f868d1b2100fe342815d17aa13d459584c310c6136416c8b2b0e3e11c427a8a7b02ba3b146668ecf02c623ac2498667049e08dc35a8d2c806300c403b803e8063006c0038075007e0154348803080ab001c5958b3100aa038407189b680ab2bfc336814f0192195c27b8265064e015203ac07500ee00fa03cc157073d01de5c6800680eb1a2c595868d04ee13da02ac43106b900fe7b6801b000e015454b8d57004200fc1ca8b311b7a162400d8f6d000e015454b8d57004229ec580844d1df63cf46f1886302c601d470980df063e0cd4163897080eb19bc7358db919a6)) (q (ReplayFast.packedGroup 6 0x2cc400e814f1bf62e0c0ab8b2b073e007c0518a7b0041007e0a78b2b18e2056c6fd8b2f090e0b64443864f0592331c66f858d07262cb4541803312cd0076003801b00322ae4001800b16622abc0128389014600741c48d8f01c603842c68cdc803b2cac6388a7b0e2a28345028231003a007c2c68131165a26cc23b86190a4e14143c240258016001c00d801900062af45978487110e06cc5958c71037a193a010c71500622eb200ec5af1146193a005cb31001616c4001400b8016000c6f4803d16620064003800b0006006c2d78b0f155e2af4553801d029e2e0c0ad815716560e7c638802101460094070852719be2dfc00082cf136a0afa012c0070032006c55e800b000616bc00e814f165631c45988aa7161e00840518a7b0ac6055c5c1839f1bf6222c5578ab9157e2b1c08c8867004a0afc38d84c502f628343c5812105ca194436d8663056a17142d984db005e19fc302856d108a1f342d3403d965a231c05381b3165500be0e881c9187900960a78669165500860a78b2b1bf6222c59780a50042195c4ea85ff0c161a341cb856d158e21144338a71010900765988019000e002c001801b0b5e2abc55c8abd154e007463883350d1a038c0708cdf0042028c1c48a7b004a0afc16886270a4e2dfc53940258002228c2938acf14090086150802e803b0a445958d8f052e271c0f98055008e038c070827f071e2d045bf8cdf19ba0b3c42789c105d600742c38d3d167a0b2c0d784fd0a1a0d3439082f709a22822005c01900360e54001858d161e2abc55c8abf157a2a9c0038b31007a0e542c6844d003e2cbc243865713aa222444382d90e4e025400580551bf6056c0ab8b2b14f600843568c23196e189c18b8eea8017121c597888713aa002c5958053005e19146898a7b004900f659688c7007a053c6fd815b16561cbc54189670066337416480e100862b1c4338494807b2cb41ca858d00162cac541803d026226cc23b852705f100f6597848700a62754443802f0c8a0094689403394c62cb4463888b165e121c32b89d50042238c1cb856d1696364c4588845139618d2012c3330043237447885b2803f11341ca858d136614b42938b110f962dfc0f780b107560f92005c3950b1a363c02a80e301c23372001c0070006013400c40038032006c1ca80031476293c5288a33000e2af40de8aaf157e0574022800b13ba2f1c12f8b2d09ce1cbc47e8d9304a208fc16182bf16e60b443ee8c530619002e003801b00322afc557800302ba011451d8a4f14a228cc55c8b310ade00943428b2d04de109a001c0030036006406f800b157e2b1c433829d1bf60a6c2b78b30801736a4001cb310032006c55f8003029e37ec5c18157004a0e7c2b284e08007001c00d8019157a06f45988aaf15722afc0228003146e372c2b78d83009a007c1614003800e006c00c8abf155e011479e86e319ce2cc477d8b0f11163db46f18e6b113e334c16e8db90016169455c8abd0ade3d340268d5500a600bc01083890482036c5958d6b007e2cb47408bb507c21e6c6e0897b061e39cc19d851f07523a24294808d0066013c1bd806f13aa27745e381191d7e3b1c0288cf90de6265c02080030dba038c0708cdf0a5a00f429382891c1a09b43908d5080832ed46aa81bd0dc6339c7b68db91bc639ac669860105863d9460588bf1ec23d447a0805b1cb207146ab85ef174624440454021800e006400d8abd154e2afc5578045166215bc0268053005e35547a68f3d19ce3bec587888b1eda2ae46f18ed3072a185401089d513ba2f1c4e88041027e000c36e805d00be1c7c3058a7b141a018c4318c5880bf3afc30a86e319ce378c735889f19a60b746dc800b0b4a2cac6b5803f176a0f843cd8dc1061e39cc19d851f075201941cc8529009e2cec1bd8cf90de6265c01e8849108a355c33c846300bd017613280c08083275475f8615072a35547a681bd0dc639ac44f8cd305ba36e400585a50c020b0c60580cf165635ac01f8bb507c21e6c6e0830f1ce60cec28f83a900ca0e64294804f16760dec67c89910de63d9445f8f611ea23d046d1805d10fe023408c852d038a3a2407185271aae392474040219da635547a686e319ce39ac44f8cd305ba36e400585a5185e180416180211aae0b84092830f0f3637040208e730a3e0ea41cc852902060dec4c880cf165635ac5da8463058a247459d8cf90de63d9445f8f611ea23d041308da31cb222247408cb30fa6226c1588a26803f007c03685c480df35546dc8e6b185e180416180211322355c2318e591d92014467c86f31eca22fc7b08f511e82016c75f8657098e01d2031c38d16860ad431b403d872a158c1258d1d013e0b3c01e8c62805f2cbc243865713aa2224017405f923a01ba029c68d0669011656f8867174500de0b18ec4806b0a7c40c4019803236ec598403197961e2450640218c062124284809a8033008400c8b2b0c3231c453c801b000e1c2c431871f148a2cc476281631a62199c45083448043017c5984019966213a4003801901be2b1c14e8b2b10ce2cc476281630cbe1b1c36740199bc639ac6dc8cd305ba001c44f800b0b4a3bec79e8b3100623d347408b2d1eda339c0298de31662053c00c8325066900667358db919a60b74003889f0016169467386e307c20c3c0208b9d07323bec79e8b311e9a) (ReplayFast.packedGroup 6 0x34dc21981f10086004c070831f158e109414b845d04d21cd4595404794f20e0c67b8be8808707c466f813080830b2407084ab008100de18a8d00806711dc1cd8214806304040184015802a0d945974019889a000c1858b2f072a009c0228cb713ba0062018c565029e14040fd85270669005600a8b2b12e600545958003166214040a781e5066a040464380fb01c2149c0c88cdf1c1900ae30b8e5080330a2c7164015808600540108b30802b010c431801900622cbc02383a3004e1c7c53d80031662014401586110c32190c5968057002a0c2c3e582bf049e038c00086968057218c0018b310a021c7c53d86810f1e06ec0a780fa8043142c59783950056009c010802710c6199c0f280368043014c0108643057e09146ff81e51d8900ae02d83950a16218c38f8b2f0cae000c0de8053004200ac0a2804d0096348436286b500822f7c4eb8044805706f41ca850b165e000c01982c30042190c01582bf17922cb40008897110a0c7c02287cb1bfe2774071812f08363b12029c0030d121a3442a845d089a0102010c003004217e44eb804516590146001874d0e8e0ccc3218001048a37fc76281f70a4e21545eb845d008100c63d885c88033011c1d1804314f6000c598805b00321a3442a845d089a062a00cc0470006014c5988501165e0e8c0138863006201444eb8045165a186451280190376053c07d40518086011c59780270746014c0018b310062016c431871f14f6014402a82c30c2218643218b2d002a0c2c2268b25083e3b3c07080e303ee091a02ac0030a02218c38f8a7b0d021e3c0dd814f01f500c6001874d0666190c0008249048a37fc76281f70a4e21545eb803080a72cbc023802710c6199c59881e5006d012e0f281631b79011e021804b009a06f45978003072a011c4eb8045165a2cc4029874d0e8e0ccc3218041000222846ff87dd19e63b12029c003165e011c1ca89d7008a2cb459885010c32218c51280190376053c07d4047808606f4025839500ba000c3fb804d10c61c7c53d8b2f0cae011c30c8043072a012c02688630e3e29ec597865700062cc42808053008a0c2c226842f0872107c07080e319be091c10a85571c7a04540ab858500a9014e0218b31009601340de8053072a1c7c53d80030e9a1d1c199864300820004450845d1a62215476281f70a4d011e5968045061611342178439083e03840718b310a02337c12382150aae38f42a4811502ae011c2c286b500a9017600186890d1a190c42a845d089a01043a380578dfe170202ac1cd16aa062430287ae80a7000c59885010c32218c51280190376053c07d404b837a218c53d8b2f0cae000c1ca804b0d121a34321885508ba11340b98041165a1af433081290e8e1c642e084410376053c598812116aa140414487010c0a15b44eb84210ee208ec3ae88b080970e540018b2f0cae017459789d5165e2cc4001822f10c61b2c02a81bd0e3e014c53d86570dba068c028804b0666293402b40538586014c3a6874700550176596830b089a011420f89dd01c2038c5988cdf048e08540fb8157008e1c9c145857b15ba333202dc86313be362c0f38ece80af22845834055965e27545978e67072a000c11788630cae01545978003045e06f443186570d962cc4029874d0e8e1d3c199802b0dda000445087270586011c0d18b0680ab2cb4185844d083e03840718b3119be091c10a81f702ae011c01b854b0dba1ad42bd80ae80a7000c28088630c32289400c81bb029e03ea028c6dd0c16246c0cd878e809f1f645e583ce80872cbc1b28042808b0c2c6c34043808613a4598404383662cc42c681f10086000c18583950f9603840224043965e010c16a8b2c80971134001830b072a1f2c21480e101c6277421e82471c7e18140ab8258808f1134001830b0a020e543e584290a4e277408a8236808b14046438e8a80832cb402082be808715bc59840418dda1cd201fc4ad019605c4025403d90ce217c563403390923912018c86308ba304c703402f84e61c9200acb230949004600880151d3d00ae3218082803b2bfc00e402582ba17c2009c0e1002500862fa8a9480370b5c13b802b0789000e0f28002802f182415f400b9602007a001cb310006006c0058395162a336a005c00b00422cc4001801b000e27dc58a8bef002e37dc38940179bee005a010cb310036000c58a800700162cac6fb80050f5a2bfc0f1401d8f5a1fdc38b819280331c7c543878e8017002c001801b162a37dc5984017800a21bc3d680051d8a2c042c4801e8017000c00d8b151662002c4fb85651999002e0018b31002e006c41b8829000e1eb45f78b15107e00646fc8563071211ac23c86d31602007c0028071004204645f787ad1052007c03880eb000a20dc41f841519de179c5bf82c9001600144148b13161a1eb4116866d01260afc69488831855006600d8003105220dc5988017000e2c5459789d5117620fc32b8e3f00322b8400e402188d62cb44638d5b14f2229402b401f965629ec60a401d965e27540038003107e195c45d801b16262c343938ec1111217146154019965e275432b87ad00322c6c1618203039e235c3f683a30271006659789d50cae0a2c6ca83a3180e09746de80051bfe2caa005c9cf1da1000e001800b0b622cc2005c01900362c3c0058003155e2ae455e8aa7000e))) (q (q (ReplayFast.packedGroup 6 0x7945958a930a32219c3868b310aca005c00c8ba1195e005410f80010ade002401b4019800615940f2870d08ee005200bc003166215940f2870d070211dc00ac00f18d6331a002c003165e10dc007809d01ae07942b48389078600146848425079a2fac2478b3080270e54001800f0026019c04b8c051659004e001800f166211c40338c41072a1ed41c0400b8aca079467b8b2b0b262a4c45b8d53030236f4418800a802309e4009400d807206dc03040078aca296a002cb2f086e008a001c007002a1a3400880030626102400c8b2f002a1a3400b8b2d000a0044345868913ce00340b485d10b1e219c6088aff0cda00b45f8871d0e2e0f7200cc0150d1a00441c88002802b00440018015001a024459840158032005c5968005019200b44f380148033000c0088313165e0014598857700f9005e0088003001a0374598400f872a003a009ca6b14d2081a007c01900fe2cac00b874b002631540c38c010b260c5c5988df7094a36f458087ad003e2cac38f8a7b0e960c140074019802e01fc42f8b2a802f004c06b8bd71662004c13e80d700fe2cac5498c5b04d6219c00b855d05920064009839518020c5c06b827d04d6219c59884a508d61ecc0f6401994f63b3c38f805b0f7a190c75a401781ae316c1ca80131622157407781ee802701fc009803b1659004e03f8b2b00261d3c3864013872a079403f8013165a005c595886316620e044fb8b2b150611ac7628b011bfe1b3c60a88a10055005e06b827d002e01fc596801302162cac43187b303da11ac59840178a8e00c2009c0d703e2377c62d84df0032035c59681f118b6377c26f88c700fe2cac14c803d0c322a4c31080b3150616cc465801b154e2afc0f68017002601fc5b68b2a8027004c598845d08ee337c073865905e6027c5a884b680372cac5968a830c420b1c52a8ac303d900662c685ea802f02240148b2880272cb45958619116216843aa8762801f1ef4321400d801a2cac002800f171900365958005171a2cbc006800503ca00445958a7b000625d4431802d165a2cc4238803f1c2a19a40de8333003a190c068400f800600441898013041a038c191400d86420042004ca7b0f7900160088005183e2cc2002c009162a000c0088005003610bc6c8839503ca038407186e906ce003428b81690a2a00d4017400d800a002459580111b22000c00d800d154e28ec528804f000e000c69b8b2f0cae212400c400d81c2004407186e90006010c012833d09b100160028011183e2cc2002c011001e002455e8005165a001c0de806919c100160068009002e00140034017965a0044001815314f205dc4bc8655036600841f6897304ee034c55c8aaf001e2afc3468867032e2d545288a4f017209bc5f0863902420b0c333810d002d0036596800916560044431861914a21b3a004c009001a0014003400d801200440c38009001a2cac41f868b0f5a1d2c42f8838801300440048003062601041c8801300b2038c22486e9006600440b4800304f607945f58273109901060088009165e0104022847116610116008816900060c4c019839503ca3a642e982730a9616142b08282808327c422880068067000c008831309da104a010c01102d20e54001831303ca100c32a8e990ba6357c06985850a0e0a0a004c003072a00445958b31000e11c453d800910921ce402780451a6e2cbc32b802119262e4c00c400980222cc4238800309e60e54189815d004a002400d8d91006613ac28980e30a4e01cc20d8115067a302470781848013000c1178395001210cc0204009800608bc5958b2d0c320044598847102ba0c4c53d8007072a2cbc32b875b00122cbc00389f108a10026649871f10c61c2c3c28a351496294c2278041001215ec17d87a907ce240c159808f0fdd002600884710006294c1ca8c9310c61c7c02d855705b22cb430c815d14f613cc2178439067a17dc4848051039a38d43d88667001224dc3f84045812e2cb2020c011165a1c2c5298b2b00060c4c214830d0081010e0088003004a057427d8ba303ca09dc3948185010e044c2ad857d10e9010639a826880772cac3a5870a806f165414d403180f236aa00ecb2b14f60932008c0070021006e1ca80448023006c008800304ae00c4595801d08660e2415380371622215418f831108362cb422e8a79114a23b4038807b16610076008801b165e01043d6825700061a2c016801d10ba08b401d84bd12ae03b442a8119082a051c65440418006004400d8031165e08bc59581f115b6095c001868b005a007401d895710aa117420580710b1636f4598403b90ba1a2c57f8003007619b40d889e7113100ee34d8b2c8063004400d80030d3608bc3458acd1659006e008800516561d2c001869b0e162cb200acb2d114a29e40768aff0c8600ec5964011802a000c21980490006005469b8b2d003601a41b288c714f20dfc21980371662158c1df809f1836239c6c982f311420044670841b059206f40238abd1d51006e00a837f000610cc01b8b3105ae006c01880411655006e00a80031a6e2cb41bf8433006e2cc4021804b118e29e44f88af7009a042c1378727029e000c280801b023e0cd432b89d50c81010643180031a6e2cb453c837f08661c2c38c874d0082343c21d837f1d52343c66f841b1bfe0bcc13a404b96460652021c37f0006) (ReplayFast.packedGroup 2 0x47c661828f109a35045bf80e51c8e2bc40cf819d05c605b2005c003001e15940f28013072a33dc08f8c6b01ae171400084e9136e002c46180110a05002658a8521188d001e1ca80010026000c00781e501ae1d042e28a691662159467b894100d62c54596897108f2001c2ae4001872a000c0078c4101ae)) (q (ReplayFast.packedGroup 1 0x330c04f800b004e164c595800d01ee002459688c319be02ec001800f03ca15940038c6b072a2cb44618e8b0afa337c22680d7029e3434149829f04f2) (ReplayFast.packedGroup 0 0x59880130006035c2e280070002001400781e504f21594635811f1316))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000800000a000000004080000088000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000800000a000000004080000088000000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000800000a000000004080000088000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 91, 115, 122, 157, 159, 183, 205, 218, 228, 231, 235] 0x8900400200000800000a000000004080000088000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

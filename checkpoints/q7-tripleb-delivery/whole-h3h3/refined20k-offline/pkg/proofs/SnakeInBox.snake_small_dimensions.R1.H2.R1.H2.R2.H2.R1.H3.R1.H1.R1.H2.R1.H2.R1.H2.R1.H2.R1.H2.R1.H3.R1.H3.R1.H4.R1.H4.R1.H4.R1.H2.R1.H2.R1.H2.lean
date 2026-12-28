import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x109145) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c440871)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd45a1246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe0dba24c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2dc4f897)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe3dc037e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120810)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16d) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3345688d)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd5da4346)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758723e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xfedf625e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469855)) (.fork (leaf 0xf61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3946686d)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd259d338)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeb5cf252)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1101a1) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1288a0)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f44087d)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b124a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5d64234)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe25bd24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd1d9c244)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b897)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf25dd256)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1d439863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10413f) (leaf 0x1be33c4f88f)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e639471863)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xff5f725e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0x123816)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11a804)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a8a4)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbcd722e2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd3f8)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e440879)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11d80a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4e01c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf5de4258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb5563234)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12781e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21c434867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd85a9248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043e841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120890)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x17e2bc4f88f)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45588d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c5786f)) (.fork (leaf 0x10f18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11b806)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe35bf24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462855)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd2d9e33a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a824)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbc5712e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1941a825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10616d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc4087f)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe2dbe24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd1d9c336)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c4f89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba56d236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xca58d240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0x122894)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de33c5788f)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x15e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c436831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe3dc024e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xff5f73ec)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123896)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4561234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe05b9370)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f43685d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc35863)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbd5732e4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x102dfe260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b403580d288cb18041304463845a06541114461938a17fc3274457830e089a228c38f0716098a225c61b081511260b689c4884b266c4b8891d1361108e00489a11246261c4d944218dea1bdc4ec441f8f9229e43e64419915e22c413044178fb21f4c132441587961242209c87f110e2762207c831081d10464c28751120223a2207c83304c91036155825e881717fc45885e0880f271432c8a610ca50fa61e883e913021002076c0ed01de098a202c4b90909100639c88f911810ffe24283fd86620cbc12f43f98f9627221fbc32d0656097a1fac2fb0602098a1f7ce2d1c790c3e1878ca287d70c3c65043df861e327a1e7c30f19390a7e14f8bc2878b0a7c5e043c3853e2efa1dcc29f17790ede14f8bba856b0ad45da43a3856a2eca1d0c2b517610e7e15a8bae873b0ad45d642bf857e2e621ccc2bf172d0e5615f8b9487270afc5c94385857e2e421bfc2f9166d0dde17c8b3486e30be4599436d85f22cc21b5c2df16290ba61748b0486cf0ba458142eb85d62bda182c2eb15e90b26573830505922b621b2c30515a90d664e0875c86af27042a34347937a14a213fc9bb04fd04664dd81188687217c54088628683271432c8a4f0cad0cee2ce89a70dd50ce64e18035019d0cde2fc8656866719742f5863a863b173c2e889d886371cdc47c88c2862f1cdc47c8772862b32d465b82918eb60a444e4430f992e000464c43078d761af435f86c104ca0bbe3f587ef13b10b9e0b489c485cb01b403342db961a01e458742bf971a0a1c5c742b5975218145d542a1978a2f1c0a6c14d0c42271214fcbb7052a2ee206dc0db16c5002e0058b7316c60a8400582f505f22dcc14f8b27166e2d240058b7516a62d72150cb3b14062cf214fcb63163a27e458f400b860e0ad417c8b3905ea2cac1778b1b05d22c2c17382a1057e0b6c172829f001638ec71c8a9a8017002c554429f853e2ada172c2e515810b6e16d8ace857f0afc56f42a185422bba173c2e715f90ad617c82f505be0ba41758b4d169e2cf459b8b2716522c7c58b8b0515ee0c3c16482b515ae2b645698ac7027a2b12187cae70b562b8a183cb5316c10c161828ac304ce2b12182c2b5158d0be65968293165d0bd616f82ef16310b7e17a82f905be0b2415a8ae915d62b8c56b8ad915a62b1c09d8ac485f30bac57c42f585d22c1a177c2ef05d60b9c57d42ef85d22c22175caf100062bca174caff04d22c02173c2a105be2bb2150c2bf05422b7215fc2db057e2b3216dc2e505b62afa172c2e505ce38e471b8a9885cf002c55342e5853e2ad216fc2a105922b6a150c2bf05422b2a15fc2db057e2af216dc2db05be38dc71a8a9685bf002c55242db853e2aca164c2a1056a2b22150c2bf05422aea15fc2bf059238d47198a948593002c55142bf853e2ac215ac2a115720ad415f8e311c5e2a4215fc00b153d0ad614f8aac85430a8415a8e331c622a4a15ac00b15410a86557829f937e2aaa005c9bb153900260048a4700150a760048a4500150a6e0048a4300150a660048a4100150a5e0048a370015001e0048a1f0015001600289e9000d0a5600289e7000d0a4e00289e5000d000e00289e3000d000600089e100050a1e00089df000509a600089dd0005099e00089db000509964e089bd13a9098e4df89bb13a509864de89c113a1097e4dd89bf139d09764cb800a84b7227400542599136002a12bc897001509563b7800684a71db400342518ed6001a124c769000d091e3b3800684771d9400342178ec6001a109c761000d083e390800284171c7c00142078e3a000a102c7190015080e38b800a83ef1c5400541f58c2e001a0f9c615000d075e309800683ab183c00341d38c1a001a0e8c60b000d073e3048006839b181c00341cb8bbe000a0e4c5db0005071e2c88006838b163c00341b18b1a001a0d7c58b000d06b62c380068357161400341a98b06001a0cec561000505d62ae800682d7156c00341678ab2001a0b2c557000d058e2aa800682c3154c00341598aa2001a0aac54f000d050e2a680068283152c003413f8a2e000a09ec511000504ee28780028273001c2868004826f001c2858004826b001c28480048267001c28380048263001c2828004825f001c28180048257000c28080008253000c27f8000824b000c27e8000821b000c27d80008217000c27c80008213000c27b8000820f002427a800a820b0024276800a8207139400440f7898e0022074c46d0011039e1e2800881c30f0c00440df853e001206ec29b0009035614c800481970a5c00240c98526001205dc265000102d612f8000813b0974000409b84ae002204cc2530011025e1288008812b04fc002409382760012048c1390009023e09b8004811b04d4002408b8266001203fc107000101ee082800080cb040c0004063813a001202fc09b0009017604c800480b7025c0024059812a001202bc09300090156048800480a7023c002405180c60002027c05f0009013602e8004807b0164002403980ae001201bc055000900ae0298004805301440024027809e0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10ae21589ca82d302bc1348085064e064c0b4477390be295c4334771843e283411144ff916213fa04fc293013d196632c89c48caf195c4e2476f80021c923b6c7c51391138614e84e081a7034c4e144239116108a135c00104d5157e001855e8ed71eac4e347698f52271a20fc41f13911d9e3e789c88ecb1f1c4e447638f9227223b0c287021d0f1e14b83c68c330a5430c475d84d2019a066c0cd1385035e06b89c2819f033c4e140d181a2270a168c2d1138d1d6e133802c82df05bc4e242cf859e271a151c005054501860018060886710cc4e5442d885a272a218c431139510be21789ca8bc30a1c2f042d785ae271a169c2d3138d10d621a89ca8e931e844e347478f46271a3a2c29d13611c563d389c685ef0bdc4e442ed85da2722293c009136513a61348562872b002427442eb922e128c45f4035806a149c4e340a7872a029c5c08b8316f22ddc5a989c301ea2d8c5b38b5705d60dc659d85a11679029e1b88b630e2a270c5a98b5705d62cec0538b3c8e5b061c11f82288e470abc158825e8e4327140a3812d05cd1c7e42e8a7f10c51c765fa866517ed1c6e1ea825e866f271432e83368e33271420383210cc20992351c6a315c90dc61b88b6a8cff19fc70047178cfe37fa38ac37116d90b6e16d8b108cab195459046518ca22712389c7a5138d1c3e0db8a0703751c0668583031a191b0e62086c318851bfe6a988351aa91bf6159885e8deb31f43888c7a8dc3313c6208a1d18851aa668587db1a191a9e2c080870d59117e4e180cf13fa033216cc45f1252272216ac9c705b227ac16a407b80f6019417346a588aa10aa327c4170c9e09920b8c171138910ae2198a2b0855169e4e180d713d6034a28ec5230f450dde0d381a504bd0dae2bf85ba8627271430185d685f317cc0dc42f385e6272217ac2670a390b7e2fd86bd0d610afe3fe87f904c10ad61c6838913ad0a7e68583131a19036e4308a8310b9002e35286a7053e0ad41748ba7057e0ddc1b5800b05be0bd417c8b8916ee2e2c59d8b5301b62cec5bb8b0d0166270a06dcb151652036c59e8b790b4e2c7a06dcb37164a2cd45a58b5d01b62dba1b5c36b168a2d4c5ad437796a60ddc5ae8b7100162e2a353c2a117a11a965e98be087330a845e742e987321a941b88b7105d20ddc5af46a5970e0dc45b58b63170a2de45028b7686e30ba45a98b5a85d70b245a042e985920dac5a342c986e21a9435382e905d61a8c16446a785b62c4a352c65516451a8e3518ae10a8a2b8a351c9c90d462b8c2a18ae08d472714571804b15c11a7e644800719151a76661800519891a6666882b319a51a5e6be83bf1afd1a566e8891b1ba519fe6fe84a31bf519e670e829d1c3d0dfe71280091c4d0dde1b58b4b06fe195417a8b2686d70ddc33c82db06d519e632a8b248ce311bc130877f10b919be30187030d69199e62081f11885195658e8581163d05b6301870308e105a60378066811b27140b4808d02d9194e14482af04d5193e39a87aa8c571afc35e84168c43095412388c0863f0c7c3ed89c68c2f15cc2de81c50d6518564618a7711890c864e285d7039e194a18cc3210632098a0c4c1890316097a309c43b0882275a308c4a703be06da307c18b00cd18360ed8189022206ea305c0a90156097a304c3e707ca097a303c9c9077e0bda2fac7e90fe60992159c9cb0f060acc4e441ab8b7e06ac2dd45e387ea0b4a2efc49d07a212420eec1dd04c517766dd88fd1b79176e41f884304c917664328a5910cd06e60da89f30371175e32789c48b9f272c2198a2d085916be440888b13b1137e25c84de8b5b269c40885a310b916ae338866d13b116a6337867513b1164e046826288df204423745918d121a1c2c7c77b04c11636407877b10bd162e32b8a4b0ca91626256834a8b0f28240b745858d9e27622c1c8ff12022762017c02f13850bc617889c889fb223c27e456b97f6303a0f0cc4103c2310a2b0c61b08c115762b986b28a9f18042a7455b949a17122acc9cb07b6114c2944557925614ba2aac759124e11fa2a9c70d0af21a3c26345518bfa1ab22a7c98b083215364758a7911dd152e31185478bce178227ec71309f914be4e5842b147210ba294c42b1395146e6f282991bcd146650c821e8a2f0f4424745158eee21921c8cd5307223552289c32509111446192848a8a1f34bc69f450d9b120a5c6c545039c0e140a285c3db09091426519848c8a0f0f44243450593921174178429b85363842281c29b1c1d140647b88f513b10efe44983bf139113fe30d85ff08d513f64d089b289f7123c50b848489ef13dc2e044f98442285410e44f79496170a27ac9a3130e1c2c4d944f391d22a3c47644f18bda0992277c9c908ba0bca276c4a1031a122a275c4a10915130e4c984c289cf0d3c511835089cb271422e844889c7197c33189d889bf063424844dd938e1e8c53e87a08537382c14d8e0c899b180c47344cb8e1a131a264c6930d220982263c98b0987180c35644c18d1e1a34130417382e6271225fc6b714de1aba25dc88d10c112ce0e281d504c912ae3278a650ca112963ea87d713b1126631a8a650c6511fe4e487c714fa1f120ebc9c70c661e940eb841688e71cec4b988be88e31a2c4c586ac88df203c130446d85520a9412f440d855a1032235c2870d0617942f044679386)) (q (ReplayFast.packedGroup 6 0x1b34621462b8e3a2f941db455d882e18ac2ae490b8af21ab2164cb53059124266748cfe8cd72fd43358bf681a7034c01b80ce920b01cc1c784e68737354c1cd8d54920727142fc88ef03e6195a480cda31b6123fe368826491e716043c647c7938a0c4c30187c691cb306461048e3893e1242470cc410da2310a2edcd530bb635520e8c6b303a21ab239fc73f112923760c8819304bd2366652873d194d22d66b883b11ae51f1e0aa8656884b1f1c21287c91ad21f2c1e188b4919f1aec467464f84ca193c39a876994921da2420c6bd108103e65bc8b7701f203f413148d58bc209823a6c74d105d233e36089d89197352c6ae406980d21d7245dcca504fa329a45cc14b043922de3a6876682c718d40b1863a916b1f3c6ce88b11b4e22ce6d98dc091631f541f5829b0d3a0d9428183a28b7b05640b585bc915f1afc13248ad848a275a455c61b0c3e098244fcc2118691f7e3ef89ca8aab15042aa489d8a46098244dc8910afe15042dd42a38546098a290c52105e922660fa81d30d69225e39d88958e8e05943b54893832a222e250848690fb21f44e548818af613a243fc9cb029614a243ec14b10f7117429448798c0615fc4c986ac90271fbc40948758be2246c46248678dde208c375485985b210ba427c2d908ba1db2399c7330acd058646287ef02c2059c319484584c21c2c17a48418bf61ad241ec581010a16ea41dc6ef10731874375483585b210ba418c27907160d4a365c4b909f519e620b86cb0cf103fe08080ff13ad1c2e314862704c11bee37d870b0a0120a60d585bf02d61fba412c23d0451208e312862304c11b1e2b986c70d5d207e29182f49037188c2a3481784ca105c3a787669027231c46287370bde0992406c8c504a222fa401c86d10e61402400c8a3114a09823fbc72f0edd193e32789c68fe715cc35f87f18d6e298c35947e191461f820bec23313ad05de0bb817d08a1062612f8189021d1fbe47c88fb04c91fb62b785628b0f27142c384488fc31cc42b347df885a283c21a471b87a61c6a3edc26f04d51e0e250819b09150f8e139826a825b04b43b043e187c60f8412f475f80ee0d2a37bc08700d61e0a351c031029e1d6a34cc59509d11a5e4e18035075a01dc0674695915222ac1304679894a1b1420b43ad875a21d44e344258722357214ec873053a1bdc21240d19386035c4fa80d08cab10fc1538430873f339467d436786ce0e7a2a7cc4718b5152e6238c608a93307461844db983a30da172c2e5181d11b65eb8bee876f2f5c5f4439d873a1a6460f439d85ca1a5460842e5833e0edc5fe419f833e0e745f542a184d2004c1fb82e4833f0e141508bd8805b003c0068267008a11b4016406784d202a4036819f00cd1316092810b0a9d11a614388ab0d22152a1e0c9ad0ebd0c164d6854885030f04140411f88d2047a08ec4c50239093626d824c85930b245b383050cf22dfa1c2c2c9070a19545b4467f8d2e19fa28dc51b0d451f5634b86a28fa336e46e147cf9b6e370a3e6cd9f1b591f2e6cf8daa8f9335b41e747c79aa235823e2cd4f1ac11ed66a88d5e8f63353c6af47af9a5e35023d5cd071a391ea66848d1c8f4f341c68f47a59a12347a3d1c31519e10c3e633830e8f4331a41874791987e314a38bcc3d18a50f1661f8c548017002c60342c9878a0b245a143c5967e2d621bfce1506fd0e8e709837e8733385470c43659c263862053c0a717e1002e053800b17e50ba61b28bda814f1c5c1cc83c50746029c1748ba48e2f0d945ef46f586ca2f721bfce1706fd0a6e704829a8cff37e433f46a39bee19fa34fcdf50e2d1a766f987168a37373c28d46979b9a146a1f5cdcb07d50f7e6e483de879f35ec1e743c39af20f0a286cd770a1a1a5c6c1450d8a1a363a18accb306290ee665883b8874332bc1d0439f99560e7a187cc79061d0e4e63b839286db31d41b6436798e20d9a34ccc0d0d2b2fe41dbcbe7073b0a845ea438596fa0c12150c67905420edc1ce8b9f16f60e12150c2a1179119e65b28655967e2d5216dcad305b50fbe56882da86ff0fbc1bf86791c450dfe1bf8e2a87df0fbc32a86791c4119561bf8e288a37146c6f186951bb1146e28d8dec87d70fac6f086951bad0fae28d8dea87bf0f7c6ef86951ba90f7e28d8de8879f0f3c34b8d86879f14346c943c387861a5c6c243c38a1a364218ac3c3079e0c5466043cf8d3a333a1e1c69919b90ee61dc83c3062a32fa1e1c69d19990ee634c8cda87430e841dc831519790ee634e8cca87431a6466c439f873e0e8418a8cba87431a74664439f8d32335a187c30f073e1bd4643439f8d3e32521c9c3eb07261bd464243938d3e324a1b6c3df06da1bd4641436d8d3e32421b3c3cf06ce1bd464043678d3e323a1b2c3650786029c5d183a086cb0a845e64305860a0ee41cf839317410c161508bca85b70db432a82db06ce0c141b286a28e4b00d44e1460f9bb60b646ee43ff89720ffa041c2690106183a087c287028e04b4087456780021dfc3aa87248ac709a42b385628f1b09a403580668ca70004329478784d2028404180668a2f127428b4547850e151a3c2c269010e019a3c1c2690c1d13f6134806d064e019a004c00909f915562aa89c88ac315844e244f5801213d2125c7110495115e1168456862f001418b440b850e102a225c2870895) (q (ReplayFast.packedGroup 6 0x22ee0538c048f9b27343e643b9939a36a218ac3b911760c546794a99877233ba54bc3b919d929ce16c89ca846b08d44e14817902e2722538c13114e51cae3a5872a941b29c450644258252109243ac72304be1c6c513475f895a1d7a1e6c61f0b350a2e1e6828a8e67228c39946a3887e21d232ac65513950f7615686a285430034150428d85560f7414645c39012170a54ac7dd06321f8c3e448a9901e22a24dec3d3064609cc32949b99372272a3f0c7f90fc1135e26b84a3127a122a3a0c27d137a1d02236c60f08d92a4e26c89ca952318242434a8f89aa121a542c60904d529f639d89c694f710fc21643c39ad20f0a0a4c14914ef011c3ad4a738fde17bc46049cf8476099237ac1950a8708b40db43d987ae0f6412f40b1815e02c412f40558dea1f2a025c04b0a862712029c05300aa06da13fc27d04fd14366ac89cf1ace14320c2c2a7149e1bf202ecbf5030a2fda02dc05b00c606da02bc05700ba06da487c661121d29be38286ea94d71a24343826094d307cc1324a658042007c07c89c292fb25f43a2472b90021cac3b74a2f93921aa44e3431f9a1628bc6864311863e0c444e4458f8efa163a530c487146a123252fc9c9111a15043b14913938a052c48948b79392221445b4a5b911a16ea52bc5770da229563598a5f0d61255e4a889570ee5037e06f826294a730b43618c35189506f62568077037903d64e18b5301e9293e43789c683bb076c0ee4a4b89421242523c9c50cba17dc32b4a45900a20241304a43901215f42744a4182a60034156803114450b4601882d0947716745184911887a2442370cc510dc230b461a4a3990de1fec4b5858d04c128de19284b90bbd087611289ff043928ce3f788ee9463201c444871e9453061c3084a2593920bcc51282f0944f0a2419183e292cb1fec4b24a2384be182c3ad4a21850e1032486c90d11c2099250fc0af1431178e4e3843f0bc5286e21f89c6943302143ae4a178142028c12f4a15939a369a489c45d05cd1bc637889130e89283e03b8a08941b163442f877d0991282e510834e8b4716942d1826094130eb4437834e8e7b17cc45e4383870628941c0427d84fa1cf44e34a078efe22c24fac35313ea0d32185c0d50616098a502c7050d59280e1d6885e851f0a4414789fd91e2298447549fb92e622844f949f990c60d0c30349f39182296c46349ed8d16262c4b345e3938e0a9c2f149eb822a06ca4f4c7570edd22a645489e493cf09f4398834a93cb1dec3fb40e9846a06ca073c0e701d2275a49ac2610d2a24d24f1c46f12cd278630e863a910322844c489668b87165c440440583421012079c5bf14a2170a049c1b3012606da078c0f101e6275a146c323051a1f6a4efc5f1123618d24eec7071075276e04384fc8a8b246c48b842f054e271a283c49d0a0d012e025854513911e0e4ed83e70f0618224edc4a1091a123c0cc83f68f070fdc3c142db87560ec42ec8777138d03d616482db01ea2d8a4eac5990c4a14ec40f42cf938e0b3c51582d693a327441a449d380ee26b425689d194620d2a46cc325116b12841a548b1911a167442e47c9852a0992212c6950fed0fbe1f788b511b2346c6968d1508491e8e1f788b08cff0fbc33f46f5916a1f221efc3ef07bd143645a850c8c1f183c37a436791760d9a1d0c8bb07410ee645d83b8870b22ec3d142e98c1e0ba2053c60f014d0b6e30782db07090b2630782db05910e7630782db073a30da3eac3ef0fa9146e1f7851a87d70fbc1f547cd91b21f323e5c8d90f950f0e45a83c2879f22d46b783ce939f23646cd49cd91b2367211fc23f08ad27062cb881110b926fe0a2814904bd26ee0a8815304bd26e62188a11086926de13287ef0e9e23b2494c9290a5126d606e82628c6f18f452d86369367272c22e814f0a511db64e48541124e1db24d8cc4103de310a4d7c9c7060200cc16b49ad80ee12b41a449a9845a1dc24d1c98b0c061ad24ccc7ef114215324cbc8a10fde23124a6c695129a09824c1c14b047a0892172c23f014a088a0cfc2db0c1e067c2b582e50e3a2f924bbc2d312e30bf417f89d692d71df44b2c86f10bd258e296851f05e925863808cff19be33a24afc6af14d21ab24aec7050d12242a4adc3bf111a0bb24acc45d1395255603b89c2929f0a44303494d92e61cc445f400b8c1e2f4c4a6800a91b336544538d968c1f2e6c2f98b9c87df183c4e542db85b61c941f748bb917623644e348b5916a270a4a6c2e9014d252e2cb857909d1252622984368b37166c29c881e807700ec017875a92830e941d789d68c2f15cc30b86ad0a76119249dc3ad0ee524162cb85790b8920c6482883104c50e1e1df8889070d1c9e393874b0edd03d65bc80f516ed08ee11d88ee9273271c39b876b04aa22f249ac72f117d02b6056885e9267165c2cd82608e7f271c437873e92630eb4432413d827a04ec2dd41438b82050c2dd492f8296090c27c492d922e17c424c428b84e60a2c13544ab89562712328c9c50cba17e4328406980fa01a211dc23b11cd172e2578493092117262e585c913b1193e4e384170c9d10966958d3d1a961092495c9c7082e099439b876a922b262c42047698ed21daa184c30904c50cce32e85eb0666292431e49118872275a45cc23d1171243e32e82648e531ca43b7418397ea060c5fb490d9882) (ReplayFast.packedGroup 6 0x1af430c47c98ad6308a34fc56b0a910e6e6a98d5507361f22281c69f0a051f2642187c8964b16042e24b239a2a2c2c69b4b21961e00144864aff984630b45298c3515fd14366a3850c86db317c1b64b1f8ad6308c61a49cf851209aa481c4af092e122a459c903139d1e8e3e78a1511661e8a58ec65d0bda18e258dc04301460f7258cc59504c214ec17a469d8d3a097a016c0310059126e1fe88e2846708cc1d9849a8e5b0294116872c8e131c0466f45278e12149a3e6c9c50a821f3258bc1150ec11ca63a587288e330cdc4e282650a661c62115c2390456089258ac3770909234e4698614872f0e6c1318d53072e3552589c131026a2c32588c73906cd2c3e62081eb18852c363f788f10a9a1d3c2fd8264960717ec2a64af985260992578c6010a8d293658182648ecf27241fc8a4d0ecd2ad63ee82648d3b0ff432944938d3a140a246c45912e10dc624984b1091903d61b880f487df2ad457c83ee833f2bc41b8819e8f472be43d147af956a1eba287cab50a1d0b261b882c88ad72bc42b5439d95e20dc41ce400b95e2002c60b8c2a85372be414d450395f2140a585cab51a552c265788c14960f2bc46094b05956a34b2581c9c90e9e205c52683f88ab7156c2e048af8eb223c201ec6bd115d00de01e8037078d2c06251807713a12bfe6268c190a9117a603b8ac88a5b17a446f41e783ce275a290c52d0a41152e2a5836c95fb223418443e1943622c206fc215043602ac05483e1096e0c94250849080bf0454565404d80be013406f439587760e5257dc5790a9d0c7e67a831f19ed2be670189951c092bde61d86e082f305dc0bc82b495eb1c2c38386ea83d707bc0f5826295e706543c84af19812065c6054aef88b211340ef477f942a36ca2a7c77f0f020982168c3ab05a112fe228834c86cf23e4463418f8a9e0d9a03ec07d031e084c57784bf1395178e4e382630066178a577c13702661fba033c087064e019a576c2a712e2275c22682f695d723e44f94ae988a20c941aa483f875620fa573c443085d2b961308a450edd2b8e4e4845d054e0bb2570c777056621f44e4425186e203d2109c21304a227f2288c4b90a2129ce43782bf0ee5195654b8d0289db1b9462b44bf89aa28dc4f941fd89720c942508489147e13b20fdc08706f901f6301823b124e29cc57089fd042601f40ca89cb03f6127c4f941fb89aa29841e889f283cb0f443c841b587ea07944b8407d84261d2c148868d0cfa13040cb826713962724301807d036a27240fd89c9139628440fe89f304ce272c25686550e3601bc1f881b283f7272c15389f30a5e10fc25689bd03f626e44dd806f07e206ca0dac3cd138d01f657182a713e610fc25689b90e3605a403783270eba160403e870d126614e425f85bb0c0e0fd40f581b495c70f344e341b5822e06d2570c133026e1fba56fc76f04c10f363be83cc95bb15fc4174adb939610fc1e889b895b3052c41248798e1a21e241fc27b13a51f261cb883f0f910c6668583191a192b5e1b68c4b18bd2b562d083ad068522ee191825e8d8b1b1430c436d91760db21b3c8bb06cd0e4e45d83928f4322ec3d0430f91760c3a1c0c26308a209d41a8408181020e023e4c7c904c5286e3bb8a1b139527360ca822d13992b4e26a88b88b231df42c84ad1809614e41734acf88de0a1c43a4acd83360cc4042878c91cb313c37086c311c92b2e25681b29593128c4ba81b293ff110c21f86149173260c4ff88b8958f2fd43398bf6864327142a0870706411f8e68587e31a1929a6221843f117918ee0b18a690c75226e386889a8937126c2704443888624644e34a8b91ce2a2c474430990de1ddc2ec429f9a16343414f83088cb3196432b804b05b20bb2562c63d1493292431d465f8dda1bcc4ec44138cbe198c2094ac3800a09924eec9a70d022772560c57b0b75235608581250c36179c2fe88d489df27241fa84ee957f269c4f64a3b934e28ea55ec8850a29077e0ef81d913ad27be4e482f713de0bca341c6830d0a09823a1cd0b0bea34322f5c5eb0d7a197430c43c187821d0a55dc0a513852ae6388870308c52ade30085e0917731b411a8c6a814f22ec0538a1317d9029e0538c0294272fd45fb8be514262f8a55acd230652348246ac69511a92ace2f8873b156322f4557ca8b117d174e2518973069d17362e685d304c91c565398528813706cc04d81b48d2f1c5434b876a955b0b6422988ee89f31c4438284f8955715fc0a14aa990de0eb450480dd06952a9e03980cd00be0d42445c3f711152a9650b82a08b33230453a88c48b2b16542cc82609547015c02d8053013d0f661bb83d90ec1146628c8220932326442934aa1931619f442088af0d692a7e2d0846f10b928064e28541140120960c38824953b1c4411e86b2953708b4305821e943b19742f6863a8a7b01dc0d942f18a7a14ec1784a01938a1c34189417982f2060422849f7900e222442e435386a227dc1a949cd843e28041124791893e29821e2c791078a31046218c39143a30b24bbc4d50c12121246fc975117d21a643787fb10d1236e116819504511f364e289270ac119e633c84d9139519e64d3821e88ff27243f9841f082e19e42fd86b511be236c23f47cb938e184c4bb46fb8df620a2363c8d10a021fbc46b86c6879f0f3c3e643a1879e1f2a1b6c36d0741)))) (q (q (ReplayFast.packedGroup 6 0x153a07dc0fb00c10c360ea84d5054e21f20aec43508560adc0ae850483ab0d14388859d174a09f44e3886f066a229c1e88a3f07ce245c0ea82b3030a2eac39185d90e8e1cfc4cf89a504d2220c29181fd12b615f45ba86c7118627cc2f984a3045a2cf20eac9c7066a0f4448b83e7016a229c43783450e22167413e845d03aa267c4d2857d06de271c1e88917147e229c4378ba504fa117442a830d0e8e1cfc3b584b50a4605f4023878286df21941848ba90b2209a42bc85710c122eb42e3814f144a230c2f685f50e921c94511436986de0da417641d588ba0cd44e383d1122e0f9c05a88a70b3a21bc1a2871104fa0d0c42f857d0d0e163c13485790ae2052c11e86090fe2011c0ea8a2514462ece2fa87250e910cd62ce8ba5176606145d589ab06692ece26a887c868b0d1451f80b507ce2e425d8c81f00962892596c9c7122e15f43f5c9c715061ff415f858f0a390d161a28a8304fa1fac15982a7138e245c3a385230afa0afa3f5c45d09aa21fa1a2c345016a28fc1f38b908b8f271c48b87ef062214942e381590e911bee4e3871f133e0f4448b886f114e012c02480470c1209a45d485e70c2a1fbc29287490fd61bea4f2c7e10afa1c142ce8267163629ac130857914b61fa43de85d892b711744c085f10296151445f47e98fda1a640a188210fde27ca188c8f511ee2cb2186c3d10afa1c144e3891710de26944cf88a7174a09f422e88550e8e1cfc3b5852302fa011c304819b013505f6446857d122e16744ad8a2505221fa44f28b7514d615c43f782650bda230a04dc883111a22241df83d1122e0f9c51f88a708ba18241fe826900d6240c5ba8291129e0c3418881fb0d8e27cc46184a3130217cc59e809b02f92ebe25a8394975b012c02485ba868b16745d28345030a26ac19a8bab8332066c391434589aa117443f4335868a0cd42434ba990de163c4324a738192035430346878d0e16744b5859114e508ce22082328c5711b433d862b15992e9e382836a974b1fec5b94b9182962e423f1c4d5014a1f8a0edc91b0869045e0ed811693df032406a89ee97472c6c12f4ba1829a14a25cfc45d13662e642944b9d80822e6e1808a249733051c12f4117822e06e23f1c14b0486236a3eec3d108691e9e67a89c90f561e9c6858d0d0fc6340c3ee8a97121a2e5e625839294c71b3456181ea91db23c453188ec96a3264c5a84b5b952e2d6a0eac8fb03aa18525cac4a309152e4e30086a69723182c46d42d985b2272a5c7cd190f5d0f2e1e584b7091129f63548ce091df29f43a347ad8e761eb2263c8a1098d1f1e4e286030f8e08ee356823b0d69131e4c589c50c06131c4d187c7047706b411d4899853e0a4c3a1423b91de08ec44c8264971b237454d4b8b8a82296a1bfc90d00062c3a14dc29b06fd06960d381a4912315e42dd4555939222442aa4b8993921d64448876c970f0e4c18a4b858a8206aa560c7070c4e1c2c2ca8ac09707272420b88170a6a107a5c0c32511252dfe54c8d028f0f182424841a383461e1a50bc3e507ce182450b808505412df61f3860914330ff450c469d8c121a7229fc53f138906960d2840c8c5309a43044313938a1c0c314853906252dee4ea825e93232694447899096eb20044f2826096e725cc55f4b71912a243226fc4a1064a137a5b7c5f50e912db62d0888d10c92dae0ca84ea8a7f1c2c130853f0e060c4a5b4c73113d12d9e33b803d0d3522ce4e2870702da180c3e3898b0ae622ca5b2c4fb132a180c54548af8c0608ea1d1c989115d0d961b283a29613180c5844b6193aa2c6c3044afb95f6296a0fdc4b903f52cfe0588b3e89d70c942754b5f96f217345bb4a3d947a121a5aec2c9076d2d6e6818b599a322bb25abc4a100ee06da599cb7901fe2dda55fc8a1157d2c264c9875915152c161488a8a954f00fc03044db9832308426d8b3283c735346ae41b5836a078c4b841e79882310c33381e6954b2a9c4e143d9802e004c1ec4a418026005455248d582561a3446a472b821a04a439547a18022003c52043158f420c52187c30f06290e163d0838487330c3c1c2429b85360e621b2c29b06c91ebe58287ae960f2c1469e4aed960a34ea053c0a716110e4e6328392959b3004583465995da27221a0c3410cb10b4616889c693bb16744ee4a71826a29c2212c10d084915a63fe8568805b028c01649d581422b323bcc77913a915f634388a50c02206a08cc5f302310d5e025835686b30a441ac44c38d1215f438184c296ab14cc2df4b518c02281259ec19b00d606ca07ccb7916ee2cf407c4a058afe28125a7c49f090d0a0e141826a810701bc0414b4d8e06263e33b86ea8a4f263c2934b4b9896152a5a4c5f303652d1e24e8a608f4736bc6d085dd0f452d162b584da968715ec27b495f932615fc386860312bd2c2e68b8b0a96831b0c625476785221d9a59fc243045129463f9884104c90b7e52882de967b00142e64b3b91f21d3c4784b39827204cc09b89b6966f06842884ab59a1634343f18ab4966b1d543b64b3395fe07846254b3198c60e4a47ecdbb11fa36f233dcbff160d125e24b84908a27128428941fb866207ea2b4c5690cf52cbe68a8b0a8ae315c42b14b2d863a1fba595c3b70ad52ca60cc819b04bd2c9e437877290870ff4481467b8cf6252a11fc0a5047d1af62fd88fb0bde) (ReplayFast.packedGroup 6 0x1c7c06d8b7308ba16ec3de82bb020a041c1b742f98f7a2bea09fc59d01b60f9c1f287050ffe0afc133813f0c1220f430582c284af11740a585288467133c11941e78026005c0f341e985f60c040f441fb874e0f1a0f3c3e7173d06d64e181b4824f049c13141b589aa271c43789170e76001c2ce887d114e1da414a885f15fa1c7c1df83e707ca16744e3886f122e1cec2be85910b1e09a42bc85630296182c30480470eb62ecc282417d8de60f620a7c66b158e099204dc5ed11f61852003c9a70e8a0f441f388a7134a267c4d5845d0afa001c15982a708521c8c4e3854504d221bc39d89c30c9208c43f5876b00d62eac5ba86b103fa095c382895b0d8e18544f985f3094608b40d9400793561174003814b0a89001e4e18705134e1d14003809b135621542be83e707ca29640a782690b1e153c22e819b0662240c15d8a25009620f430582c2829f1d14003809b0c12011c3d0409b909a215442b874507a215f41f383e5114e296422e89c70e7616443bb858f052a09a42b88609029e1bec51285f50e921c943ad860b1385001e0f38883000e1d141e888a7134a267c4d586ef0be2260433b83e90ad2256c30a873111ea208c46784bd0c75001e4e189a70e8a026c5b089ab046611740f3888d11062224382884910a60efc1e8857d07ce0f944538a59134a267c0ae817d04d20cc40cd89030a92066c19883bf08ba1cc43b78291129e2b8c0fd82fd009606d447b88f50a021b1c18e80070b8a19642c084b506f906d630a89f30946135c17c84b503691526411826106060aec16a82f1083a10ec17a8725059e0e9c30583ef11b512f62b6869a87df08e445642bb8466117417e814b0c16236c2178239048a0aec15e87ca86071cfc29183030f5905f630480470f41026e0f388830e0a212442989a70e8a0f442be83e707ca229c4d2899f08ba271c47786490e76270c291876b02fa011c30483fd165209a404d81fd097a12d436385c683cf1d141e888a7134a267c4d588150bb221ac0f386ef0be2260433b895b0c2a207447a83ee83cf079c312874507ca079c13389ab07ce0ff440a85d913861824035886f075a271c5b0857d14b215242c0860b0585152608681090e0a270c22e8bad027a2c64512814b045a182c21782bd019d0fbe467869a83cf20542ec886f19c2269c3a289c704a2183c053800b138605741d68bd30c56309c1e28c19184230ec370838516c22d8c4d582330e0226bc5a983db07a217746d08daf07ce0f944538dc71be229646b1845d03ce1c142be8b690afe098453585630286208452141e79a861fa43f087310e5633dc14a8b5f0f56067c26d8393152e340c68c87af07de33fc674814b045a182c46d842f104a091421d8c2d0a92152c33381e68fd31c142be826114d615e44a5881d0fd1208641084f0902b1d141e8857d114e29644d587f90ffa0afc41189631086256c37785f113020fa440a8b6690871d142be82bf04ce18244e189d51356269c3a2876908ba052c21784410ffa1fe44118a590afa0afc3ff83e504ce2ca4481860907ce01ac36d88430b02182c16148438e0a099c594845d175a04f431a8b190be62894116860b11b606ec12281b48ed3271c39d8b2c83d307a40da4745934e26ac3a28bab094229823a2c9ab08ba21fa0f3cc4103ce2c3c0da83b5050a0bda39fc7791761196e487865a8d630acc1538a4f0bb11a1e33086388c7b197c31e4649912e271a314c9810c5113c63f788c5162213c204cc09902dd18a648b8ab2897b271c437891704622dd21cac4bd072914762df81ab062107560ee81d504c5103e0bd826287b321dc4ce896f0e8908c64e3877d0a39077e4eb81df046206da063c0c70125044e089812307b10fae5578a68868b22342a780da829f053c5cc4339888610c219ac769138d07b6302864905cd03a637780e883d307b40f48262861b2f4c31542f39b8e0faa162c6af14da1ac2161c19b0f190a562f688fb118505760ae89c283eb15fc2078751132620ba06ac0c901aa0bca0eac0711545074e0e981f50d5d05762ce8ba504fa11741a2871103aa1ffc16283bf111a057445383d1147e256c596857d054e08cc5ce82bf14e6099c304819b00d62754481822d041a091411c875d00d225c42c0826305e2171414a80930946169c57585cc82bb075413e857d05860b141a284d5111a0efc22e82a702b90b161a281d50ffe1c442ce8ba504fa11741628a3f07ce2cb42be82bf04ce18240cd806b041a091411c875d0b0220f45d6853b06dd0b160ea827d08ba13540a5857d0a8a10ac3f542c3938e245c3f541d5861a0f9c51f81d5054e0d142ce8ba504fa11742be8335058a223442a814b032a1b9c116820d048a08e4217836f0586011c304826906710b1618683e7147e075415383450e22167413e845d02960654116820d085e0b0c15b82c50c520f4445389e50c1201ac0674629944a011c5d6860907fa23ca2e3c4d713e50cd622e81d5054e0cd4446830d147e0d140a5822d041a10bc16182b7058a2894023860900d6033a1b7c233054e28943d0884312e10ce651f823307ce229c153845d0096011c30483fd00d6240c19c897105ea253c56f433584fa0754186859d01b60cd443183ad147e0d14153845d029608b4106842f056e0b1451280cf008e01ac304433587a215f445389e50c52)) (q (ReplayFast.packedGroup 6 0x138c32b4a49854e18744e2845d1741290e377892c94831c1c2ce8b8a947b05342944831893a20c2072c07301c9288e0d585bf02d6099220ec41d07ca182c28c4a1f8c161dc250dc5f111cd282e13e827b0fde228446049f9854e272415988b093e3299c31949e99266163c43049cf832a1284248492584e2273a20ac4b70829142e25b850a835b1ad40d686ac9237167444681aa8fbb272c21f87dc87d7246c1f5481f8212163c40f44f5924a13d24f3c9c50a66198420340b793961c8c43e40b3816e02cc1a548338aee20cc417484193921fcc420855d149927964e587230a51185605580310c2905c64e2817113e205ca4edc57f11121c142ce85c0936719ac57c8182935f1a2c537422f845e13823a9c2610ea62b924cec44305b210ca4c6c995131a121237dca450df52646132803d0d9a06545ab44bf812612fa4c7c0770e4925f622885d292e30ddc283496f922e159a4b1c44f08b6275a4adc7d9083d1a6e301865a8a631a6c1a742f58a3e14c417a484d909a09924a7c5f30bd125364ed8874903f189440f494b8e46019c4e1491d830e045a11fc2e5142208fa05eca3d091502e605c80bd0695246620687fc91e70f4426a8af291df265425b8a8a91cf208c31a48bf93960ac44d9456f8202272a230c9c50a82249c23045658aca15bc27448ad914e0f44241847b12e61cec3148917117e01dc2f9822d03651a9e3ae86010e0a1a9a44bc2610a7221122efc4d50bbd11160538bd305d10d1e4e3891908890cfe4e18035068d0cf619f833c8ac7163c2b1461580221852178c10b05e112f608089ca8337066c25e44cf9146133a37dc8a30df509fe377827e83cf079c4e54113801e044a293cb9d139114264928526890b142424241a3865a068a205c6270815220619881a7015201a2347c8110d1d18ee197863a82fb24740be48778da2298a2d7c01d0032060a00fc023003e060a1a9c27507160d4a252c035019d0bde4e484a50b5e107a015c2f700560bb2438c8a112ea204a434c43f137121560a1826490a726ec294485185661da219ec27d067a2d2445f458984f616222b5c2b314361f7a0bdc27d069503e65a989c316c615ac0cf8bf517ee19ac0bd80f8909b17b44cb458784de0d2a093c9c50296117411e858702e20104093402982e200a417348478b3a223406d484380ea03961c7834e81c7281407180e50c0a0b9a410c06d143d0efe1df871e903b17c44ba880c902b272c0a383e708551ff64e5843f07a21f7a3fcca8504bd068e03681a28fef229c21547eb8e0a248c4c847e9875600cc1c047e78be225d446247e5919e19dc3f847ad8bce112a3b7c32304de0d421bec01700220ff425c837c8ed3272c221842c8e8b061c0a2811502591cfe0a6842c8e732f8c4e28bd30e3a2caa395c3ab13cd14f611684a1032a14f2392c1950942024a37dc72f13d11b8616c8ada8d1f1a3c4a546c7879a13fc130440b8d22102a26dcb4109b51ac64d88182850301dc4e1427f846a25540d94121823209fc14081208d37034c22842bb84fa09cc13782bb117d164e11a81b6809f013c2c9438787160a141c345678be2237a031c41904c211bc2b3405980b2018a333c71f138d032606e80c9070d02160428a408cb325d4403888088bf00d422f465385b2114c22e88e70bfe271231ec27515d10c1e4ea8ba281ff1ddc43440f181fe03c40794217842e095447542ff85fe1f94183463b87ca194a30ac9bf14ed15b6505834c80c7018c505856c8b8f308461d88e48b53249c584456d80c601641a6417b8cca05ec4e2456384c224cc40f435584f60d5204cc04b0a820262239c44308e6271a199c61d0665152e3f783110a6a16fa2a4c44f085d14161c9872d15fd135e271861d09ae197c52444d78c3a138c31e44cf8eaa1fda25ec00d07ee103e037875c83072fd45fb871d138a060c207446788a227d20c9c19313510f664c585730d710f1e26a889285cb08b40c382e486df21c44be435f93761cb2181c5250c6d0bfe46787e7060d0bf62ce82568203040415380070b3a06144e3873b122e15f43f540d780d6035a17dc8830b510be608b81d483f721bc2c78772820304041e881fa85e3106455b409981320b9a0f6c71103d9028e051875a8577245c4e342578e0a263a0fdc4d510f906d639c8aea82bb20f427e41018202270a09fc7fb16e5041e28787b0820b15144a6410189aa001c2ce81950e0a06d4119815d08ba04141df888d10fa0f941f38b610afa0404428884716e6052c3058b91047209141b7804b008e18241fe82690586240c2c7858112e210bc08385c513f2184c07f835f03f504060da887d07ca0f9c5b0845d020a2234003859d032a1c14119815d027e06d443e83e507ce15f45b0845d020a22341df859d032a1c14119815d0ffe1fec3fe87f915060afc481882304ce18240a5860b172215141618239048a0c0c2c08971020e181c17889d706be17141d38100827f2dcc3b9886f075a041c3058b91047209141b7804b008e18241fe84670586240c07f8b24820304041e34105836a095c5b084d50209041e21d82ff05a9041638280070b3a095c1f283e70afa04fc0828047175a0ff430485810c160b0a082c7050b3a15f400380db05f211745128b91036a16740038b730afa0654382845d020a15e41a28239048a0dba082c1b5000e) (q (ReplayFast.packedGroup 6 0x15f42b140b593920a9c4e2808d144a13bc16082b91549013e2cf8337138e01ec4d3871f041e2044411804f009615f42b1404f866e27244e289cb0202167c106821900f6269c38f820f138601dc05488110652256410d8913011a1c84302894b016e182c234804f016a27a422883ad06a10cde4e180a90156086c4e58609170103e61db80f881031144040838083931edc0e4407b80f6272c4e180ab01521822190c3cd09921eb42374177932a2942093c4a300ee0d2a027c9c51392117400c801d0082049c0278a248073271c1c6838b07120e3c0bb8179009e114430983a900720b4a0ddc8a705b21024478413d8fde23b204dc4b7149501ee03d89c5027a272449381bb0436085404d41cd8be61cf454688c28377037c4e1413d839a06ec4e389cb0436086419b852908a601ec0dd89c7039a269c10c821b13960cdc29483211142167c09e877d0e3e11bc4c58652827b271c09e89a70b3e21820fbc8a10e6e0c6c1b385f3159104f645489a7114227142cf886d10e629fc4e180a50e3e16b4385870709ea22cc09e850101d206ac29c84c908de0cec2ff81f70cad04f638384f30bfe1aac130813d112d0cde03d89c50b3e0acc15785ad1152270c3058287112e148c130432180f6271410d82190b3e1c5415982af0b5a22a44e1860b050e225c2918260839b086c5c041bb9396086c10c807b042a10ac16c8453013727143018a8b132a262c242407b8436086404d807b138e272c22e842a81d31fbc1888b5480f7272c04d821b10fa0abc22e8ae117020a0410a820d0b3e269c45485ad1046270c3058287153e158c1e6804b00f6128407489ae82e7101451a848481c70a243ed409b9392086c0dd89a701362b843bc857d153d026e4e38219043610ac16c8215064a0c842cf8219043600944e589c3014a06ec21582d901360c941d5845b134e2724106860501c60c941d5828707c2182a071c0e30b5a0acc216844100ee0cdc025854102e605e40e6433783922722190c8ef094212420e6c4a1069d07263828afa81c719c42a7853b109d026e45089a7139225cc3f087fb01b621443c08b110992259c04d80e304ca1fb42a784690392234a0ddc2150436298425041758b5a018a0b2c53512b5038e4e4853501c61d9436e86d502ca05d431b40e3939204cc29a8a230ec902564e180df01c6085410d80951142121451a889281c70cdc1908215043602544c681cd03760864106859f0e0a15fc43c88890d66038c478875115760742071c9c5140a18142cf82d905ce038c5d343378642085410d8095131a07340dd859f11f20cdc05289c2866f1c142bf86b303a315fc38281d08643086c04a84de860b228459d428384ca00f42bb86b883a3276c44481c510a9073604a821b042a1a2c2508a608377025410d81bb0d1607420ddc2150376086c04a898d039907461928892839b1c142bf81d08377025410d8219042a06ec21589c7147612e424241bb8376272404a821b042a167c0e684b9090907364d38a3b13ee271c15982d9139621f452489c50e0e0cda0ddc9c3014a0254012821b04320c144038a3b138e272c21582d9050611540dd88fb03990c1604a821b042a12e424242839112271419085410dce281c56041cd951a0e8a0ddc8fb026a04c44c488a113320e8c0e689cb133a265a0b8c26d0505027e130858f0df502564e583e507ce182c4e1407580961814325891280b3016c03a8059013d023e18283568117022c0dd808f012a05c21f0c0770942161a1e9c9c919ee0a7c3d542e780960b6432682e685c7231c52e88c285472184543885e821f11742a2407388861a8c40989c680a311442b64025804a272c1e983d50c16270a012c025138e0f8402882a7139501464e48073004a271c1f082b30b3e269c44688471162218419483ad021e272c20680510b11043e4e4888d0b3e0f841598073134e22c4407821503fe10544e08823135d01ce10d821514c2127a012c9c3021e01cc4e4859f111a12ec1d680a9042a086c1518b47021e01cc4e483e1004a0acc4e9827304be0a1c3bc8a9e85bb0b6421942a3821e0f84159821b042a167c4b28790821f086c10a89a70f2101ce10d821500e6269c3c84073886e0f8401282b30436086410a820d0b3e2d1c4b289c301522d1c36e82b31396173c51687230c3a18944e28acf093a280c087806501160fcc1fd807b0052274416e82e308a201cc151410f8ec2043c302898b12ba208c20c853d0e4e1d84087860502462a840018325106110de4e183e113960abc10a81ff0c1610dc2cf86ef04ad10de03b805e882b1bbc4aa805e87c7127420a4091887e117421b408b8122022c0b843e18436272c10a83e1134e0c9428343e19386086c25e86ef04321ffc4e3852f05b21da421689cb042a167c5338a7f149e271443e89c907c21de4536846f06520a1c31185e50c1618d41f187930ecd29b6192850694cf272c25d89c910fa27144ee83250a0d293e377861d169912f610c821b0ffe271c21689cb097a08542cf81ff095a0a040d9805f07f6270c05580a91116269c4e98875075a272425dc777097512f625e89c28fff29ec4e544bd843608540ff80ab0152293c4e5843f138e12f43ff87fb169d12f657e89c9097a271421f89c715fa27243c889dd14c701dc02f8874949b27143838a4c949f086c10c842c949b) (ReplayFast.packedGroup 6 0x1c9c01e459f92c624442194589921e0d022c3c9270e061a6a29fc9c5124e14fa2b2c4a1064a01dc39541dd831a238a038c021003208b40ee8071030e1c3a091c35713890446088812307ce1d822acc8890bb1119e19284668a4f04cc09787030c06013228fc0350c6914763718a0c8a2b029449744f592ea2284438826514ea29c2279c6770e0a1fca272c4d5146d13863bb880f099d136603b8aca89af272c26a885286bf13541af439f965e2c2c18f839e899301dc04944bd9396054c2ac44899396052c43d44858b2e15e45c543cb893e0f2a23bc88900f511c64c98adc88d727c431c44558bce27cc3978260886f272420b841f124e14dc40b4419911a145220ac7890f2a1d8a048c2a702960242204c3db09aa065404d440580ee18421f9c45d102a0fda057c10d0212245c29188e6810702bc04143c186ca136414d43b78bfa11aa04dc32501350ea667b89c906b21eac3848a9687470eac1f0439591ba1e321c7c5330abd0e2e4e48289055e0bb2190c01d0c79086e4e28be30e3a095a10cc8e518721cb46164215901612840ffc48b147e122206fc88d138102d6408856480eb0e2c10d8b808053128c4ba8a60804b086c1c58b810b3e086c01282190716270c01c89cb00ee269c441888f015208540ff820d0b9e110c03a84a312d225b44ba85e9012617cc0148075128500a605a82b3054e28b439186fd1276271c03280290e7609f41d68b01138500a60e688f509ae00a4192897c816b01d44b689690072220c447838b0432086c294887d05b22714301861d149901d610d821901be0e2c45081ff041a0c841948811101e208c03a852910fa0b6438280b513161f1c25c89ce8643269c45089ec80eb270c40788111046272c0548039041a0a9c5168723138e0a1c1908563138a012c2db80750b621c84238438d8be60c6a1c5c9cb07ce0f9430589c287030a9c293437d95ce272a06fc0df13850dae015826286cf0c9412f837710410d663d287a9063e340a136c26d05a10d5e4938a00866f0ef4044828906f90c2612883b685eb2d4452242d18046007423342cf8e6e23e417142b9966a272212bcbed0cf5083e2ca889104c1082e15f830883e70ad44fa41df855609aa0e7c8a707b627f20e4c2d91479045e256811683131c0c41c4175938e0ab4168412d80da1d72093c1cf03e61532066c8a71142101205ac1970d160892045cc39189d02062fb85ea80ff0eb43af407b8e1a0daa01cc9cb00720f941f3860b138500e610d80391701013630e865a80731a2c03d8081041e167c4e1802500f600e4052807f138e0eac383861d06761bcc3d684f5114208540ff88110ff611bc29c89550a3a013413e88d8809b27cc02684a30c62022c15988968103167c4d389c300f600e4052807f138e0eac383861d06761bcc4e584f5015202ac10d885d0102235c46880e9035a182426f4081934e0094450821503fe02044e580a90156086c10c88510c110206026827d13da25cc580407f934e1c7c1078320809b230c4a788c68073270c03d804d13921d5453c874f066e00e4345898b1142167c05280df00fe04940e485ac80ff1c144e48b130c2e2c3429a8a23083e15f42a7404d866e271403d821b043208342cf89cb08ba269c4e180a9009a14a421589e50566271c14385ad10ba2a7c107807f00ca2b4440f407f8e0a269c34588670a79013605580a90c1100e60128337114201ec2cf81ff00721d544e589a7010202d4159885d10c20ca41d6807f138602a403b812706a2013414386910bce206c20688d7025901364e1859f134e0acc43083ad0b5a208c54f8b190ef200d44e380cd059e1034026860d0dde095a096c599138d01fe05a809d04fa167c19b89a7056621841d6885d065201ec01c87550b5a208c01288a113961d3c4e2821b043208540ff89c3014a01dc3058287163205d40c4851f0a4604d42f68295138e282c22184a312ea174c03f843309c228a41c4845b089e077a05ac039066e269c450807b13961d543a7821b042a167c05a88d711a223ec23489c301560294054812d0313269c41186710a9e0bd429d82650e0a06aa096c693102212e44b384a3064a1e1a07fcac7136502d605a89cb138602ac054860880ff08540ff860b00fe17a205ac337004a228410d8219042a07fc3b480b504fa27cc46185f30bd2270a05ac025066e228410d821900721da405a8811065202044d3807b13962714148859f04d6270c05580a90c16062414385f30a9e231443083ad024d02d60408039066e269c450859f15aa1c7c4e384a11386022e012821b043208540ff807713a209f413789f30c1617a42f9807f0ed2230a040c039004a0cdc4d388a100f6272c3aa89c50522086c10c82150b3e25cc06d87fb01fe270c1598781138e02ac05484c912ce1824468842d13f627fc13e85f3025a0ff43fc404f8c12137a01cc33700f6269c01c812b041500e64e1859f043601ec4e28337139215bc0ff820d0432013c05a83ab0072272c0128077138a272402088a10522025410d8219042a08340ff810f0572022c1928095070202040728476807301dc4e5845d054e13944898395011a1c8401c876f0c15082e086820b153d0b0619284a10ad90ae62f888df103a1d041e08358816b269c4e489c50522272c38f89590202083c19488111046270c1d580b50096))))) (q (q (q (ReplayFast.packedGroup 6 0x269c38882090aae167438c87ed081628e2013c9c7087e0a9c2eb87fb138601c411689a7030e00942ce84ad123a0fd416a827704e20be42f1803b00660eb41d383b30686009c38d825f13762c5c0328229037e06e2013c9c3045a061c03580d70e1e009c5778a24881f0b644dc4087810e0c9c20745eb8b1e1ca41304235846a1bbc10f45e98e221c62205c9c50c3a04ac2ff840b0d22195c3168af48077054c01d45d9856212f2272c1a109c90f261e48453054e21a206bc9c3045a035a0f6c6b303da0b12090c263006604822ebc18d03c90946128867b159a284c18445d5937e08b44124597894625d424545958e6e2baa2c3c1e108d902364e2804904860232296cbd30591144e25b81950a25147e02485d68a0b09f411844e184fa2ac226dc4091395133e4448bac891312dc289447b8d9a1862236cc2d0d3d11a647d86690d89053e18d814e85930b2433d8acd14262d7222cc64d0435115e1ce83b7078a184c2ea44559a362bb2222cd1b160d10d668d87ae86b32a641ac44319532341220cca9706b1105654b8d04872731341c9436d989a0db21f9c44518490f8e2228c268017111400540a7814e30921dbc0a7184d0e76053800a833f067c611425184a211b21b8c2510c1d0b26164846c86af110c16c8434866718742c3432388aa1662187c91913950c362a7875285e3165444b41478c3a1be437686ea8223051c08842e58c360eda05ac59701690b361528924858f0c941f142a992fe1bc2100c2a90c29042e085881e828b0c9c41041138d1a0bc207cc5790d121a6207ac775099d01d60a28112800f05ec03a8bd305d2029c003821b0bd203d40038bd305d2086c1868bd305d2001c10d817b032a08044d586e70db626944cf821919c2271419980f913920b1c5b180a70bd2272c16689cb054e0f443ff815302a20ffa166c2510e7217ac18a8bd305d2086c0ca89c50be2290c166878b0f36094439c850502a60544172860d06521562186caff04a21ce207acb870bd603d439c42c797a60ba4053821b0bd2271438e8be3139605ec10c8ce105921ce42f58c23170e065452984db04662d4c1ce846916be0b1c4e582a707a21f741b8844d08b22cca163c5f1122e1cdc56284e3120e25ec45e40f9800e080437383571389001e5e9830d16c60b2431582011396052c17480a70db61b9c37489ab043233842f88917059a18d428f878b0f2e001c4e5830f13920a9c53b83f2800f03e44e5814b13560a9c43e800708ba29dc304842f09420eac03682c681f3272419180f917ca249c52f43238bd217ac6118b870c4e294a163c2c706950c3e1948418861b272c3f142e5922e17c455884a303462a4211fc23f1391080633b8200859b1e7c3ce863484030804383859d107508061288bd317ca183c053862b0bd2080416682010fc6272a166c0f90bd6308c5c38a5313960b2e11684d515b2189c01289c8847f223401c4201938a1bbc30e82fc82f708fc0bd89cb138a080426a83e707ca120c305822d0ee105ee10088a71396086467089a702f60f442ce84e105961ddc13380df097609843cc879d0a590b2e30482690dde208c17e417b9392080445389cb047e271410c8ce1122e04041d5807707a2120423d817b0acd080611f8219138a272c17289a719c21674186814b054e1174244843105960b3403b80250402033a186c9c90eee12ec06f88b10f3e1e7440786ef14350b96172825106190b9611f89cb138a315c22285e9184e0c3c5988613030e2b4a07cc25101f108fe1728b630592183c053823f0bb230b45e989dd0c56315c191423f939613544e582e516c60b2410c8ce1047e27242a0888d082a08fc4e4888d043233843bb85410c221e5420f441588ae269c2ce8927082a12ea308c5a10eee2db454484ba847f272c1728b630592183c053830d0bd218440128c57061e2cc42f58187047e22e45b182c90e7118464e582e516c60b244ee845798ae183c0538bd30c5617a41878b310bd61ce411e814b08ad0b9630885f705ca2f4c07a862a85cb111462b85e9184e0c3c59882e50c2518464e584d48bab2cc41874323861e0c8c5984219888a17541c2863d0baa0e6462b89cb04321844313463d985a18f4191464d8592183a31ec251061918c61d5827513a1189e0a5822d09aa209444680388c23271430e8357138917ae6138c2315ed17562f48251061908664e485eb17a60ba4053862717a60ba4053800b0c6217ac5e982e9014e27242ea89cb09aa1f8c4e2821b13ba17a461383850646086461681510c2118c660c8c25078a0e142e382510c55189e5b182c90c5617a461383850b8e2bdc60c8c230c2608b45b182c9004a272c26a8ad90e71184e61686c3011518460ca84b913aa0ff44bb460d866e2dea2fbc9a703131bbc33b859d031117ae5e982e9014e315c1cc85e90bb218ac1648b63047e272a2f4c00b184e0f12191cc2718722392071c32301c517562f482a90ba917a61648b63008a1e844e545e5888a30640058c2507891766616800b0e2e0f143618c191849175630780a7001600345e9862b184e0f141c28af70c2a1ce46114461938a189c4e2870708c1167e4e585cb0b3d125e25784968ba717cc558446996f217545bb419b8026066a0d8c6370282101a076c5ff08d1031e30086ac818303b406080c6835306a40d886b28b6f) (ReplayFast.packedGroup 6 0xc9404684a3032a049c28883e507ce182c38283d10be219dc51f88a7064a0eac03984a31302039454a8195025a122c304840d132a00c452882d3048e0222046c5f10b3201ca044c443118501ce2f886ef00e627cc310827d16ce05d4413819a80870f94021404986c215b2021cb1b06ee023a01ec35d13960f4451f88a7138e245c05f89c706ba272c1e88a3f0052270c38288a7122e02344e5845d06ba0f4431488a7122e0b3c1f283e70c1617c437786770296090c1b383bd0092010c15880eb0146160404480350fe224b4235803d0ce61122046c08d0b3a042c38289170be21494235816701e6223c441813b122e17c437781630a4a1b9c23581670cda16ac482850112f60c8a046c195011902fe4e4818f0eee22340d08165011b0c940bb84a10a21010e1f383e506ce010c192860b147e052c22e82b10146030c01a80c5017e2cfc4968479011a14c2093c41706961af42cb8995024d0d2e3f7834b082d0d7609e835d17010df64e4876515020fe209ec9a70dde0bf4312813c841f2234107435d89aa272a1adc2670a76057412f43538872113c219422f887a12a41d7822e858f0ddc163409195c215ac4e3809113910c5e3a787d3062d0cfe01e83d8861f0eb425d42f799be271c4e48cf50d522d6a165c5811481063e48b85f11392272c33b870509aa13cc44687eb0eee04ec014841f08fe1f643eb841710260b2c4bd82f6810f021c0c7413b933e04ea171c609085501362fc804c859717ec23442b784de1a720aac66b158e05520cfccf513922dfc0cf42a98e0a083a076c4f301d9035e011802101ad094e09b813901d9092600c801b01ad067e5ac8a7d00e10566294837d0a5e229c16741559586060a0a0c327061d04f62be84cc80530654014413b90e60aa2050c15902821d2204cc32508a20e0a014c0290ade27243f0853b0ad215f4130408f8c120f9c050806b143100a64e5802902aa050437785f1081618dc0a6810f0a6a2722014c02913960b2c4e140298afa1b0c5a9837117a609441db8613185a00a41c883251a86023c2028dc71396270c4e383ab1a62001c670853b0a8213cc0a58be50fde155c18483df0b8237c42838da10492229c1f3813b16c6067c61a87a7172e143c3d88099081a358c134805504c21e8c3aa83c3027a35741d98d4a81330c944e5850709d6229c3f783251396265423a84b5161a153416c88590c0a0df421d844101320b8c13e81f28493128453040298936272c0fe808f080a17c44e389930cee22144e5853b0afe13cc382814b05ea1fbc2ab8a5107be1d341298249088610fc53482e3114e00a2047c4051396271c4e1804b1392117440a808f114e0f9419283531396272422e82a7144a13cc0a587ef085e1a8c15b84a30b2e27d41ae835b15c504ee58d8a16811f27244e589c71492272c4e389c9054e11742f886ef0fbe076c4ef84550276023c19f42538e0a27243f5867713961d644c9857f05ea2944238883704a6140c15989f9116e267c2c445038a061f7a2eac24908e110164e584050596270a202c6ef122e17c42be840b015e0c9420288a707a205da2e0c975157e14ec279846f0fde1312202c029080a0c942508486896312c4248450190060aa42804589923e1f920bbc4f30cee1c140bb45838b9217022b2c9a708de217a2abc9cb02960efa295c2bf0bd5147e39b88c88a3b262c420416f80961814325816e82ef204c16781770b2d140e0dd842e899b11bc4ba8abe8337097c3c1819b00de0d84160423d847a0254114449b8d02269c32c448f8d862e5a22ac64513c11136597844485170abc14543b38f661f0c1d94327875601b4193430396fe0c0a038cce900e110c63e48b44882b09744ec440b82aa05043194071886201c2202c46f157d0d4e0338064833f2f4c16487c906a6067c2d7801f000a299413143df93961f0c3df845d0fee23b21a9c7c906a603fa1dfc9cb07b61a921d9cd0d19ea2d6a1d3c4b707b6123a1a5c5ef0b310d0e2818dc707bd023e047852a83fb06340fe432784f612741a5431f804a315a18cc7fb12cd0c0e5ac896108a907860f08ad685f3221416d42d5922e2874487830304c90a7e03b88b480c3010403042858c2630642e3427799d21052113c04b0a3d088e48782650a4a11aa104c3250bbd04ae45188c0821b069c4dd40f5939204ac086846f01ea271c09480630aca270a0ecc98b0999075619388ba831722242ce817d8e0a2aaa0a3c18b0f09045e1138a11044503b63a18ab5138e1c044e440d7853e0c64517408781fe1a7a038cb5908aa0c7c67f40658402097a013c4d50342009c2eb802500ca01c41ea87450bee2712038c08710e9019601385d7004a270c008800d0baa27744e24027804a061c4e1822d01da00944e1822d0bae269c0c387fb095a01c417c859d030a00ec06b89c30bae269c3fd802710de14742568187045a009456c89c50b3a05f40a3871f111e220c0c280650e6a160c48b88a112e601dc5a488c881af08a40a880d681db26f4256808700ee045c20289bb0e1e017c11481d90e462534120852f007611340ea8451128209e44d640d787a212e424d4071938600941168ad9138a180c2eb89c3045a009456c89c5004e1fec437851d050a16744d3818500e20efc002861d0e0615c42c44071934e03b451c40658ff621bc28e89c50c3a)) (q (ReplayFast.packedGroup 6 0xf661e887fe857b26ec28c42538e6227ea043c0d704a609240434009930e0022058c3e70c1202c4022875b057a28921ebc9c9007e2e6a0afca6b02be09821e7c8a71142224a1e4c357146505063f08140878b232c1c943bf840a10521dcc77f05e504461f98110876f067c1f1436d8a5a0f8a0f0c43103c211b41b6424981ae0924587439f932a262c27541e39196078c37f839e876b221c28443b38b162712166c3d7065e0b321d3c3f10806121a1cfcd3116450d6e1c8835a87270f0c1e787cf02160e4c1e0439d88620562185ca6b06150e4e3bf82f300b10e0e19283a6826f04bc09b41f5826604e40fa40eb9b8203aa179cdc105e5042e6e3810a86ef371c33f413b971e04ea1b8cb8f0f610d7621a87b086b710d43da4355873e11121a9c4a513850a0e33b8282865b0d4c4e54165862a0592146c3db096e0c941468b1481070cb4041430b8616098203dc53900f50d464c982aa86970ae4363433f9a860e444654141938a1c0c242814086570b6422e84c6861717f42a34137826e19f41854323848a2eba16fc67d13160b7c48a42839326180c38182828617180c386833e860716d426542f7892a12c20f1c39103c50b7601c8ad8856b1b3447f42ab91f62c0a136c9b104d90a9608a81910ec109b6470815484c7272c22e814b0e4614ba11dc9c50e1a180c2558533047509462ba84f68487065c0c68a04842f00ec131419399ee19520c7c0a3139105de4e285a909b5057e15f857082b32e5c2c383928283118429f40fb938a249c30184aa81cb27144938650818b0cac19689ba8147271430189270a821c34255407586e2086a031c2f7119500de1368262805300a44e5814b09aa063c0a089c700c6117401b86290ad221bc1e8852f117e173c04882af08860ddc10e871100ea262c33e87fb12ae028c4e3886f0e6a1ca43b58231058e119410b40a38c92294203ac9cb0282271c01b88f30c5100de01489cb09aa065401b83e507ce182c1168770806f00a44e5814b09aa065410e8711031e031433e87f30282271c031887d0b9e0abc221803710e217c4450800311be09f42508a9b0146119a01bc9cb029613542e78239048a0c941a9849d017e172c0c9815912820ad407283b507f60d3c03680b700ea1d84418830b02be055c01b80fa82b30c944e584d502960d4c24e80bf03e5031601489cb029613540ca806308ba056401489cb029613540318195055e03141f38a9a82b3079c43f83e51535031619283c680c705044e389cb09aa018c31483d1012200a44e5814b09aa065410e87110282271c03189c9031e056433e89150fe6223443780c482b3272c0a089c700c623cc31440c5818a193a031c9c90282271c01489cb031e13540a580630eee22340628195043a1c440bb898b0cfa14740ac8a5082ef272c26a819502ed056616c815880c727240a089c70052272c0c784d502960acc0ca821d0e2209444c5867d122a1fcc2ae888d018a2e0c20f891f0a76090c01489cb0296135410e8711084605044e3829d031e19f44c58239048a0c941e8849d017e172c1a9859f056a25040f9829709ce09f446780790d6a1a3c300806284a3272c26a819502ed090e48b88708327272c1e8859e82ef05dc1f283e70c160a920bbc325078e272a0a0c029139613540a08089054e21f430480a90325050601489cb029613540ca821d0e2205dc0c78303131619f448a87f3028225e416e89cb05560acc1818029029613540ca821d0e22063c33e87f3122a090c0bb825105b2205454d42dd8ffa228418c82dd07ca0f9c54d42dd933600a44e5814b043a1c444e48423111a090c3b489290fce094442d822e84a322844e4898b111a00a41828b0d0a6a08b420f87710b42288a0a0c0291396052c26a8195043a1c440c783030cfa1fcc48a8239048a090c1288325139613540a0849d04f602fc22781f284a30c8c4e580f51316272426a81770696272c51582ab055a13540a582d905ba2054304860b04d20a845c9825086972284159898b139222341828b0d0a6a107c2de8a230b02168449984fd14410c8e19183e507ce182c1168770864722841d583250ed2159c13e829e860700a44e5814b09aa065418183e507ce2a6a18ec9cb08761522181c9cb064a0f1a0fac8890fea07d2152c02913510946446893306b60982117c8f711ea066c2a54215856a25041a84201863a09920cfcbd304a1066e2b98582833324cc38f418f83422b4a0bbc9cb02960efa0bac49d06a9050640a814082cf2f4c164413d9b4604f20b2ccf513921eac53e841882c70ee43e84161942a1f4209eca151b6904ee6a587c4824f0e7438b400b80161c5a089c39d0789044600583c4821737c43ea40eb9be2146a02ccdf10925015e03c84e880a7014c02b805881c710fc1f540c582ca2722061c807042902fe268822e80770ac401d40b58792272a051c1990221023e34280b4811b0a940714089801a0802039c5a5021501a6092811280cb053441a40498606067a021c06904bd00f63f7851f04c900a61ae89cb07b604f44e5835d0afa0f4451f802907ca0f9c453803d0b3a1c144e1860b00860d744e583e507ce182c1e885f10dde052c51f8029114e0404087806500ce0cc40d38145025a01b427985810b8a058425180490b2d010e4e4888d00862bec52d891b0b7e107c2c0882902d6) (q (ReplayFast.packedGroup 6 0x1394004406580ca0c944e584d5054e0eac21f83d1059a10b408689bb041202a403682a106c205d2032c065010a061c4e640658bba25d46d08be317a60ba44e2871d04ae0f8c3098b310d8630b41c88d43139617c426a82a70e022d8c2a980650e1a028c09b840307f634c467b83a915ae338408380711212015419f8b23078606fc0b0813d05e60ddc1e083431b7e24046d7845307b628f40ed89e7132d00f601e802912be271201ec1050013001c4ba81a10016272c2f884d5019a0eac1928067030e08740a282370482038c13e863b001208b41f3841b083900264e5800b000e25d445083ab028a1a8c47b88f50be2038c13e843b0882110c0d084d5054e00a44e284d70e2a0bdc004848d13ae00f416b8297006a108424c418782a6054415b89ba828b001c45089cb09aa002c1538029138a10bc21682d90c12002401887a1007a0b84169410589ca272a066c9c90052028a05ac145030d02364e4888d138a150415c876d0e9e24cc046403d92de1cbc3c789750be200f42ca896f053a166427a890f0f360c441c7408d9392107c0728a2281030cbc13881de80cb25e433e85690be201944e2870d010217c44e2870d12f2228430189e708022a82040c9cb054e02d41958ada80cb272c15389c511aa187c45586950e62019405a8453010101964c580e300ca08ea040c14d0c3e0412016c4d5139a27544dd40079396001c1ed84d5064a12dc27d4007939607f4005802d005227144af80cd1b420e446a186c309e630b44e581a70e021c1c0038d630c3a17c44f380810146099467b87ab0362272c1538045010a069430482d9011906c65b1836d0c26084445383e91a62041c0de833f16b2100c5cb865503623382108c9cb09aa2e020d8c917059d069e01480a31391068e0d18609034213541af80171115011602287a0811b023426b41a58052271430189cb044e1e8417e40cd864a272c26a83d10a0e08440664173938a099448781b0805b00b44e54085834e0212047c5770d5d012619886f6806703bc019402d82e600b41f283e70342182c26a8067137608b410f402d801601246708219034a1c04014817307b60f440518cf70f561b0c2ee8daf1b42315c6b189c5185a023c00581a502e60f941f3802c811f2d8c4af836d011e350c309890907222cc432a82de805b101401641a58052028c4e4403380660c04553417389aa2e02066c4d5168e06943ff40498092002c27281a10be2135401489c502e6019c59b88a707ca0f9c4dd82eb0c1608d43cd892c80930a2c17f804900160bfc153828b09aa00a44e2843f07a20334301840f04f61ffa016c02d06cd012600582a709aa012425e828c80933684698834b072200a44e286c3185a1c7462b8d6317c6350c5e982e904360edc184828508ae2c7c5988ad706b2041c0de88cb0092028c67b434b8052257c4e243278a6612aa13dc27b09aa054c0a883f7064e145c3fc899516090bfe4e4802901450a2e479862883c3199432b40cd87a213541458948804f2d740f0400b819a002c013867d0cb106664448198819b272c0fe8029138a257c00540c589aa08b41e381950189002e01489c50016068425c83251396135427280cd138e165c48b85f115621cbc17f84ff004e0f344c5868313c50bfe0fe89ca85fb029426a8b8100ee06545be41879376087a005c00b0cfa009c4e38029138a262c4ba88a112ce204440786c6801700a44e2802700161bbc30e82fc801700a44e2871d17c62f4c1748257185a271c1848b1f0d86315c56b83e3050a123c19289cb09aa337c00583850722350c6b185dd032a141c2858da10c5236bc0c342e5911a2e12163c4a1032a02f20dec9cb1b5e17741c941879a620b92047cc57030d009e01489c5004e197435e4027804e271c17f8975037a17c401482c7138900f604786c6804f272c4e382ff037a00f401489c51526023c013834a837b0d7417f8975007a272c4e389170be2265c01489c50cc214940338a9303420c9425c81bd01561824250849086bb272c01e84e485ff00f40fe89ca81db1494343403d81da00f401489c50cfa1afc4a3857314a90b1e04783fa807b00f407642158e1a242a01ec9751342266c54489c7122e17c45498029138a228401e852505fe0d744e582c70052271c4c588a104290d762a983fa85ff271c4e48777082e10dc424871281db03b4014895f138906f648b85f1125a18e40a68234830f100c56b40ed837a34c40c38d431ac6136c6d78391005236840518cf70bba2f8c3618c2d0016271438e8cdf17a60ba410d83b706120a1458f848f070a195420c81070d86272c1c982e511962b5c5ac80ed18ad06f60c38629138d061e47989ca804f061c1168027137a019c4dd821d15360f540de42e588320f7a16fc35d089a0f120dfcd43072214320dec2a5022a06fc0de40c5818a087a145c15302a20fdc1458970842b2714172867d05be154c09b83f104760854363858f0d761b0417f89210c7e191c39389d904ca17441f5440582a605441b342c7937a1764163440388b22f8c4e28bd30e3a2d7458f4215938a13fc2c7867d0e1a1b1c1f889e70b6d07ce03b81f3094e08521fdc91711aa0f3449a434b93921ddc446834a87f31fec59343f18e1a268a0ebc9c7122e075c292892a87d714942af434592660d121efc10700e20f12040c8fb0101) (ReplayFast.packedGroup 6 0x55c10e40899386007c549801301bd01764e189cb024608b400f8a9317ee2fd40ca82330112004c054806b11020cc43c282c301be069c46d8679120616044cf89a50dca1fc4101811d00ba0fbc33a8155052e161208ec71d138902264e189cb0072047430480890e3a271208ec9cb054e007c549887d0239059603b83ab15d103de5fa8bf70cea2b1c47b87ef01ee066a091c9cb0296047638e89c481ff0fdc1d1401f803e1c744e240dd8c061c342b986ae81930234518405f81ba0a7a00fc9cb1386052c0c3805d003e05944e3818f075e135402f82b30eee2b844e4845d085e14bc1a38447023a06a202fc325019203fc09189c3031e05944e383b117ee24ec02f89170e6e1d1c317876b04aa24e446188a7127e0f1a064c9c3031e0ebc0b289c7029601740c3801f01920acc3bb89c908ba1354570842f0a5e0d1c223811d0351032626a81231386063c1d883af074a01745fb8bf502fe06744eb81f30192019c0ca41a98a7a0f9c08c40c990c20324257419d848a270c0c78165138e0ec40a5822d09a6067422d84bb13920c8a0cec5a10b3a08820c7c5af0246007c22889c300ee060e2508325069d05ae0c884d509420f9c192848682cb16bc091801f08a2270c03b82c08247270c192814b0942059426a816b17ea04fc091416b938e22b457083f882cb13540ca8a8f07ca0f9c54d8101139200e42be8847029b09a42a74123832a13540a5821d1352056c05580a905c503de5fb8bf5111e0bea07ac0a9007103ce22e814b09aa079c29483e51535017e02f85af003e12b4233405f800e01dc479883f045a017c13e827304f2182c0c1829301e603d4335827903060a4c13e85af003e20fc25684510eee105c19a8a0f064903d607a83ed0906136207ac1530cd61c744e289c908ba0ac40238a250bea08b407a833914fe1a5a07ac9c902a61c7433589c508ba011c0a48339144a00d45b740f38c16075402140f1943a05ca072c14d0c3a087a06fc00d002a2e32046c5a10b3a087a031c2a70112182443e40399386272c01787e301462722017c9cb081200264e1822d032a00bc4e4888d1396135407a80090296018c4c580d90072023429d84c101c900e64e584d513860654004814b1392223406c802f1142262c155803901ea1fbc586899904ca131416c8923123e181449980f10a761eec17384c104c211bc2d680df0af221944d4899b153a156c12c80ab040a18244ec842b04ba076a078c9c9111a2bec2dd841f0af21f4c13089c704ce0b8a072c61703521a3a06cc7110e0a0872004c039005e272c07a89c3032a13544e280d9019e0022046c88d123606ac2d0821e801327244e289270a82228444680e50ac224cc04681ab05661ddc3f78265138e1d3c182800906fa24dc12389f281b327240a681228073272401c80a2819f1c44383821c8073270c0ca89cb09aa019c4e48535026604c44e1822d111a03cc2e6816b083e1ddc4e380cf007201dc2d340cf9392223420f82b3139613543bb89c70ffa052c4e18195005e26a410e80ab0e2218242118afb10a224a414384c50eca097c1fe822f0bce0a44135896d09c1019e2d0859d1351018e11682dd117100c613387e1032a052c44684d51536182c27c8a6b0062271c3bb820b108e180437385e70bc100c613387a1009615f4107402f831e00bc0ca89cb02961354192889307ca0f9c54d89c2805f12844e584d500620c9459b89cb09aa061c25081951522099c44988a7091626541638507134a1b7c4cf86e50db6272444680390b3a30645b1864d014e14b42e38113029630b411782ab113e1534300839101b2350c4e1853d00ee08b42f981b7019e212c42b802f114e27242a68601057e34c46d089cb09aa358c0ce86a104c2310c1038755172e230c0dd81650886041c0338063037900be2ad87f1005e07141d581d6819f01dc133859d111a0b6c017857904c21f84399829e805f050c3f880cf005e21da06cc88d0eb20bd42bf89db11e211c43f8891f04b60efa018c3251396052c10482b309aa27243bb89c7063a223401c859d030e12840ca848b1522270c03b822d11b6049c11983dd006206dc122804b01b203dc078420993862724446859d10c20eb419288470072061c250819500ee08b414f872500b5034e0a5823d1305016e1a780d300b626d2100c89d05e1077e2be859d025225740af8995172a13c20edc317138d072e2a0833283631fbc48782650bf211ea0d3c7110dbe118a050c9c50cc202842034105886204120d2c1cb0aa1068641686ae8207025c07b810313ad06262a7808c830f001c4e1417b9386001c03b84a1045a024c0ca4175938e338438082190f55056646e89eb04bd02d605280b4804f0b244e28be30e3a009a0a2c097049504ee41f89c6826f029c2e3808b0d62095a021c8dd00850436116877707f2043433c412787560c3c4e3410d8eee1fec4378b6c80bf064402f410598322e5c136815881c7306432680a708b2171c5f189c517a61c745ae839c819b049c08986c31832029a042c7110e06045a036c8cb07861dfc1798059007a03ac3e7805506b6258409d4067939610ac21782ad0c1101964d283b4807b0d94549829a80532004186400987b2272a003c0070012269c01481891389002e2e482008013315c005800702f6358c01489cb019a135401e80651396)))) (q (q (ReplayFast.packedGroup 6 0x1acc44788830da607c4040865e80c7158c4f482610b1e16c429086ad0d6605bc0f8887703022502030c003001627240128325045a05ec03b802f094214c202dc4a1005e01dc00589c9000605ec1168325004a00ec0158187094201dc37a80030016272401280090d161c144d3832502f600bc02889c70b3a262c26a858d0c46208c3128269102215e42b288630d662b840f7847d0c120e1c10b403b875a14c2005c18700ee00bc25080030076269c1168127064a23640ca80930016016a01dc59d000500be09f8003805613540ca89c300ce00ec00187fb00c622344e4818501e5000e01d802b030e270c1928195094213544d480ab015218240a5821d048a01bc033822b0112000c1d683ab138e2b84056894300c1000e015818700de06544e184d500ce26a405580a909420c9401d808902960024017810f114208b44c78b5700ee14f406c898b0306236419e845104fa251400181cd0fde15cc36886b2811301dc1168a6302b2272413981270ebd00ee0158187094213540ca89c3135202ac0548609064a124403b814b043a0914116822b00de24f401d89510056061c4e1853d0be613540ca89a9015602a4304822d0296018c44689c908ba298c2e7842b08e500ee030832d017e00ec0ac4061815602a43048187032a0c9424b853d0be601dc250822d029600bc2e78443156209f414f89f5097e02e405983af02f2039c03040638ff613540158195138626a4054806f00ce0224432886f138e018c0174089832a26a405482b301e600ba040c299128101f63a885d480bf017c1a7406f80561f8c4e14053938e245c037403b893e01dc5ab8273069a040c070829e80572714004898b0102270c1928195000e08b429e8409094201dc2a180930e1a028c4e4802b0d161874012816d0cde279c298858110ee0eac27e803b0132271a015c0090102102405189c91386001c11684a100ee065404985430a7a0c9426a802b015602a43048497092212d404c89c704660eac04480530ada1fa415380910712025c3e5402b80120204204808d014627244e285530e1a228430189c3000e14f42f9822d094201dc0ca80930a8623544c584d501ca087c23189e702a2025c03e86d1132200ac3f783bb11d6092c3a5824f04c2047c1e6813b023100ae4e484090c06128403b8007032a150c11686d1132221dc51987ef05b20a3c475802b0e960acc15382610b36271a03ec70d1142262c4d180dd128a01f40d84099938a154c45085f311aa262c48b83cd0b1e11bc130842500021cbc0ac8ab1039a2514466823a811b02044508009138a180c4e180070a7a17cc03b8195045a0c9446a898b09aa02940b48ab901ca00e41de808d094201dc04983250d16269c2ce8531075a0eac4e3858d0606154c4f4408d805a0f9415782890c760e8c15d8a270682271c4a28661122e268c0d681f71321021615382d90e2a10bc1f280b0810304fc4508009138a180c07b819512e61fec46a898b09aa0214437873b122e270c116808100ee08c404680090aa62712046c58f0a56098444a800101221c443b9895307e206b415a870f109902164e389c30103020415380a31391020609f822d081222840ca89c50012262c26a808507a210fc370873f115e07641488081012202642f44085881225cc45081b500122714301898b09aa1c3404c808d010a02ac054860901360724193409b91420f24426409981ee08b40ca898b01ba1b445ab408589aa27140ca822d01ca0024042808d92e622840da89c5121e101c46a855313ce14e43f7825304c101be29284dc80bb17cc0d8405781960d22027c3f5144900264e184d50012013c1f283e70c1601244dd805d013a236a027c4d509bd002e012823e8013002426a84de801300240a8815307ca1204304860b00de051a004c9c7045a03dc0ca809b09aa1cb400584b9009e012402b83e70c12182c00488db0076263c5ab81c10131015e26a84de809302a4024404f89aa0054008804e801708b40ca84d5011a1cb407b88071112034c51d80c9138a087410f899b134224f44a88953019e155405580a90c12173c221805701ee002c29e405784be000419783cd017617cc2258261168615ec2e1814300ae06bc4cb81dd03861c3a05dc0f70a79002e44485f3022a203446288fb11ea23dc074800b017503de00389c281370f6c26a818d013502ee4448250816f27243e68188813b270c04e83ab1386001c0fc820d0942263c19280770a6102764d3897313161a2c45083188123045c10e81510c15022619783e080ff012c154405d845a0af2028c051139211741c0400f801e1c744e2401f9326295a007c9cb0296003c4538ac700ba271c4e1822d000e007c54985af00fe2b6427c81950a7a2d5c1e887710be621dc37287f1122e15cc0a7407f9386272c00780ab01521822007c9cb001e007c5498b80801f007c4d3801f1526270c0a5807f001e004454d819480ff02240b58089029606445fa801f1526270c10e81570ec217cc02e89c7045a087c2d0851501b201fc48b899b134224f44a880f71189022600f8a930296022405b803880ff270c00f8a93045a052c0448bf5023a2e34091815b032a087c04881e500ba271c4e1801f15262a2413185291392027405d810d00fe2db2091c9c3003e2a4c116814b044a065208ec9c3003e2a4c5fa8191054a) (q (ReplayFast.packedGroup 6 0xc5498033167101062508077064a001c028403f939600ac15389c30202037a015c1951392000c54989c3014600ac07a89a880671d3c4538068804f272c1ed8003152612dc192802e8007272c20489cb09aa03a407b8c1917a60ba405381130006315c01f8cdf073217746d789cb0102368426a8195138608b46a18d6307ce0f94016809115362d8c388814b1376009c071803317c6012413b835916ba30b40518cf712120e44043806c807f03dc00189cb09aa06544e1822d007e0f9c1f28a9b0296054c214842713760ff4021806b0166028c25080e7023a0eac079837906e60daa01fc9cb09aa03a2019c9c3007209a44ea80b68007272c0878003005727244e18039001a0cc44ea82cb016500064e5860909aa06542be86030ed20d5c0a8831307fa00ac000401b877a0ecc20382d9009616e429c838b057e0214333400380061874381803f0146279c004c59d139613544e18025032a08b42be86030e0603dc056832516ae0364074839f00de0f3c2f983e512ba12d400c821311f2073c4618aad051e1d2c48b854504c2271c21489bb0a7208cc0f4860702b9000e4e589c300061f8c5b1400393960c9430187031386000c06989270b3a150400484d50fc60f3c17289b6800733dc4e580f7020202b46168391064a270c03b84a11a6200fc6d08d63000601542be86031a86306411681950366024c04c85f300a226544e38cdf12ba245c05c83cd0b1e080440083c30e5e0c6c46582951132048c0b38b59113e19540128b9700762dc2001c9cb1386006c023801b1a86000c6988391020e272c07b80ad185a0c944e18077094215f4301803f183219340668041064a272c07b80ad138601dc2508032808f1f8c5b1404199ee05d448b822d079a0654049809900a2265466f895d0b1e0804400872f052a226409183850f5500ce2be86030e06034c493859d045a15040ca812703662d5c04c85f3132a23bc4ae87550f721d3c130804705ca06c200dcd43000634c41c88107064a272c056803f138603dc03b84a10c3a180c38189cb045a028c4f38195036633dc5ab80990be605d44ca8917079a2574400831b003301640d840038e06272c0808003003600644e5870101ee30640808be307e6044438e80a319ee1eac03a85c7062a033c5e983088033337c07d821b17a60ba2001c9cb020218743018703138603dc0198b63045a028c00189d5032a00642508077015a0c941d58b57023a026407981eb02ca265413786af0b66021425540339396040408580a1027204d40508ce11396010408582a70e0203dc60c810107e6171c30e86030e06270c6a180331a8603dc16c892719ee0f5c1cd837101c61952019c4ab148e195c2ed866506e200cc59080ad185a227c2ce8b9701b6064a09cc14119ee0e4409c40fb99ee03dc60c83f30222270c2e3838508321eac1248b97113e30b402480e316c60cdc1af401b939604042be87e101f6168c06d40198036006209ccce10e0203dc6a1837101c6195209ac9cb0202187438189e68143272c080861d0e06279c48b873b007e270c07b84a100ee0c942ce8195045a02840d988190ba502864b580a0810b13544dd80848217272c0808002814303dc03b84a10afa0afc48b886f13960654116885f16ae06cc3bd85f3021606c426a83cf0635000e2be89c7122e21bc39d8231057e1c0c30e80a10c0600fc4e5813503f606540568325079e000c0ef40db8f7a1f0406d40418202116201fc081139500664e4803f0032270c020803305b2078209ac4d51395021e60c844d010e0d52091c64d014e059c2e3411f827217b40d840018c12097c0178001132a29ac10a826081a7249c069411d8942132203fc9ef01aa29cc03f41199a860e5c46540c784c229ac06340fd8e06180c09a857705061abc36881b881df03bc07e89da804b009407a4015938608b40ca84d5007203d400a82690232272401c82690fc215f41a2411988c61dc4388802d016d04566d0813d05e600f2084c3c3074202e66d78da10bba02e2075c44d01d5003e5a5800f0d3d013e250807700bd011e084845f108901064e482a7009d00de0238041006e097a07fc99f06dd02e63e783b9017100ee437803a816b08b405a40f380460c8206fc9cb032a03ca059c0a9002a0e5200bc011002e03fa009c01301bd001e1168007131d00f601e80b2817300f405c410f87b6000c289410d8c3a0c2a021c60b0085031600180c48217168c0af4105914a2bc2081c00302d503ae0f1833e81d3000c5c040e780062daa070c0070a85037600386f481b3001c29e40d38a6e149a067cc190209016615a80dc804f2f4c013403d80b200f2065c1870bc903260c38c1907e5001e00389c280b3000c02c406d800601b205fc003037902f600181a28177000c1d340b98006042a059c00301d502c60018382815b000c0fe409d8006122204dc0030795026600181fe812f000c05e408d8006142a044c00303c9020600188f280df000c275406980062d92031c003111501860018a9080b7000c3c1404d80061b2a017c00309f500ae00183fe8017000c2434009826a04e402640039396270c017802b030e1284004800309aa01dc00589c908ba05ec0a5822d064a01444e380250a7a1bd446d83230be608e401d805b00d2018434587050676269c2ce858d1316018c408857910c6) (ReplayFast.packedGroup 6 0x270a008c0cb001a00444e1832501ee1284168827519be0e6403b805f075a09f44e580ad185a0e446a1801d11fa035c00280231a62000c6d080c91832358c0098053121a022c0cf8b31113e106456b810700e2015408c83c302c204540df8b23121233d400b80150171004e006801113860c9407b84a105a209f413a807700be0eb44e389170462032c66f83990012272c0568c2d0722350c01088fd01ae00140118d31000636840648c191ac633dc1e981070afa01540098001138a00244e589c908ba09d44e382b30ef601fa009c895121a067c045889f16622b5c32a8909164603ac0df83c3027a058c179803c80230c94004859d111200344e18077002615fc3828001138a272426789cb08ba008c00e84a100be0064004859d1386004c2bf8705000227144e484cf0022271c006807709422aa42be8023122e0074522823104fa119a00cc93105660354233401789aa272a00ac9cb07b6128400089c5117e025c5948bab02e1004e00689c300ee0024250832500be0eac17c89c710121de401340119392003403b8021004612844e58001138a0eac13a82a700ae13ba006c9cb09aa00244e5800d07ce0f944538195138608b400089c502960094114871100ce15bc4e189cb000227143f189c900720c9401882690166160400489cb000227143f189c9002a1f8452d86e50dce14ec0828260801b06544e1822d0002271400489cb02960094114871100ce2b6408089c9007222340068269066202cc0178581107a265429d87e1018d002600089c51386272c26a8012800702044e54001938600040ca801880030004001801b0b3a226c00884b7003e272c2298001003616743838017138e0a9c0018889001200ac00880030036007c4e5845307b600042ce8017138e0a9c4448ba700960da426a804c805721e43018ba713b605f42bf899303ea01ec535804b0d5e1cc41b481d10966026c04c81d3094604aa008c001003616744e580030fea2224056817d00f6004200dc9c31396006c26a81950075007e4e580031392065426a8039066202342d4401b9386272c00d8101002e271c15380de803727244e180010006272c44d819509aa019a000c9cb00021f8c4e140019386272c00080a500360f94062401b800200b44e540018002065400c401190f2130c4c98a6b10021d5c4fe88330fdd00260018197031a21e2000c707000600ac4e580111396005c4e38045054e187400180650fea1674383888910f2007c2bf81f51326180c2be86e50db21abc43189d5000221ac00d80f10d9e198c00484e28057272401c8b890f9a053200fc00302ed00460418010803301dc19289cb002e271c00182c109420d8c04c40179396005c26a89c3045a065400f80e5022e1c4410f815102a6245c00b89c3045a065407b80d916ae006403183f70be602ec01588a70635007e26a89c30156007a015c0031326180c48b80ed03620ad4047401f939602a430480e8803303dc116819516ae272c02d81c3043a02440a883e500c5005e4e580ad006a000c0ca801910e6128448b861d002e1e7c015806510da138c4c28603163a00cc00f803f082209942bb86cf0589006630180190942272c4ca83250131006607b84a100660a0430e800300821d44024800300821d4402189c3008e128401989170006007c07e87030a4617cc00c81ac8087000c4e5804305461df4056801e8093099416a811f0b25011e05689ca8087272c2d280ad003d01064e58035151600fc056801e807f245c30e84a100e6148c321802a806b06544e583db013900ce0978032805711ac01586368067245c30e813301da0b54015c5f304fd007e00184c3004d006636b8498802f006400b86e70dbe1b9436d89c3045a000c04a819514b2271c07b891701b22d5c2f98ac5093200d4068801f015a272a00fc0ed01de11dc2bf88770c821ada00cc01713862a4c4e580190e5a054c05e4019802e1b6c37389c7122e287437289c3045a000c04a819501ee128403b80d916ae17cc24c803506a603440608005003e088a00bc0030066271c01f871f110e00ac38180f7032a270c30e822d0032245c250807716ae06cc2f980170afa180c4c980270b1e01cc29180af054618e437686f31006104c32186d3034223a201fc9c70032000c2d280268067272c0018033032a030a019c9c3000601dc2508329138e00cc2d2877d05460d8c5044033932a000c402802b0e060064522810d10560692015c0ad1395009e2be809e8033271c0018125025220240cc401186be004405e4017821e272a004c65f01fd000e3868195002e272c0018a931386128403b80ad00de00ec4ca861d0c0600644e5819500062a4c4e180170076000c54981950056009c4e58603064a00cc09980890011006636d86e501b2038400c81ad00b900ee11680f7011202b40378b57023a03a425a81a907ca046c05a8091049a051200cc131025e04cc0b940179386000c54989cb002e004c056857d0c060c9403b84a1134a267c4e38917045a065401286e50102036400383cf01c20e7c01d85f30636257433780190b1e1b4c364852505de1c4a009c22d032a052c3b880130156182407440179396000c54989c3007e005c021803f064a00ac4e586031386000c0208033002e11745498a590e06205418382e50395010e11681950206287a019c027124e))) (q (ReplayFast.packedGroup 4 0x34c40018da11ac610640388107067e0422007c9c3000e0eac4e3800117ca00140098b6301ee30644e580ad185a14b444f8003122e128400a8325032a002c45380d90be60c6c1bf800f17a62d7200ac4d51395004e4e589c300021f8c4e2401189aa02c2003c195001a270c03b84a1064a0d3c46c8843000a00244e580030002271404c836109aa001c0748103004a03641f2812d0242018401c87230291001619289c3000a0eb4006804e800b270c00280010012272c4e287e3111a00940a584d509f2003406c85f3032a019c03b801d00461284001832508ce03a4318805f04fa229c4e381270fd6267c11789171185001600089c50012272c00884d5032a0084011801d001a12844e4845d063e001415989c300ee004c0068077094218c2009c9c70b221dec3be81e7064a119c1cf80d500fe1a9c01b4005938600444e4831f002600044e28009139611740a584d5000a128403b87e301ba08b427c8825002a0a8c0c5857f09da0ad4267899303d900560008011139627143f18b630a5a03dc60c89c9063e052c26a822d104a30b444f80c90b8e003403b8cf701ae0084011801d094234c40018da10196358c6a18391064a0b44204863104fa271c66f838507a6041c05f833f16b219545cb8b21122e2252009c001138a272c26a819500ce) (q (ReplayFast.packedGroup 3 0x99403e800f138e15b403c80f9005100460ca8098801f0c9400184a10502282455e400b8012167400188890afe1c142dd804b0942272c00089c513922b8c22e89c713860bb450782b30ab1001e001837506c60dec004859d111215fc38285bb0096003419284a1139600044e2853b15c6271c4e18917141e14144fa4005939612840084003800a03dc25089cb000600045f28c19138602b41928c2d000e0eac4e3801316c619342968137113e005448b81950016229c0078b9706fe0e3406c400f801e272c00680f70942005405880010196270c00383ab19be2f940568c2d183200140098b630c9a04dc1c283911a86) (ReplayFast.packedGroup 2 0x89cb138a000c3f189c280070c9400489cb015a15f400189930942001400685fb0486257404c837b06c60dd40038a4510020d44005400d864a272c2508011000615fc44480090b3a062c4ed800d064a15f44c984a106f60d8c1ba8007148a002c3ac882f038e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000900000000008000004a000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000900000000008000004a000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000900000000008000004a000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 85, 87, 90, 115, 156, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000900000000008000004a000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

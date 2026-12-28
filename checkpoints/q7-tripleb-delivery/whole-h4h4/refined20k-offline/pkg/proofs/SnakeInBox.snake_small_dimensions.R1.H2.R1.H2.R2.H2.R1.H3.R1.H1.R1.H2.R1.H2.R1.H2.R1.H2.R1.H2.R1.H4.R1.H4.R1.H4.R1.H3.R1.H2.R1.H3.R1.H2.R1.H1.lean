import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12681c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129822)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2dc578a7)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x63e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd618c2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc4c897)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f80e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf025c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4d62234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a8a4)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10960b264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e1258)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc2b853)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14426)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be33c4f88f)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb2d5e2ba)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd259d338)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd9dac248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xde1ac2784b)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc758723e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb6d66234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d53a8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12d82a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3345688d)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb1d5c2b6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x17a2744d81d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf83ee)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb9d6c236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10c611266)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12781e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc658523e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5d64234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc6250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x20238440861)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10e615428)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x139842))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeb5cf252)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043f87d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c8a8)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb215c2a853)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10d613424)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc7d8830e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x124818)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x131832)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf75e725a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb155b2b4)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1b43284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10d1df)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba372)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11f88e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xecdd2254)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10960b414)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c678c7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043f841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235c2c857)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10e615266)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de33c5788f)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc3d802fe)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfadee25c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb355f2bc)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeadce252)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd2d9e33a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x107607262)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x128820)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1a233c2884f)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c4f89b)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe2dbe24e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc758730c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d81d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11b806)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd65a5348)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb255d2b8)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da39462865)) (.fork (leaf 0x10ea1b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c336)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c124e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x153876))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1005f93f0)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba56d236)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2784b)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12789e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc6d8623e)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeddd4254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc638a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1035ff260)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf5de4258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd219c32863)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134838)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba3544e895)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe05b9370)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a824)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba354668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10de14266)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394568a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e638c69873)) (.fork (leaf 0x13625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744d895) (leaf 0x152874))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfedf63ea)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8569236)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x10f195) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe7dc838e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f40fe45d78826183c32386088bab05cc10045d3840227440fd45c7866a0cc420345c5926e23f44af45c3873211622d5c883111626122d0c8310b4116a61b488110b4320d4204456f821a043c203456d85e60bc41fe456b92e607244e181c486d325dc4068369102115a617182df07f9159e15d82c1080d15966e88de089a3134462c456389a2315a2b0c4d118a9157e2688c528abb134462844a7894e2dda2adc4a716e915662538b728aaf129c5b84555894e2dba258c4b116d115262588b668a7b12c45b2453b89622d8a29cc4b116c112d625a8b4c8a4312d45a5451f896a2d2228ec4b5168d146e25a8b448a33002c59e451789822b9a28ac4c115c9144e2608ae28a231304570450f89662b1225cc4b91569143625c8ab2897712ec55344c589762a92257ca97098a12bc544450b898a2a12284c9690a75141649e85370db9140e4b7809709ff0e2407f44fb85da0ff227cc975085a135e13182ac89ab1ab430a867689a7040c4b744d1989a000462744cf8fb21f744c244cd92de25d402482b50072040a265c96f01fe00c408244c9917a22fc20244c392e219e43ca8676897b25c433b8a010ce912de55e8abf010b14e404289768137155404d8972896b2d042098b4289632d745af81418c4e25cc0a08978895b2de45bd84a98c8625c2253cb6b087a2db2076cb2d165626ec58040e7962a039c58b400b80162c9c58a8b17091a002c25f84c1164e03b456b8ae715f2002c26084b3164e03b45948b0d161e2c0457a8ae509922b52246caeb136e2bb2076cb17162a2b344d58ace8017132c07684c115d212fc56d84bd159612e455d84a9094e12b425884b5091a002c6ef8ddd1495002e0058a58891b123453344b5896a29c2258c4b114fd12b62568a8e894f129c54f44a9896e2ab2076c4c1097e12cc25c84bb15fa2bfc5758aed15ce2b5c56c8acd159e2b1c55a8aa701da12bc2548a8715122a0c53b81b114e903b654b8a91152603b426144cb898212fc2598b1116262c042638af915ce2b64264cac5157a268c55f44c796022bac4d98aec898b1314539840d14e913162548a768987170c4b744c195ba108456f44bf896612f456444b3897e130425984af09522a6454d8a93150e2a245418a77034229d2260c4bb155112fe25c8ab6897b12f425d84b7155512f625c8ab889772a840018aa289732abc2088ab0896f129c2598a9c894f12b42538a8c895b12c42568a7c896312d42588a6e896b12d425b8ddd1bb6292225bc00b14ad12d62468a648967129c2578a8a894f12b42538a7a895b12c42568a6c896312c42598ddb1bb2291a259c00b14a912c62468a62895f129c2548a78894f12b42538a6a895b12b42578dd91bae2912257c00b14a512b62468a608953129c53484a9095a37546e98a40895b002c52744a9891a2972253c4a70952375c6ea8a428953002c52844a794be12364b58a5a8017259c5264009801227fc005448b801227f4005446b801227ec0054463801227e40054441801227d400540078012275c0054005800a2654003443d800a264c0034421800a26440034003800a263c00340018002263400144138002262c001441180022624001440d8002261c001440992da25a44c0440792d6259c4bf440592d225b44be43fd92ce25ac4bd43f792c2002a1fac95d00150f4e4aa800a87a322bc00543cf915a002a1e6c8ab00150e4e454800a871f1e2c00343698f12001a1b2c787000d0d7e3af8002863f1d44005431d8e9e002a18dc74d00150c6631b8006862f18cc00343158c5e001a189c62d000d0bf630280028547180c001429f8c02000a149c56d000d0a462b58006851f15a4003428d8ace001a140c565000d09b62b1800684d7158400342698abe001a133c55d000d09862ad800684a7148400142378a3e000a11ac51b000508ce28b800684631454003422f8a26001a116c511000d07062878006836f143400341b58a16001a0d8c4d70005068626a8002833f001c2698004833b001c26880048337001c26780048333001c2668004832f001c2658004832b001c26480048327000c26280008323000c2618000831f000c260800082c7000c25f800082bb000c25e800082ab000c25d8000829f002425b800a829b002425a800a82970024259800a82930024258800a828f0024257800a828b0024256800a8287129c004412589160022091c441001104861c9800881fb09b400240f984d6001207ac26900090386133800481bf08dc00040dd846a000206dc233000103661178000815f08b400040ad829e0012055c14d000902a60a58004814f052400240a5828e0012051c145000902860a18004813f0494000409d82460002036c121000101ae057800480d302b4002406781560012032c0a90009018e053800480c30294002405f8146001202ec0a10009016e04f800480b30274002405780da0002026c06b0001010603480008077019c000403980c6001201bc061000900ce02d800480630164002402f80ae0012016c033000100ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cb459b85e712de2c5c58d8b0509762bac0698aec891b2bac2c88aec8177217c2898b17162a12342898b1510be02ec25d8b0715de14443e584b70a1a13143f2850b1502265c541448d96022c1424684ba81772bac05d8aec911f21a42c1885291130a1414583fc910b25e42428979027e12fa067c0cf01960ff243bcba90d6a2eaa43ac3a507f91266004849909550416082896e8fcb1f9454a45138a262c7a237c46f1b49219e2378da290bf144c59044b7896e2b023e5c7cb15a121361398974907b03540bd883c909336046c1843b12f1211e0d489bf0359210e21b84291305210665e82c3197d20f620882e30f8d1c065fb870117f120de67f88371a011c1e5fb870717f120ce4378852905f132c203482d850e214a414c005080d2056619821f186120366028c0717ee2fe45f589d317c5202e04c80950ddb1bb44b947fb91a6248a3f4c00105ae1eea218c43112f11e4613183de8e8f04f439d89728c8f24dc49889848b7f25d413983850f29165e125846d07851466419882f13091456125845d0785143e49287e712ed13664b981cd038d131e2728798844f191c3268404843f087c11389730e8e25ba0c5c18d03160ff2159c2b312e9130632d865d08090f661ec8978897f10e43c844b5881a1362259c6570ca21012258c7ed0fd21012084c96f09a626a408444a786660cbc4c140e7997a0b4c65f400b8ff6202c25384b109722d6c25a85150a1e002c25984bf09822cf45958b3f15d6131c0738aed165a165c55f40e7958a2b640738aed15d62cb45958acd159e03942df896e81cf2b9c56a8ae515f62c340738b228a1f143c57a851901da2c2228ac51901da14545868b2500162cfa405c4ad17091fee5c38b968a4312b45c144b98a421fec2898b250972145458747fb9676144c58f8b15162e2ce459689bd1655144e25c8b0b1612131c25dc4af15e112e6257850f15ed12be28987fb101612e425d87e5095d202e25b8ac28ff71f2c56947e58fca25bc549850715211f96548805515251f8661f800718811f7663c800518f51f66694838b1a551f566bb88f51af11f4e6e0848b1b85145e6e480091b9514562878afb0a2e1f2c25f8ad68a1f14543e984b70a1d1f4e3e58ad48fa331b44bc826518d506fe0df89728f9f0e5c2f741e597ee07945fc47cd8cbe009c49047cb959a026456747c996562cb42fa85f308111f1e03d806e8f8b21bc27187988f87249c49487ff0cbd1f06276886f0f311efe43784ed0f311ef649d86c1124d1eee12d828504711ee627386788f6f21dc43a89848f6b000413c824104711b7629886dc8f6715cc27084d88f631fcc29685228ec725cc24287630f5f25cc3af808f080d1d8e4b981390ec51eb667f8d01066e210c4bb47ab924228dc49344fb85d213ea0e4c1c912e51ea60358065034d1e9e46c8a2711c11e9639f85d08f2b25d42b384070092186a070c32101c20c9a3c8c26307a91e3e45a88b7080919ce33989708f1b25d41c4878b809e0ab23c4c5e108111e1e0c1815f0946086c0fb4785827a06fa0bac17500dd1e0e1f383e9080d1e0605e80c107f91dfe4ba82b707151df63eb87e108111dee4bb88111462204a3bcc979014a02b41ed476b901a25da3b2c45d074211623b1c1cf038d1d7e0df81c5014a1d760e884068eb720fc4228408873f25e41cf88d68eb3069c4cf81aa8eaf098c4ba475392f209641f3870587be27041ec405580aa25d22fcc259067e0c8a2fbc5f70bf2261230ec52d0b69009e400861c804b00dc01380250e0a186c4bc47518ffe214a3a7c57710b91c262be880110a511be6cf8da108de24fc4bb47038e121c0c4c2474b917a2362382c74b0e0a25d23a6c46d06051d2e4b7838912e90a06140864f04c2099c2d942b1856225d23a2cbaf17851ce65fb81d517f11c9e3b38812820f041c4b7429f853e25ca391c81512ed1c564b886ad0c76182c33a4661928e1982147c5250c510a0614782810b651c162bb838b06fe21bc42a469192e21a1c34886728def362c2318d8c8c6b1c8439986350dd3273c0fc433799fe0cdc68046e5821225ba371c4090d971dbc40a41038e821d14269409b92de269c08140998132026c4b746c999b633aa35ccd33088234d2352cdab0d491ade4b7822102051aae37b89728ccf199c6da46a58cce36ca346c68d12ed0e2e1c589748c6315dc2db435f86be18c2350c1fb139a07da18ac9710ce60c5433846998c96237a2b8c5710a451a3e25086648d1b0c1c4ee83088d171abc35989848cdf357c1f58d608cd725c4341868d0ce511be6cf846f1b41199e6d7846b1b6119964378577112e2152331c6d50da61012329c7fd0ca519864a589848cbf1b443678404854715f42da429f85460a7c37b46438c82238a301c86f0c861c8430146538ff61012327c9730dee28b4377464588121dbc3cb464383f6134c39986378b6a285c2d946358e661752319c9710ce2288c337463185fa1012317c94512922612316c3c713ba0f22315c7210c0516a62d489768c532004368857d0a45189e1ed89e307b918763ff84048c3725d415a89e105610ad615a89748c330884100460792e21c8432586008c0b1d9c3cc460390de160c2da460192e213b447986708bff09dc13883fc8bdf0f0c1e580ab07ce101a2f6c973129a1bb22f5c6c50bd324f449145d98412) (ReplayFast.packedGroup 6 0x26f6275879b046619ca26fc4df09691b8e4b986230df61bd2116c799045a1e822d0c9770b52168429a86e293771684204876f102526de27688fb0f3126ce2138418936321e427689ab8a6e1cac2da49a98c8225c24d1c7211321267e4b780d1043603fa061c231045a16da05fc0bf01860ff24ccc479090e24824cbc3d50642050404c864e932b026404984aa93271c744c8c63d0e31263e0af816109f525fe27184b4826b25cc0e7813512fd263627284b493170e741cd83fc931314cc2ef85b8930f1c744c0c64b0e3125fe4b981c7135a072243ac3a310e925f611f889092f7097c448496d8e7a25ca4adc243112125661d883af07f923f6041830291bb03441c1835a8e0b1c144bc48bb927222cc491487b875a22d21bbc37710f625da45cc8b911761012467cd091a160cdc6798cdd19c521b64bb88650ed51cb60f181a28b8b25e41f2847508c5122e436848b0e5a171245ac979090a04f41ea48b192f2101c3c1813307b522be6708cf4914b338467848a199823352286c50d1959205664b8cac8fc3325c65947dd8fc21f723fecbfd18211f965fe8c168aab15545f347d597a22f9a3e9cbd117d91f465c68ba2895b12b45ce455d971a2e72294c529119e330a294c50d102a32ba286c7d10a1a14a42ae8c628fa31f4464c450d8fa6143445a8c288fa71f2c4588c128f971d7c4578bfe8ebf15543f28be88aab15543ea8bd28aab15543e98bc48aab14e42aa8bb08a7312b429c8b9e895b146c2568b8e8ae30e2c450406f882202f403c818500dd153e3fe852b08221b1c2a78570851f10442a1828e8bfb256c452455b92b217f2257c4af0ab513162578b1b098a1f2c599451b895e146c3af8b1c88df237423746f78dee23f24b5c8dd11f925a66ad8d6892cf35746b349659ab6359a4b1cd451aa125866a28d4e92bf346c2af495d99fa343a4abccfb1a1d255667e8d0c92a733ec686495199b633b24a1ccb9199924fe65d8cce921f155c65144d1983a1342486cc1f09a1242e5fa8c0892132fcc604490797ea302a481cbcb17b9002e0058bba8ab72c6c28d44af8ab612bc579455b95de2c1a28bcdb90a2d15266db85168a4336e46de450b9b6e36f205dc0bb1749002e05d800b174d12e62858b908177240c290855b0a9202ec25c8b589207142c5ca48ff8a162e4a28bcdbb0a2d199e6d6866688df367423748fd9b3611ba433cd9910cd23de6cb88668def35d437b48dd9ae61bda2b1cd710ac51f666b785628ac335b42b0455f9a4e157a2accd250ab11ae669186b90fb234b235cc6b91a6d233e65588158fa232522abcc690aad14f6633853c8a77319429d47dd98c214a23e8c55d102a1f7462f87d118dd1f763ee8c7c902b321c64444d1985e134228ecc2d0a39144661585108fc3309c286455d916a15743f08c25102a30d23f0c7e1188522d660788b197f622be5f287e5979e1f565e087d3975a15565cd8539895a2e2a28dcb31098912b63e584ad0aaa14e45a98b2f0a3512b62568b7c8f972c643afcaef160512de54184b68acb2a0425b45178aca145c3e98dc68a2f145c6e745658aca1d7c3e98dc48ebf145c6e646f78dee36243ea8d7e8def1bdc6c945638ac6361c3ea8d7c8ac71bdc6c845618ac236143ea8d7a8ac31bdc6c7455f8abe1f64698455f8d7234ea2acc5590fb234ba2acc6b91a71155e2ab85590fa231da2acc7dd1909155e6438c908a7b14f42ab87d118e9155e3ee8c828a7b321c647453b8a7614f43e88c728a7b1f74640453b990e3232294c5290a761f44638453b8fba31fa294cc87191513462688529102a30f2294c7e1189514762b1851d102a30ea28ec7e1189114462b08511102a30e2288c7e1188d14362af850d102a30da286c7e11889142e285855901762d5c29e450b895a2e02262c4c50aae14ec28e8b54898b12b45bf44b78a221f2c25b850d098a142c3f2450f88be11c4236850e82eb1d7c4b94091882202440ba4523882214a429148ad882201dc03748ab92f211e43c847bb80021eea3dcc9710d621ee23d8c4110f611ece20687b287bf25e4484875707bd22a6208809500dd08e60008241073608e2093c41302a604ec09340098012258a30ec57b0c39229e20885708c53104431444d589aa25c22eac2090ba9227e19389e306511f1e064841101260b6c0bd87c6913b0cac4d483248b7b16dc50785bc9133214c50d885a912f07e44e281fc8137026c08340b1884202c21eac3d512f11bd637a89728de31bc44b946f38de625ca377c6ef12e51d5600387548cf319e44b84303860625da3b0c0010ec1224e2358956894b122c2524813902625da407c80f12ed22460008238902320444bb44418826049a180c30112ed0c161828976860f0c1c4bb430b861625da1cac44107290c2618489768c7310f431c485f882201ba01ac40d006909be002826e87af0f5c4bc446387be25e21eec3dd12f10f6e1ed897882a310f40a8444388c6110a304c4130c11070e0e18972838b07144b9422b800e08aa0e3c1c712e50abe15789748ceb19d44b846778cee25c2338c67112e1176e245895e856f0adc4ba42ad855a25d22e8c00912c50406080896e81ff03fc4b7451f8822148a289c5db12dd12ae2e8896e87e3002425543ed87da0fc44c144f192e219044798674897713c44b840bb8a3e02ec59a80ed1656))) (q (ReplayFast.packedGroup 6 0x14cc2044b218b2a164c2024b1f92ee09244d04b1d8106021443649af81fe26bc0804b1b929a24aa58cc52d0edb1db42024325864e277c19249a192ee0c2c4d08304962709242034b1190e2214a55bc38b111a2adc4b74b0f8092026a586c049080d2c2e001833f080d2c2609d83d48e4f25dc4328726934f04b40d241c392e6071c4d381c2960f160c582c86f10a52c0e1678982842308440d24aff91e61e6257ec87110ca0c0a115c111045518ae276862a89a7134c02d80fe871f25bc082809b011601243c1422d8f4208b41c78408936725bc086808d0209106e20d89b295f70b54062837f151d2be61c48af7812e0c823c4c5df0f112bd643788548153069405481a895e704440898982825304a4578c13308812b2616b825f12f92abe07e840693271cfc4c94a0f883e165a502c45f14090c064bb8a0f06012a164bb8083159211b4507c9ed060525ae2308302868f21c41c5834710b5257e21e8408921f25dc49e8a8489df25dc507880e88df13bc23748ff955e257a2b0c4ef0ac11ae655786b88acb159447f47dd94221f7229dca110a7514f6508853c8a1b284448744b98aca12e205dc565017512de25b8565142214322aac565096e15523afc565096e1d7a294c4b70aca28442948cd4895b12dc2b284ac8f9712dc2b287cb1821146e2b284b70a3503b62b284b701d9240e005890292c713bc4b546f789de1bda2b1c4ef0ac51f6627787d8909321244b14961909225822accaaf0ab1157e5578d1d0abd2bbe4248d408aff21246a1457b8af615fc202477790fe176a126c777049a25da574c57b0afe1322573c13d0881175610d85d495cb0ff427d825f06412b8e38f8ace95c3101c3c1824907892b7e0a9815707f92b764bb824b06c60b541814adb92ee101456687670ed52b662b9865712fd2b5e0af816107f92b5639c8c04943f25c43dc84e70d62287a569c96f071204142698093009e0ff2568cab9072a260a567c73f0caa1c62132c26512f128be4078a2f10212b363f887f308092b2e4b88679143f287c339468d92ee0b542e3868c950721a4541434197ee078c5fc427f86760d044c1427984f209fc1fe4ac992ee020c2368300958f1b344a68920958b082444b4ac3965a179c5954a6392ee337c19b8a629583056410c81fe957f1cac3384abd843602dc0fe4539896e159429c88770e892aee434858110a52ae615e82bf13052ade4ba81d1039e1e5455ac56704ae0ada559c86510a5137627984dd09692ac64208cb1155b324c64d4aab998a331c4208c93102928a633388f70d4a2ab2377c6ef14521bb24fec8f313f9286e1c582ac801715945c38aab0015212669e88c11a7d15965a7813116a113be4248974896f12dc27785649423284450d8976955f34844408d1e955b36fc28b4aab897202ea4ddc9bb12ed2aa62c3854d0a3d0d9627284c706ca1e6a553c42d08312a962c584fd13192a8e3be861a954321dc5c44a9f92f2098c022c42d07a900960228025006912fe25f8978953b0dbc1ba8982953705640ad88d886f70dec1ad4a9990e20d9c44c4a9792de161c2a68512952710142598a92952b0e2c446832a9527162c27e84b4952301444ba4a8f86ce0d6a11ac23503621012063c0c7018a214a546c26306fe0caa545c5870b161012504ca0912ed27ee4b886b10c8227ea255ca7312e906860d881a109552a264a68924950f2534243832a941b28342db45e58bc617944c2454792de177c2a38512950b25dc3bb8a838a6e1daa507ca0f0e45010e012804300692a062178418914f15344534a7f91e6190a53ec8d5124129ee0ac82210d4129e61218a7294ef1e6c1b2879894eb13b44b8460d880a12cc30f860c94e7097444844738f06189a038c08900e1116e239845b08b129c635686230d51281e50387a094df0b242034a0588f6116226ac9710d5a185426a8a050cf129b620d898294d71ab42044a699aaa358a533c979026e0fa43134a6597ee1c2c5fc4a6399c613166798d04895f153437640ed895e03b42624a61993632c2282c6150e56141252fc97700fe0cd43464a5d99fe0d1468048e791ce19ca4f9c9eb079527862428263064227cc196460d899218321eec97907b227841ee4a5b9a92355252cc96f012e03fa387c70f0811295e479897094ab01f4529c1d9108d29464fc8674949f121c23c8924949b2f345ea42a992f232f407382a90f06118a525c45f08b1292611081fa948f089c3054a41917a29023adcbf70e1e2fe2135ccff0eb63402130c26b04c22042522c8cd12450c4e37983130dd9290e47988d8851b1c8c146876a94831d9c3b04a37842e08944f54a3392f211d41f283d894630a2414183fc944f060c0c283fc944705e40bd83fc943b337c6714a1b98b6093462e4a1198b61ddc62e49eb87ca27aa505c20d040e260a305c60b0c111bfe37c86fe8e0b1c144bc4a098ede1e841c78722940f28143cf46cb907e1b2a4ffc60908091c1612f870491e323c44b7460d880a183430448f1844203fa37fc6ff130908ce67b8d08836f08cc0db86a880e301c442f48e791ce23c44c249fd844e23624fdc4f113f3287433949f5920a17424f5c3e31305278e37e840893bb18ec31f840493af2f545f549d591e61e6a4e8c8f3139b1e6c517879c846323cc4b840c389d21e6c0618231141a16ea4e5c52b0a3d) (q (ReplayFast.packedGroup 6 0x2936602880d0e022932623c96f00a60422622ca5d04d6000c3c14c4388be11e4175817d08b1230e23681a48b3f23d446188c1078516762cf859d15951a9e65e8cbf01ce29ba218c6a90d4e015421882ac988324bc49a85aa937706640ce89ba8b5316a44bb4c3f8d5e1acc2d549938d86264a61ec07d01c507164b9821b038a02940df4b2392f201142168831814e118a2d4cb230b511dce4bb88310ee50116022897893ff05740c7863b0c2218944ff4b6980ce07120e9c08b16d107360e981cd130530ee04586e49873219444c4c378282175a611c64112e1070e4b981cf0272070a610c42d11b1266e4ba82b713360aca5ffc8e51202238a362c6c50d8e10125feccbd0efa32fa31cc6150df61ab431c4bb792ea10e402982ac975716042644b2986f22ca2500c58b17f9262621d83f911bd177e2ef8a0113112ea64598bfe9093308c3998c208177212405d89c9174102ee05d8bb693932ea45d589c9173130d66698cd105ba1fbc4bb49ff917227fa619c22f081130c61648974888b11c4222892696231e7450187a092db0d9c5884203843e080c350817312d930be1ad836d06c2260a616c97500a60e141564c2b8a5a147a5b5cb6b16da01640584a2591c2289446b4c29894605641014c2792de0e0c2654c2592f212fc21c826313ef27dc1eb46e98dd207ea59bc4b1166d2d7616c8b5d166e25da60fca2303f11d863b384b10ec130762c8802710a1305e259869e9303087c10c86f28e7b1cf42ba8980982715d438c4c119a0a341c41b8cef1149303e104878103f127be604838b13de286233bc0511435141e4b886ad0c2e19da02ac50700aa25ba2f1c96f0e6e178c2894c0b81060692604c2dd0fd625da3b9c77309dd2fee0b18bfa8a0314041564c07841203140fc4b858b6e2e122efc5330bbe16ea5ffc7eb12152ff63fb888d10a12fee11387b293a72fdc0ef8bf8934b25dc18489a5061526d61c58b4683ff07e44da81fe921724e441749079216241c5fb8bf917de2f8c4e98be097eb16140fb4bf390ca1fac42e45b78b6e09b42da4bb9841205f41014a118022005c27d825b06fe0c824b0c38b0642096c4ba482f924628b44944127825a049a2bfc96f09f60e0c070882e8abf157c2bf453b8abe2582288c5110a75212605d8bb88aff15fc42446b98afe35322abc6b91a06345229ec53d1422155c6524bed8a7a3282577c53d193d1ae635c8aee8ab334642ac4b8b81aa2e2a21dc43b12f115e6069857912dd10ee21d89748b23034c2c8896e8e671ccc4b8458f81a6163c4b74b97802a2e5a5f4c209144607f25a0c88907fa21d45a04ae38aea2b8a5d2c37f07160e245e9896e94f30a0c16f8a7896ff1f9c5bf48fd92ee11b447e4009920a0022552c63f15492b264bc897504c610ec1ea495b8736097c4ad43af850a2e9211fc3af047d09ee13d83ab15912cd627e8b3497cf0e8c16b82430f7528be51789769153061406a82ed11511ed61cd82e904be1ed2219c43304461262284c0850a111f462b287d097bb14b45ee4be585aa0dfc131832897bb15443144bd390d215dc42b4bd1803e00642e34b81970225ca377c6ef12e504064b78107136a04025e7c8f314ed2f1638484c8978724f44924bc1929a24925ddc3ab075a0ff25d8c6c312452ebe02882ac975b160c5d3c73b0d9a268a5d2c3ab14e52e8e68b85588bd722fc2f54b9f82ae00d60288034973b082c1028982973713244904b9792b229ca5cac8f309da1e625c9c8b3127224a25c8c7e7127a2e3e3608a888c3f1f9c30f4b8d931629e41fe4b8b81ae0ff25c2ca7708112e0e06280e28c27184c3044ad989fa2b625c0c21b0ad527ce25289f28c3f13245bf460b8c3e182a5bfc93d16f906a610481a896fb1b0458d4b7b8942286226dc4db09692de61c2835a96ef035442f4b7592de086c068838502092dce06480cd07f926de3ba89b696c71e3c3d348ff91fe25825b0cb6116c6260a372c96f020a266c372405980b201740d44b719a0a2bbc68986b8905b21944164b6f92de014c35b4b6d80ca01ac0d44b6b80c2019c0d44b69804200644b9821b02e92d9e2dc8a010b7529ae3588a6a96cb1cf438c4119965a2cac08c8ac312dd25064a085da96c732f45af8cbe96c332fc65e82cd12e90b4616682d113052d7e168897496bb1fbc16c897696b721a442e4a218de628843784b5992f20fa409c83dc8feb1fd44284b5792de086c0824b4b8afa14ac35f8b4a96ab25c427687330ce103d607a840696a7069403181aa960b25cc5f0870117d6300255fc97109da2afa2c2c5851609286642d8a1910a12a0e49e8a8296a313243b040098e9200223aec1cf0eb92d3e2308458969b1ab431186a68ff3240448285188feb1fd43fc840496971fe42a8851e85cb2fdc5fc87070e22261211fc2e5047e09c45394b4988da09243e741118222044c1f6856e94db1074536480d980e20345f08bea968f25d413a84f8836f1e6c53b81b708112ace3f58ab2968b0b6423e876496871fdc446885093bf25d415989df05612d0612d82d712b52cfe3f58ab292f70eac4bd4b3d8c7e138425a475b94ca1d6c2044b3b90de13b42db4b398fd62cde4348852966b18fc3d94b3392e612143c24b3181922cbe049885e816b02cc05a83fc96530dc44c14b278afe352a592c263113927664ec83069647) (ReplayFast.packedGroup 6 0x1f9660087e4918b231c46284ee9a6f223442b4d298afa160420247d3911a22823a2c7450fa5331e432885a86730ce41ca474f911a1d3a656c8690aee2f4a262c4c50ab123be6638cac8e33195438c4125824a260a3bbcd29105d1cbe477872f0eed33961318ce49a6b01ac191411b965a046c5954d2187123482638c76f107e31c259bc18f166d34ce29a8845145d26be21e86a6845308a44b745b58b6a1f723fec7c9096d17064d7896e87ef0f3c1fb85c10ae116d643387fc838307042da4cfd890a25d45ac8a1192de025c1c1848512ea098c5088c77019e013c1448cfd0135310e2508c429a6332c46624cb3996625ba697c86510a5343e1c18d0e9a5b0cf41a189829a572b64694c8bd0cbe229c2644d278992349625988d69a470fa45574c199832147213fc27f0645257e1a2895e97672ecc5e34a3d91b628f446b4c7789f631da485c8b3121534861798d0e9a3f02341a283229a3b113c1904c7585e631d268dc08f03951afe29786be998b33146564d1980fa068a114c2290a05150e2c88b3e8a47150c2914d178aba1d1268ac05d00d60c92689c86511312cde2be8b368d7f1afc55445d5816e1752137c2bb04dd343e0498320965f033c5974d0d8e8a2f5a681c59f11b5219e3a287d48d4b33fc6808a5d12bd15862b088670d4932fe64e8cb092bf21144af4cbd998a32b467142c9997a0b2465f4aab955632b267ec2b501ea0c8a60ac97504aa0aec15a400597be00143ad4511982a144267dc74517ae2faa557c32b00be2aba0e2c097038933d636285e8811301cc044885e99e311a44c14ced84b62242672c05f0acd13a6274879a977b33946798c11177a34124d7c097135d13d6590885289bf13d426f48a190ca217225bc4b70a522284675c841192533861b684a499b720544504cd98d7a1afc2024835906a28ba66bc9af12dd2ec649e8bb099ab28242044cd38d1619e2668c4c90f55333e045840691cf25c434588e6999b25e4216897483ef086c06881f6822f045c19d80b0998724bc49244e789ce17842de473d8d9a1cf2660c6cf0c1318943044cbb92e213b44798314997325c432088ed0a0d1c6639d871896bb0bac5ae4cb395e604222dcc9710d62139c33941c1838216e2309c6510c4a184a657c8690b6928a62b18a28888304c42204ac182e62b02643ca5d080e320667f833f1a012aae6548975193a32c45554b0b99fe340452e8b0b04d5229e29688a6986b1dcc2d44489891211ec4944bdf97ee32045fc4bd3911a217226dc4c109b610125e5c0550d45138e2c084e30b6907ee10a81fa977b0cdc66e48f791ee1a9242cc577111a216229cc7e3111a2f4a069cbbd01a614e2450cc351141254661a89508d9330d436444b781a62ef425b455581a62ef42aa475f81a62ef43af44ad81a612b23e5c0d3177a1f2a076c0d301d91d165de874492072ef4481400b977a002c5e58bde8ccf321c33346a5990e1a92656cc3519ad2f265de8bc8978f2ef45e34cab986a33625bbc08900e62dda653c47108be248a60bc4fd182d278e37d89e2994b160c38c4529977a30d40698ca90a5128a664386f71451328e39c8be0994310843be4c9f8b8e25da64cc7eb1175325e0ed898289e713cc26f47e58fca144264ac8f511b132461c5888d0645323e09688c286130b743f58308991b23ac45988d881fb03f4056840681eb01a401c80f487e30e1c1f84c8b89d61022644c7eb1785321e4bc8da7090e36a2406cbf1101932163be8975085a0a1c131837f056d320e0a0848707b932060f181df080d2efe4bb87e310d220425decbbd02fe2efa56ac97317c62fbc56a47d7997a1f5c65f49bf879626fc1e34c7f8eba211a635c07d108d2bb65938d5695d7171c182403f86e600fa213c7fd0fb901be04a82db00dd0a9e13a8ab91306109c15b403f807e0a9a4d6c329135a0caa566c37318d527d644a89f48a372b344bb41c98eba0722246c51b01a72bac576848d01a625ba63ecaef19691ede3db87a098f70f3c4c24c79810a069263bc3fd18eb025419041d98ace076455c4c73825e069a28dc51b01da2b0c58b4c7192ee21943914c6f97160dfc628480f810a020c4074b1992ee13bc58c877a98db1ccc38981fe98b3197c3318c5912e531ae4bb824b15092f1655d8bc492bf0cfc41f895e8c53026404b862912e517be20382490bdd2bde2428af692ff16044bf4b139626171c635840695f3098c2428af8913f0cd4046889e98d71e0c1374c69812e27b2633c51118023052632c457089e07e2631c2d707f927b619089ed064528ae515892098c314dc40845158732145262ec03902012a0e541897686170c0c032830a909325dc29b8c5c8a23212428847dd90921f7228ec8490a392436424890c89a3212426844b7909212da294c8490a51317e4a686c1124131764bb893d0ed528ae51589288bcb24b42f24c5b9666060c4b9495f92be101a128c2d704a2224262cc21903ed029e4bc82631156029c1ea4bab90de1c245d5885298af05f410481fe8fdf25bc04b8b5685bb0b743f7897698ab0e2c54a805f01e92c6e3fb8b1a87c304fc1f0405f8656017c1904c5388f2121c4934c5186c60b541ad4c4f804e104c5a04c4d90f213b42da45e98fd617a245bc96f00a623c2309c8b70c2506060c082f3012622b2625c12f07d20f22624c83719dd)))) (q (q (ReplayFast.packedGroup 6 0x290a23ec017002215b423e83209adb06540cb877c9ad325d41c5877f133a0ad268bc8eb0f4d302e5cc8971170e21dc68b483190620f5241dc20908c205f4605431982fa1184054431786320c5c25e4839907220ec4c24a658aaa29942134d678da22aa2322c9790c8a101a6b0c97904c62c8a6afc085010618aa63ac1c30f292b563f5897704922daa162c4070ace095c4cd41cd858a0732447c7eb111d018e0318ad4950725dc3f58a8297e325bc0868c748f77279415743b391d61e62193c3b30f75016e034805b064d00d656f803493b325dc4ec830495ab25dc03589d91ab929365ea8ad517e229326aec06b00c60c1269bc5771a6d356e2028a8b1319355e19a808d021a02c26a8c05509f1353e242832c9a9b13ec57b4d4b92de0ff4067804f09a5351647989709a8725d4131837f176e024c5184d4186fe34e6131805e99470d9c5fd4c4d91da236245bc96f070a034445b41c797c6071a30ec8790c3915162a2851e93d325d415789e9056930ce0138922985f21dc4b84c298d9a24825e9c2dd05aa22625e4c36508112ee609886068e9f21bc3fb874e96d7302419889a096cf171c4d04acb82f62b1255ec25512e92a8e24a849b130529be10481731579268e00c801b003a16fa478c4eb1595085610a82870b062cfa3bac8fb0ee91f7e22d8257055d19163c1825708c516f643c84ed0b650c561bf804b00a213ec5574215842a1fac447422f825e0fa41e24229871213e210ac64b04520854117822912de08841c2820f017226cc18a8c46845f1c8462684ed0a6608bc2de4315821e014c21a8979072e098c3c18a670b8a118c15c856f08fe0b1c579422f90f213b4390896f070a014c21a8979072e34cc47a841f062a19cc551822f0c891f6e2968c4c8b1b1f6c3ef452199fa2daa114c979072e221411444918e7e268a107c41d0922083c29042298e7a25ca10acd390b1e16344b780530452085224ec4ed0ce508562c68214890f12745e4421592f208544b986cd12de0e14029858f086a2ba44788b6f0f56016c2438d070ea6098c20380390571127616281da88b70b4c537441b8fc62f4a10ac2150e42160c0ac864b10d20e8421a849f083223d420f8c32842b08545dc896e83bf04bc0ef81a2842b08543f58c38842b0bac0be849d04120e840ac80c51852106c10a822306fe116c617472d80fa1cb2581c05107f928d61748ca28f971b244a942bb91f21f2a0f2c52d16cd075e15d82c103ad07763ae82cb0399076e5fb8bf903ca2f7c0ed82cb1605075e0ee81d6859328d4146412589ca2732073ccc5024a0b240738bdf084d34fe2d485b90a0e102269ec6b10ce930ce62684ed167614cc18a867314ee30ca4dbc879136d34ee12b84069a730e5c4bc448389060fc25b5c75d16d6101a1f0c48507c1152618a854887c3098c1f048b9927222e2609c72118252f063668bc09a6705642518418823f012c158411d823a047c2034bc38d862f0a055c0ab034534c6203856700960ae2534c9791aa619bc53441dd83c2077420340a792f211e4053411382260e523efc7df13092dae03e8b6a946b28d426384b088ef11dc1f84bb9893e02dc5dc4c3b92de043461d4d0792f204dc1f483dc99fb073c67e4d0380960b044ef4cfd825e1d62674c37f06b52ee60ac822117713006600851c99cf1bf436e4cc999922542670c4270e0207622aac1d90aaa1c042134cab9a06235a3bac7750f31328e1418cec992f1a9c2108bfc86c30d844f54b6195b22c5a255c4ab07f9253e3538a5516c123864ba8ca9108234c23a1c73b0caa1c7a2e8c88b129e1d0c2e8465791c2236c32b84c8981f288c60748b9917220ba424c879109114862348ce08a2f148428b486d8ece21b238fc71f194931d6046810698e311f42b6845886f70d841bd48358a6a20d2146c28d045a1c8a621cd050ab115ee2bd855894cb29943e44bfb81722de250acbed196926be68385588f2f26bc5fe46ab942a1aaa2fbcb2d0bee2caa2a4c77d0f2d04966548975193a2fec6588c9310823312090c121024902ce4b780b31885142e285854898df11f463a4b05960a1442636c0ed0ab931666648bbc98ab14e458b44d984261362621c093020d306e67c8d0897f71f844778ca9102907665e6875f084e328c0e341d783b2075c55c41758042022c0ba45a9833606542d44bc997ee2fe40f28c9696a3013c59bc5670c351d860c987608e7b1c8439e419182c606445a849ff82aa2cda486c1930d9e27fa093c39d02f2049a29ec90d0a791346268853c8a1b2434286466789a21432290c6670a41142e333850a92a332ac4a84bc7995633a25deccab19cd02ee05d8bc88a3b306c28e4bb5976a2f1a5cbc48712f10a9e1538974969333f44bc4b0f84e631ba53cc88d18a9298e0bf8c588c1b1b143064a419a6625da4facc7112ed26ee0cf89ba93270e6462149898b1a264a4b0c15517f5256e19a848505aa0dfc0478263065925060088b96918f22344b046bf804200745a446bd8fda1afa309c6bd0c251d263a489f484a305fc63641818166060211dc23b04a1182e31d860a912323d44c4487d873629e2313c62712f11fc63f88a408fbb0b5c4ad457b977a298a07ec06b01f9136e4b7810f161d093e1278890836b15ec0da84da812301ec04847cb90fa25020e3c7cb0fb906fe0df805d038d) (q (ReplayFast.packedGroup 6 0x7160e2897290bf02642a6855112de0e244f6483988da33f23fac73b132118c603c885e848b008c00e8244843b1e243184213842608744c1436186da0d823c7c4ed179d1c4e4b888f30e2506d613a81b48343058c4b78741152622340d046ef8c4a1bba3abcbef18091d1e6088aae893b23cc24e47258236001238fc78f18991c5e2bc858514722bd231cc6230c711c4e43784ed197626f45c2460592ea0ad4157843b0c091a6616a899e84df23b434c42458b8e091413746638fd6198a361c8eb11c5198e43488568c0b09d451e45fb96662b922edc479169d163e12d897c8ab71fb445341d383a625ca260c97504ba2eda220c721088111163b885408883192c65243f780920aba1cfc8c107f6325208fc9750ace10e408f8ab483e311c45a941e791d21c9443989330bb5037e42a8a3910a5036e4378854808322343fa402d90723402014c0db01be1c5c4bc839707360e745c586d3073e10ec01480df01b625e4361839b073a163c5c58b3912ee07c40f380410cc500a64c5802d081a00a460e8a1b0ead0fce4ba82731b010d665cb844481bf036c06f896f019a03244c589788637192c60940df8b1e349c567402d81be00b41fe42dd9262251449241f590f21812072c9bd0811036e07281f10b1e079c1ac80db01ca0d640f8858f03ce2cfc4bb8ae30cc6357c4b840db92de02dc06d871310de16143618b3f0da625dc01381f50cc5036e07283590b1e07c40f38b3912ee036c3318d5f12e107d604284e283db11742e140db92f203941ac85850b1e2bd451c82dd071621bc3a887090982032401681f503e21c7c0f683fd01b62bdc3a1897283db1d1c2208606836b107c553412b82562bc2072c3f312ee2ee44b780d112e236ac05b872112ea07c40f6858f03ce2bd4437858509da2cec31587510b6e1c2451c8c09079e0214676866316e61b0c4c3841306360fdc0da88a30ab617ec0728719166625e26d5c0d1049a092c1218b7310de16144798413098e009a5dccae307e625dc0f881e712e2357c331c46d17720692248c7f71a6d093e20f8ccd083108f611e824e87e725c41f9896f01a2150a1f9c1f503e2163c59c80d701aa124459a8ba70cc625cc00083fd07e625e2573c083191e2d021f9c12d15cd0fbe4ba840708b6095c3bf411182220fbc1f98af29b53116c4f44da784c625e26d2c9dd0c11368e4bb847104960c02212c979084a0f8c5234da195162152566cacd12ed22ae4bc842d075222aa6cfc24119d9170e23c85c29b3b0084011897504ea159c12b842d133509a637a82690dd9322e0988632942f288c60345bd93621cac29b8a170b791dd6272877496cb25c46458a50806b030401e80348a370214041851b0a3d11de3668b6482971ffc400822711b105260a58149108611da252c20d094929464b8864114d629426cdc97706ce1a322e0c21b0b812bae0548aea9b330b644914d9781321bba03ac075010e217a023c047021134ce13e8d32871b0e3424c4d9392ea0e241318bb688e725e41cb84729b2325e423d839916b12ad655a8406860f25dc16a830688ab05fc22a4d8f8412288c1004927925a249a0d0c5530341115622a89208c9319244c6489394de271c2ea47bd91661ef2381c703112536363b787a298ef13245214a03890a31da2a0ca030f41010e02183fc8a4f149c2a0851e9b1725e413188b49adf098c4bc4abf957e35ba6c4c973004200640b987629817123460540d381a625c24e5c2631395327e00f801918121fac64f83249b0f312c4ed822e8e331b3438c4d67887610b45124765893e1d926abc0bb170e12e2164c2c912ed32b63f18cac940b05dc5024d4b9a9625ba310c18f0c4100d6008803496d71fac5b549bd937a25c2073c0e712e91f4e3f187d295c71b0c57147a583261e92183c30712ed349e390897087c310e41f04229845225d2681cd0312e920d641a8976909321244bb47438d761d0a2d4c19d0b5128ee4938a3b124528865108972847309c411c4c2780fe355a4f0c8011acd1aae4b986ab0de90c9e178832685771cc415d472f926e1cba3b0c1630ec106463ff819093b302044ec49cb890a0c8a4d2c977048a0cc44d249ad9002272a155c2ab050e25d24cfc5c713590aae4cf82ab12e225e4460872712ea10ec13188b51461267e3d388f312e11c9e479864111b50d364598d16855702541a683511b0e0aac6138974855725e4242832112ea0aac3a7896f0092267a155c8a9010a0254208834d06a2309c4bc848513c2353c19080650fee2d643c186450b8e0f7c15589770e4e267c3e9858b1a4d361e46087a711e625c2613c26312f1304615b8033055915164b78097184d1496292854491f323e44998d7e835704bc0d54559982215626c2cd8512e9179649985e49b0b339413182b69b0710ec46f4d818ace26764ba82b5133a0ada6bfc7310bb535f6399872103f92e362648979081a2e326a5c3851a9528a66b18d951451291e4bc846313860f6a3d2c971044e23cc523458992de13f42c487a49af725dc12588fc957f0a1c4ba4a478c1e2afa310c621148d280e501879c9af3090c1e244e988121df4274430781020cd41834d7780f22cc26bac9750872014c3dd8bb69ae70e2c1bf88509ae325c4390863d143d07260e48972958f2f0451f8ac68473097411c4d6f92ea0dfc27c4a438c96) (ReplayFast.packedGroup 6 0x132a109c96f009e140a08bc4ed154a02560fa840480c325e4131842d012a0e5c52380610f06084c08b837f1821084e4b783890092025c4de4117812a25e41cb826300c210b452387830aee21bc608838b10a9032e0b08024812b25e41cb826300c210b452387831b160a144448287012a032c08b838b0419045e4bc848504c610b41cb8d8b148e01843c18285050e222404a80cb012a15dc4378117167e25da106c57710de215208bc9ed0fee2162065c96f0712086c5b984ca80d3012415c406180c20dfc047897904c601a445482ed00ca353a034c06112f210b41cb8d8b04c6291c25182ab022e10641db8a3506fe023c1fe840d042601844bc842d072e362c1318a4709460aac08b8419076e28d45c580cb036a0ee41da88f512e2023c034833b16ea1e944bc8485085a098c1cb85c5084a36d410689890dd11e963d4897109da26c40fa857d0f4a10123d4c1730f51084e4e5874f12de086c6a5411780c225e4242837f011e098c4c783211a9e01a43a78b7480c3032c10987e310d22f1429c896f0712023c4bc842d04c60e5c2e28db9084a12141c6817300c200643ae4061822e01845ab859101bd045e08b8b8116fe1f42109c0cb011e25e4109896f0712272c0348b570b222ce23e8cb9d108d0e1e6868aa10fa1084e06587eb187108361068a0b04260e1c24c40cb811e00644bc842d072e362c242826307b225dc5f385c71ba225e44bb895b072e121413183d90032171c0478c91019628626e8c96f07120cb416d878a99e30e2c1bf885a8743127c1d0841897df25d415e837d056d21ae435836b11312ed64ba8017002a28c45f74bb388ca33c2023c96f021e011a4e4c397137d12362468bb3176a27242ae4dcf884e30bc4334dc58e8a319c2888dbb8e72332a6d1c36711f9367e4b78b15158612b234ccb8701d909561bf801d04aa1a62430c88710c22172523c979085a291a6bbc9751112364a690c0530d3d1e1623c82631a41118616c8460831306243c24d5784c60e243c541cd839a0b3c3ae41dd983232520e6c1cd03b91e2e4ba88890f160ff2230c47b02ee118266cc55d10cd13fe02984fe985715f46154ccb97c2219a4edc4ed10de1e6a1e4c3c913b60f1265bc97317c61ce45f58c008feb1fd44bc4ba18fd6331a076c0ed17662ed44e48c6c969f36fc5d08bb5170a2e24636490392062d3a5f6c7d517ae241c38e8dc4977b332c5de4bc799962f1a4a8cccb12a123a65f688e898072fb465b4aef95de23a25fdcaef196d1476601851c8a23300c2884bd99aae2f625edcd5717b5002e6ab800a817702ec5ec4bd781762f6a3eac0bb0015034e06987d48fa3034c5eb448d891a1f422b2c48d0ac903b607687d095d72bac4bb467b833619ea362c6c51b752ad6251898f19d127664ec89768a37055428d49c1956a25d2477c9c112ea135c09d8a30829333644774145828a0522506c2871419230e0be88c2874b09cc5fd412b874a057c09545278b0e149a64fc93d1b4517061388d9e83db0b640f6426f916609ba1c6c225071909de2e0896e806b09dc01a462183261882597c2db1aed28161cc8a0481971fdc64f409181960242453c2ed165d1fce3f988a69b9b087c04c80f70a25091612a824488ab230422a486d831e1e92258c977154a12c443684048cf729ac30a867a9b97218442a4dc990de009c44c4b4f920e2d3a6e3c6db0c65371660c84d0969f2d3c2684dc38c82370647988d89b7f03b42b247f5827e309238ec97317c21c043ab46bb8e3a1aec2c187f48b1f104c2ff42d785ae163a6dec56f01c536ee26488ee9b7325e41cb897c9b6f0ebc56b475f8066101a0e3c75f038d102e21d840b11b53386437858301bd02461718090838f33840e348298232046c41487c8866325dc1988b1e8f3b1e743cd824d15f926964bb82d5134936d6010801904121d7403e8173108d30ee4b780b7043630ea6d9c96f016e136a5b3c97705b22d9a6d8c2eb0b8536be47a841f0f4136b605b8a7a9b5713242f44d8189da16da5a2c49f1689230e0bf8173151225ca04dc083118500ce0198039013523be202860f1b4911862308459893e0ea422c481591de32a440a4bfb86d62fea6bdc97706e635ea453c6d1114d1d364bb807b0e99357e0148ce89a4f0ea424f8480965f00540098b2e87b325e409c83e907b112060be8480980f128c6034cfd92f22eec54f4cc3929a197c4904a0d89462bea2ddca0d0b751c2e21d805509ad13d645f88bd09e9176e38581d512e5120616c85da8723086c2168391090212625e1c7e7178532d64b888ed0979329643c878e992b32a44ba88e9128633ac5774c5d94ba32043ca4c3d94623042123c247080d1e164b9847b0f09307616381cc89af25d41bf84d6982709343cc48ad944622b257fcd7b150a093457f4c0b89921e9a602c94719852fbe4ba838509812f3e0868c3c976f25d412d8bb6977302645cb86ec976f0a141564b85973221dc4394b4f949a3062578c8eb0ed21e62567c86f0e11149e400852693b3171c4ec84069473302c3ea49bd98ba0ae24cfcc11080d26465578462805b00b467f40d981ba036457e497d92f2095c1f38a46927f1fdc6048af891d324fc6548cb488fb0e2404b825b08f91576246855c85270434046810a845b0a4c11648a38fc62d6a439cba117650796434857d03c9))) (q (q (ReplayFast.packedGroup 6 0x1b044bc843914ce098c1bf893d12e200d447987eb149e12fc231813b062a23bc157841105da36ac55784e505a627322e4cd6b12d113764b8872b0939119e01a897112ee0d9c4798a85049a1f02177c94d024900d60b38979159a24f44ba837f006a09cc4428263087225cc53386c117220bbc0b3888512e61b043a98b9719110bbe69882ef1a821fac52742ef92f20bbc27d8a4f18a10c4e2c088a28013252400441fb91e61e9a0b2c20703f504963fb8a2a80f3055c4e2815302b605644b8816711e6370446d843b12f2299c4ba888504c625cc3608079127a1fac4328b91149e031c678875302ca0ab415789e5062630e435e84fb1a82132422d812480f325c40ad81591b8222fc47988db0876299c4ba897900f22eac01389c502ae054c4bb80ad0fee2a94023431392de15bc623429389ba17242e68312808f25dc4bc82630b8a299c4b780b707120a4c0298047188e0abc12c8407163e0b1c23f846715e501e60ab815312ee02b4131887d06fe0d9c56f8a5f00f20fcc6cd804b055e0b4c4ed4ac5972e265a540ca8b0fa526b64a989ac8e6f147c28b416782ce25c221fc7370ea9088e21f822287e30884149416787e2059c54087eb094221a444c43f1950205f41f880c50a850fc635d8ac48447088c1f84a8192ee05f44bc81ed09422a0448f8baa950325dc4bc847902fa2a046e14619816e18625b3c3b716cd1c1621d86268ba735ac3ec448f8aee2bd220ec4130d3a356a13cca8b10a1097e1b5827906b5059e35d896f044202dc0b382090ba5059e4b7825f0302055c247849712f211e44ac816684bf1aec4b78221016e17620b3c97912de088405b8adf04be1c1420e816582ca059c1ea4cf991e6294267bccdd197926b647f89ac884b25bc05c84248d7725c44c489750d7608644b780530712025c66b46bb8d7625ca4d7c909114a14ec4d78c1c985733cc6e98cbc964f2e1c0764b1f92f21e0c15783db026e101c07a8b1e92d325a459349ad846626b2285c51f0a15258e6a4896297932f245de49ad92ca2e8c33d8aed0a2e35944d64c1d92ca2bb4593c67b1aca142c4d6c7d90a3d155e68285568d731ae46ac4967964e259a4b1cb271ab1255e67c8d0a921333dc4ab490799ee342a3eac7d51211002e005890891ef1f5448346f78016241a33dcd9512c519366ca86f68a3f365447b439390a20e4c429451b810a147a26ec64d09b9096612c897889330fa41e480a107b9067e0cf867a831f063c28d442b885612624b5c57d135909564b58976839b30740e641b5804609520d0c15502ba06820c9c18f032636920a3c397036905160a3814486eb124c1ba40cb8516032a3f6c7ed185506260c489728a4f1b1c29342d784e20b5a01ac00d006937762ca86489a7334e44ba449d893a25c2686c397085e3432038c07107f9376e35a86729bb31b244aa441d8222042203ac07507f90dd620e846706ea129224cc47f093136e612683c49a67160c325871285270e24029829289ff024c27f418b831607b2686c41f1a6526460418d9a84b3101c12c899098a304ec25f46e98dd2109a5e4cd0d1609137647984dd17912cae57c8b148f9333bc3e443e18f060f82467c37f04e631423e4c8cf09b633da2aaccef12ae254c67b833719ba348226dc4db178d066e5f08973155633143e48555033636e22facb2d1656046c2fa86a4864b361c203408f811e0cd419240439462010a6cccc091b31372e17582ef105d238664e88e0910f221c6e54dd797f2176c5fb4dd5804600843534dd3832a065c5fe419d833a067c5fe4dd18032006c3534db982321e5a3ddc97507161eec50d46f98df21d526d1c02710a5205e49e87e7102d02fe1b380bf050e33a26abc7451789353e40a8ce297f72f8c5fd89728dbb278c36e4541849a092c2a046dd8dba10226a5ccc5178d1f5e32588f311b51f266628aab0fae1f22181c97706e601e41814d39942a2ef2690cc9b0a0534366178d0c97f734345fd4d099a1a1d123fac979090a1fd23e4c7c90aa9140e6018502999f128c6af4c9187160e0c50c4c7384fa0d8c46e4c6992ea098c1c48d74860725dc125845d0605318e0148c0c82eb25cc00c817493931e0c4e4438797321e9425683868ebf134c3af45b592e62f8c39c85b4977b31645588bbc97f72fac5e2c73918cd27ee27589fa96af1f8c2d048f192de25cc0458b568a0f25c447d850714d623c4204495d993a32a45558cb119c62f1c67c895d0a7634246858837906e33bc67945ef989617ba4b5c08312d52e264bc842f08e52e064ba842d1aad0d26438834910a52dd638e8bcd149903964b88ca501c92da664d8bfa837b25c447985b88373015469040ff837206f407f49f1864627c41944b5796d21b925a7c96f0442311a5a1c57716852a0616c876484cf16cc1338a208be717cc29885b29493368c4bb4a478d5a25c24f3c18d15ad271e0ac8a808fc332743f042db8ada170a056c2db18c502ae05680aa937b02dc52442018402271c0fe41c992e6333c0e449b188f234e2353c6a712e922a626d895090b325e41f48858891b12345c28b8890b304e41eb47d184c612141c48c688b2f0ff44c5812d0b2d1ea643b8c6d10cd073e0e78c728f4b2e645a746e9985e219a281cbbd09b732a465844cb8566279c157442592de0e1426d43b5806a0ff215cc96f012e) (ReplayFast.packedGroup 6 0x25c4320886f11e613b46e1872717561d2c21d80d11afa322c348897f0992197c2be85510a1e146c389885d034e09cc55b45298e9e25ba26cc72712e112b62f8868a86ab2e6426c418992e625bc10d809703122dcc1098c70848f25c44b980d312ea1fdc6e1874f118225bc4bc87271756086c21d897d048d072645789570d75039e5e68b011472039a08cc1190a51035e4b9821b02e6007c01081d313860722069c0d7179a2c042468bd5173225e44b8887701a625c443b897901ae2f34580848d17aa2e641aa8bad181a37145c3855c86ab25d45e68b01091a2f544b98be30e722fac6338c0d18c6160c59f831b0be9034e4bb80d3175a30346e28b870ab9034e4ba8bcd160212345ea8b9912e62f8c39c87d117d625bc58a81670fca2b0c06941679602367a06bcca919de35ac6a38975160215945e680bb091a29344b88355175a30344818c19192a2854318897901ae25dc66f83371a72254c119853b02ce035c4bb833719de32a45808565179a02ec2468a4d12e20d545d68c0d1832337c69c823308da25e44ba8903192a285431888771ad62e644c982d51b8621bc47984ed118222f445f854519e6338c55585f7152627840428add19261e6464d824d196208bc18284ad198917de6068b870bed059e6888ba30e7e059a256cdd10b8d035e4bc835512e225d43f584ad01ae1d722fbc96f162e1f445f0819881af11b43f58ba510d2190416a80d71b8623cc27688c1117e236c4ed879908760934117857f12de1fcc08b457f84c6227c22d83f71625035e43e88cf01a2035406b896f0b2e1fcc59a88f5181512b63f589710eba1fac1aa89711b8634ac4b8864119ba23cc46d8905120210ec6e188c106aa25e44c98ca9160215945e680bb091a29345d68c0d183234e43f58975174a21a44818c95142a18c443b8cef1ad62e644b78b17095a362c5a444ad97c212b46718aab170e0662256c4ed1aa6242433782631952351c5808cf312ae151429d8cff1a0229743d68c81108a1e5c2df8c930f3215fc40284ad1afe17da470ca5d0ace321c5d2826300920abc4ff8abb0992359a2dfc273134616fc15b8783025e0a6c14b83c68f5f29c43858b4c86ab25e41aa897312e225d43e8896f02e607b45cc8b01162a2b0c2568565179a02ec2468a4d11ee2f5465b853d192a32a450a863119de0cdc4a9873917c621dc6b58d47063630342da8aab193a1f2429d81670af62e1c25b435592e225dc3f5875d12e625d44b8897912ee1fac5d2848504c619041558dc311e613b446088db16b20f7c564843b0e1604f460884d712fe284455784c90aee13ec1aa852d005618d4657475d9756370a01dc03b06411cfe0be81ec8aff30744d78c4319b62f342bf8dce8c633324454884115590c6e39f831b0daa2b6463b45fb8fe633420cccbcd1602157443381988beb25bc1c4826312e605cc2428af70436025c17682130bf515fe6eb89d3161514765e68b01091a2f545f585650176293451c851c8aab30046dd851c89b325c45c3887719b10e064b9817309b1091e4b98173090a091c0e287ae8397086c070805a82730e04215405b92de03443c3805a81c3128c0b080d70d41016e4b7821b02e612141c187ef048e025c27d805b01c21d740e581390afd15166a38554848f25bc10d80d10a89071e58b896f160208cc4838cf319c6071c470411b883e046408d82471391071e2fa81c6833329940cc86308c7718ec04a413b9a8e19bc09d48df970e1572438c4c919851f0616a84a318e5034e4338aa101a51d4e23889d88ac71fdc661865f147e158a392c8ed0c82237a35dcd470d7625da171c97705c61d3235dc3370aab25542aa464d8aa22882318cbcd084e1c940e345558a76310c0b34359993633bc2aa87c9066e349c67988ff17460d622ebc91f175512362b2848c8b9b1fdc62f45638fee25344924465929a11921accaed16e235946a48d5506b112fe364824888cb1f9c492441d91e6089c46c435992ce28a2149c4651545092667783371359059e6a989791a8e19bc60e4035806a25e41cb88c11b8625c203cc24d1621011e1ce8439131628c45d7403f858200fa01ac03512f225d4442843912e6299c3608047127a1fac52787531872158a023c975110a25cc36089790872299c01a897112ee011c01084210ac601e460488010ffe297c113837310e2059c45f891709922a2c6d082931ab5059e01a8977008e01e46048a5f06e625c447988710ffe20044ba89790872299c0108563066a22144b986c102ce0d644d0824d098e1b120b3c97904c612fc54a816680f325d44bc843914ce011c0108563006a21bc44c404792ea00d44b885cd18121fdc400804700f22a942644079806a25d42e68977110a25cc36080790ea609241ac8b6a80f325dc01a89750b9a1fdc3ff89711002089c4fe8be711e6238c604804700f210743c0407992f225d421c8a67080e25dc01a88850b9a1fdc3ff8971100227f45f389731812011c36080790196175c4b986c112f21aec5cb8c53024e363c51186d707fa193431845d7897e05042eb8aa5004d193604c8980808f25e421c896f0442011a2e6cbab12f210e4533888512e61b044cc87530ac621bc44c456392de02dc2b78b4e88cf11b46c34167986e368209dcd491aca29a432685630a3e145a01ac16708ce25d444289731722)) (q (ReplayFast.packedGroup 6 0x19044798dc90cca304435f85ef18962f4c3128715084227640db402d92e200b4030897481a711b411782ff039d00b64bc808907fe0e5c24f84a3005a1fac4b9863b105e11c46258935125e29fc482864117fe2e844798bad181a13b44378b870a8a26142d583cd139a1e8c404811a805b02242518ca912de2c5c4b98bad181a07dc5f0851d19be34e44bb8975160215945e680bb091a293447b853d11d2285431883ff082a354c43b8d1112f210b43378d4717322e1c0cc8aab19c6034c2a28b870112128c24f8ca911e619046a98973175a30345f084ed10ee21bc6888979072e19bc6a38975179a2e6458087f701be2eac50c8a7f17fe220c44580e70e621664172802d165a12dc4aa8c1b115e23fc5d18b7112ca0672073ccbb093a322c3408685141e071a069c35904c62f9c3e38c930f1a165a019c96f009200cc15840918b0220ca044c97501a6018404889730e8215dc437897501a625e44b8842d01ce19044798263022e0a1c044837f0f5e0adc6a8878f0a8e13a208bc975160215945e680bb091a2934069811712f225c44b98bad181a30644818bd510ee2e6407381671b8a23a40488ca9142a18c46a9874f0c822f845528577072e19bc6a38d11167e372466f88bf198204c45078c930a32338c1ac418997ce062a073c86f012225d4069811712f225c421688f30e9e0e245f382630f8e2f4c56b878b028e05e4095857f13b502464ba80d3022e25bc4bc8971072e13b443780e702e61f4410d893f11e606f443e80d1012206240cd8ad7028e34ca0dec8f309da11b4670871717ea35f42018c8b141e304c1e140e792e225bc08b80d312ea039c0af816103b1039e4b98bad12de034c4bc839712ea10b408b80e7050e034420c86a1044a085c1438397085a098c16a88dd0b8a0b6a073c4ed01a625e44ba8147048e354c43788f314ee25cc4b78be10a3a2c042b28bcd0176123452688f70a7a2f5443b8b99022e237c5d68c0d1b8a23a46498c9b180622a43378d471a22039c0e5864112e62eb4276886f0fee253438b8bab0d4229fc490821f04a232ec0de849d050210220e5c3590396287216dc35d14d90a063408280852b116c4cd861b04ae2c32123c11701a6349c4bc41f7979a2c042468bd517c22fac2f841d98f8e2d020d9c63d09521a820cdc17301222b5c0fb418982e611b431a8d7d15ae01ec41e81b3048d036e39080db156618ac59d886f1b0233841e785090ae217f429f411792ee25e408b81890fd6264c61c418992ee045c3f5897912e2034c4ba819b0312076414a84ed129a190447985450c76331c55d81f517fe197c620892a852b25e44c9811683b325d40698979022e05f422f814702be058416d418992e605dc50282f108be0e5c0c4419b92de1fac22f878503362eb44c9817d0b860bc456b814703fe1ccc23584ed11e62aec5c084130129066e4b7845f072e25cc0bb847d0311045e4bb819b022e21a43f58898833725c42fb8117033625dc4ba80d3039713b443487eb0c8218ec59f8cc711e620bc53f85810afa01840fa879b17fe24bc49a8905012a197c1e689850c4a182c3948735038f0a040db419b92e217dc08b8bad181a25dc3f5897901a60e5c31d882f170e11c46c3811b14322aec66188210ec1046e66e8bcd160212345ea8877173215746e28b1712de046c0ec8aab19c6159405d8a4d18323274281890311d21b244bb87eb1a2219bc6a3897519de242447f88e1038e2e8c679896716e2352435c813a822f17dc4b88977052a21e427688f303361d043f985770a1e045c2ef86250e2a06da0cdc97519ba2c042b28bcd0176123452688f712e221dc5cc80d30bee25e45c3855d17aa1d142aa853d052a324c57786c911e613b44bb88790c821fac5d68c0d03ea1e6c6548dc518fa066c5ee887112fe015455f419b9952326c6588d53181a25bc1c28b17050e19bc2168cdd12ee351c5808cef0396098c5f0819b056e30440cc8ce30f9235b44ae811919e61a944b288a50af617d214ac97501a625e4044c41f028e0a1c216826306fe0c5c4c782b7182205ec06a8ce9052a02244e4463b8fd627fc55d84c88bef25cc069806112e917d62ab819d95da04ea08ccbcd1602336c08c819d087a274c3fe45f186aa144228ccc9b01cd143e276863f0c7511ae2be87da81cf32a465880e6862f05844c78ad710ea170214bc3a3052d0af660487e715f10a5e1208a34848f069c4238733191507261058ab881a7034c0e4874f12dd072606987f7048e07244c98978848f2eac6e18970839325e45e68b01091a2f542878be117d6091c0698d6b12ea159405d8a4d17321fdc4b88877175a30344818c19052e25dc66f846d0e9e21bc47984ed1b8632a464a8b171756230436480d1170e0d540cc8511155634e467181c9119e25da0e4cc930f32093411781c902332f3466d8dd51ba21a9c5ef8118852f091c4b88bad0c82034c3fb89790a1e25344ba8bdd11e613b46e1872707122eac46084c912022414068897f0b02137c18980550d261a5c44185450d221ccc39885190b5611ac49788c303fa085c112831704e6186c14b82bd05320a6c55c846913e50c5e65283170812152c386864e862f0c5c38145458c821ca4357849c8a5331645de8dd51ba22f7c633451b843e06e2287c0d30a52034c12389790fee05cc4a689750436) (ReplayFast.packedGroup 6 0x3564ba8a6309921eac5cb8c2502d22afc20e4047824e0b9427d897506fe264c13184ed11e607d443c84390af203545c585df1462011c67682b7049a131c3cf877d087a116c0e8805f12e62e5c32f85fa80f7008c4ba804312f2049c4b78d43116d010e01087eb004625e461c8bab05b6049c4ba896f00a610e45d281c7176e2e02010c979004625d421c8021009601ec160811b12ee092c073836305c62b7c0938b8b0085039e4bc8023024e25d403d84390042012c16089770496072c2bb82631a061eec15785ff10aa27bc07341cb92f201ec0118c6912dd046e4ba825d04e20aca03dc971004625e4010807b024e13b4479897712ea21f4025843904c60b5417284cb07fa0b4c3cd854101cf22043a6407b822a008c4ba8021009625e421c807b04c6199415782d312e2032647989da80f725bc4ba83890042374466f8ca9192630345808565179a02ec0118b17164e293460c8c7d18b2039c33389430d9225e40938d11009625dc21c866f1a8e098c0e382af1aee00e46b586b70e2e01ec2bc8585123e072c4b8407b9aa60922010c97912ee01ec12589750046049c010887d06c60b8c17283fc804301ec4bc89750046049c4bb824b019211b421c85770236007c010808104c62764180886f181202b41a4867710ad046e4ba807b12f225dc064824b02361e0c4b8846d05022304122832480f70af44b8802312f20b9447984ed10de2e5453b824d12ee0b544ba8979019221f4011812708da0ff403d82c5060a1ccc2e3843d04390b964ba843900a20a2426b41d1890a05cc10c813f03a2346a15ec0c90aee2bd44bb886f004625d45e98acf0ea225e4131812708da10e44b88b95044e09343898733058a0b9402a805116820af2172ca1b1112035a162c97702f601ec57542bd90de15dc3a881cb044e22fc6ad411b883e2722064c0c912f2008c634896e819f0b144ba40c9822a008c4bc8977019225bc09389750712046c5da80cf057a230416d411b804625e44bb80c9023625c216dcdc312e1046e4b7811b12e90af64ba896f00a60884236843912e2295c4378b9513b60934117829a819325bc110812712ea014c23683970712032453d84d307fe17ba064c97501922dcc44484c082df08840298439026e05bc4ee8dda853725d4269829a856325d44b780531aea134c69d429b8fbe101a08ac9710e4234ca058c1150161052e479814a852b15dc59f42818aee072a128c5770fa5039643c897109da18dc2968533044e0392123c4e7081107de6798dd1197903964b888f3197603920f2cbf717f21c1c3ad8711099d073e12d8c2c835725d4139899d07e6075c0d541cb90de1d4456789fc838f25bc11080c909fd045e2ff8116837b033410941999182262c08cc8910f1903fe26485811671039e05d88f681b7015435440898b0634ba011c02312e100b621d89f71591008e07f8b010aca2f3405d848d005a02244bc8023063630344818a4d183232546a98ca910ee25d406d80e709421ce45618d6b0cde351c5ea8b99170e15746ab8a150c6204643a78022823333bc08c864111e61d2c56c87f3099227f208ccbe30b6a327455584db0f92242429d89650cf6145c28f87d91aca2bb42bd84b706a62caa07fc02d011225e4011897711e619044ba80db01ce03fc3a7802281ff098c242837f12b60b541ab8dc311b6230421d83d918220962073c0d712e1036e4b88089005a008c06b84a112e625e44ba80d301ae0dfc13188f30c821d0456c897708da21bc1ab834b1b86236c07387af060e2304264843b0e162a5c60882b70f1217bc14d878e81af2b646e488bf1b85008e011897081a71904479874b037a0d5c6e188db0fd62404482870b12fe132432f857d08d6079460288a10e521cc463d402392ea02244bc802d01b6008c4b7821b02e606f41c289b909421904479874b06ae0d4c6e188db15f2230421d803312fa1d8c4b782bd17ba21c44bf805501fe186c5ac875e80472e1c0118cdd17c225cc5808565179a02ec2468a4d11ee21dc5ea8b990aba1d142aa853d011200b464a86c912ea25bc06d81bd070a12843208d5311e61d2c6548b171ad625e43378d4706ae370c46d8bad118210ec6068dc50332285464e8aab12ba338c4b2867b0a2e147c3ec8d6515da034c67787c904c633cc2bd8c430232297464085bf1925034e3f58bdd10e21c2c4bf402392ea02244bc802d01b606f443e896f070a26e432088f306ae0d4c6e188db118210ec01180d30c822f74264870b12fd034e4b98173006625f406980d7080d008e236889f04c61f1c608878d07fa04b4458802315c106f66e1819d8fd62eaa08dc46d11e61904276886f1b86236c1c489db0f3223045d5843b049a30243fb822f0afd036e044802d12de25e44ba80e701b5045e027861a81cf0e144bb846d11e61904276886f06ae0d2c1a98dc311b6230421d80e713b61e64126822f06160a52073c97708da361c4d1824b0616270206dc02d0c82354c66f8b010aca2f3405d848d149a23dc43b8bd517322e1c2ae87450aaa14f464a86c912ee32a4479896f1ad625e43378d4712ea34446e188db159e2eac48284c90fee247c49f858104922f8406d8d3906aa3034288402d92e20224251802d0aee2cfc4ba80610112128c4b9802d0e8225dc2368aa509da25d44bc826310de0e5c216841507fe))))) (q (q (q (ReplayFast.packedGroup 6 0xca45dc832a81cf008402d817f02fa05cc4b9894d0fee039a078c3051241039e459892081ab25cc0da876280b7045402d4091910e1b0c5ff89050cc2249c4c2405b837600844b8815112ea25e40dd897100b602444b980d50042128c0d3890d1a5213b420a822900aa190425a8acf0809024606a809103760084078897881ab25c402d84a3037600844b78aa500c225cc4868dc880b706ec010816912ea25e40dd80d5012225c401080f112e6243407387c7034e34a402d886f09da0ecc1138853049a04d46048db681e325c43e880e680b725e40dd802112e2069c02d8973121a34a406a8091050e039c16a88dd0f8e034455f8227026a35f456b80f112f60bd45f2405b81aa03440ab80910436084c02d897882af25d44b88aa5037600840ab806112e624346e4415781aa25c42bb81bb004221bc068828712f210b41318abf133603ec6be81b305fd03560dd802112e205444ba897112de2a940dd8021034e01844b9890d12f210144f08dc912de1d04437897111f613b4143837f1aa22a5c2d38a7702ad02460dd802112e205444bc80d50fee06ec0108971034e066c048825d12e502460dd897101aa008418381cd03361fdc0d3821b0122158c04b87c712ea098c1c4842d18b61e2c44483ab047630443b1425d8122158a0e6c96f03361fdc4378d36834f23ec3b487be833725d406a81bb004225c447d828706fe13e402a81cd060e066c0d38972839b1d3c4b741a78fee21bc27688b315e219044bf8cc2833725d41c280d1050e128c216897104360e440cd82010366097416f83af04162d5415b8b7905f60be409881cd034d0c1e0738970860b28fc49242ff92e223ec2768d810a921dc428342fd90fe23e20b7c16f08090bbe1318c1085c72dcc52c4227844e25c2064c971091613b4395886f099229fc2a280c904ce049448085310c5e0f442d942a3824a21bc29b8cf505461fc2170c82714410b6e26482ee837725d4128897100c2030a016cacf12f2121443785770cca226456c8751181213246928321037600b20a4c86f12e21cac27681d10d8225dc5418537127a1dbc3b384e315b627740a482fd09aa0b6a128c971091613b439589730d8221bc13386410a62094426e85b3128e252c25642db8f721b72166c63b0bd10836567872f12e61b0443785770e822b643328887041a22643a88dc90992225460484b3058b18945ff86ff158a1bd2061c86f0e5613b432088f30f1e0acc0cf858101850b06320872705661a744bf42bd8d82156c6d542b390de1cac2768dc303a21322151c767103a205a09dc9791aa619bc4b2813a85371b0449d861318650a6653b80c38b6e030c204429392e6152c37e8a2085032cd4202409592e21cac276886f03a214dc2718094840b33bc19b84c481ab081443c80d50a6e25c4395846b09c602564b8886d09da23cc04a426792e213b43c78cf8840b25e44bb8205093e07b2128c9730a621bf413342278c821c4a102c971040a25dc25081ed12f108162eb8dc283a314ac15141cb92e621bc56c866511321d046e489ed123618946cb41c98cba23620e3c77d088a13a20d5c337183505c62ed870e82df197c329852482af055c4b8416982a225c20abc21d0c2e18ca06ac02112e2039c4b880d512e600845a281519166370a09ac7330e4207fa06ac0d50952008409a88b312e213b443780e70766370c57882e11196232453f89790eca13c4629868712fe197a09ac97100422434276886f11660ecc57888cb14fe2b3c20284f10b021a1c59e40e7936e25da06ac0d50942117c6d8897881cb0a1c55340d592e2008448680e501aa25bc5528dc881cb127c1a640d592e22eb443788fb09da07fc399863311960eca03dc973043205cc09a40438ad20d8c1ad403b872e283a011c97304321d8a010c975008601ec139802312f210e4093802104c61ed41bf82e509f6340c5f7899d14460ff415f80d5093612540eb8b7707e61e0c09b812f02a200ec0b8829281ab25d409387b505ca098c139837f133a2e2c27d829919d100ee4ba837f04c6049c17284fb0f6a288c1fe8b7707e604bc139899d03ae06ac02381a708ea00ea069c97504c62e9415b402180f6008c4bc8021024e32b4073407b8086008401189790fd631a461c896e808f08140e44043804625d4021804b004225e421c804704c6132c169897100e713b44e84047808e0a540104047804625e409380e712de008c4ba8043009625e4010843904c60e2415780390a862d3a021c9790046049c4ba804300f6055c4e2897101aa039c0b4873d004625e4093804301aa039c03d815712ea0dfc131897109da008447981f502b2056c43c843900e6049c02380e680e7034c2b983650f6613cc28089d50bbe2a6c072805508120a0c51888c10e66132c21e8a230b8a0b345af845b112e2a8c0398a5282d30dfc131812712e63624501839b07c103563a78023008625e409380e680f7008c4bc8043004201ec01480d481cf25d44b78d43116d03564ba8971042a13b4479872103ea187418d897112ea10e44b78053070a08840b7829b1399034e3f984c913f901ee03d802312ea010c010897912e2034c03d82510041034e4c9804701aa128c3fa80d312e50356172897506fe264c131897109da23cc0fa84390d4208644b987f3044e03542b9898d01ca14043998283183d) (q (ReplayFast.packedGroup 6 0x25c2058c8bf117a153c140408180b625e44bb808101a202c44ba838501aa0084073c8f30c82039a06ac39704e6128c20f8aa702c20352073c4ed0e560acc393869112fd035613984a3028e057c02140b1822a020402d87c112ed0206011874f12dd011e10d81830101008e0118047004224f429b897900b6039c4ba837f00b609cc4bc826301620344077805b12f202c44d1897506fe25d44b88979008e00843608263004624f43f5882f0bd6293c45e80d481df25cc0408485012e086c02789cb0c36042c07a81730389039e3f5886912ea2e9407780e70fd624f441789ff01fd039e4b980970fa2272c408833f068a039a077c0230fd621a444c896e81cf25cc04b821b18b612144ba817318ea1d8c138804911320b8a06ac6c10e5624f429b88691a5207044d584e10d8a25ac314885f0646257c40840b192e2011c01080230b7a25ba034c2631a3e159c0348406812b016c3c98848808f011c08a4081870625cc04b821b18b63532023c023012a25d40238979010225cc57c809704360bb41748c5b1701025631d809112e601844ba40918fd62ea4417893d00410206011804712f20204131805b04fa128c3f5893d0d82293c1cb87b5049e263c6878ad681032ea401040478046011c0108ba912e601844ba404792de25d4011806112e6039c4b84023804625d201dc01f003625e409b8b88804725e44bb80230fa225cc01d8bad12e100ee02380b112e2337c654805b108230344bc897700461f44580856518d212345f689430d922f5c5ba8c19010219bc6a380471ad600ec58b8d530e56190404880470c821cac02d80230102025445e88bf1a5213b447982b30e4e1a4425a409592f2268c4bb838905aa227c3c18245080e09cc320824b04c61f1c2368d87025e262c08c83c0812334441248d39160a0e1c6e0809511820242058c11500410246233882881030454023c023071225e4131897700b609ec21682750f8e2b5c3c68bef133630445c08a23177604a44e085c7011a02044f6847f08ea011c0ff849303ae02c4153403b8076024401088b31a2d024601d809112e225e44bb80230fa2016c139897313460e2416a889f04c619040ce824b0f06091420387c708da04bc6c381990781024606b8970807725e44bb802300b609d4216827b0712098c3c6899b04522fbc51182bf01f603bc079842b040227b423a8b9c804725d401d802312de2b8c010857501aa008c4b78ae3004200ec0f388b30caa15d436684770e36024206ac97300c2061201dc97912ee25bc011803b06fe016c13982d506c62b8c01082631abe07cc0f780d5004625bc2ba8ba712e1035606a8c11087609bc4b8403b80b609cc16a8363199d008e4ba8979027e19bc0108d4716021594011848d17ae2c544b78ac3070e203447b8c0d183214f45cc816719be25dc6a9819f1a2200ec688897904c619bc6a3896f12ee337c6a98ca9192a1b240d38d6b049234e40168b04807725cc0cd806111d200ec6b584be834f25e41318397085a0184106419f92e225dc4b7805b12f204fc0cf802115b20aca0cfc2730f6a107c1cb842d094610640af8b0e827f04544ba813f00c225ca0cdcc2f17f505ae251897904f6098c216887b161d04fe08a897100b6008c4ba8275027e25e4131890d11da19044b785770e8222cc59a8643004e2404482882f14320e4c2f2892d12660e2c4c2868b1aa21ca42f184310dc210fa09fc97912ea25bc08a805b12ee0d8c4d2837f04e60b5413188b3085a09ec2518d51161e104c1d6815f02f204a44b88961004e30443a9882e807732a469c402392e200ec0108023058100ee08a802392e2190401d8979085e016c4ba826304ea2fbc681802312de066c486813f12de1d0448688ed116619042bb8a2d0e92238c59a869d0d1224043e180270bca24b449983930a26261436f8729087d04fe4bc813f081e23b4459805b0c862cd4013899914322b240b589b4827f05644bc805b028e25d2011c973090a04fc10c888507ae103c2418973027e12140b98ac10702008c10583ec80770084395805b12ee25e401d81310c0106764598b350535066e4bc8d0d00b506164598c8d11d621bc0e4865b1b45039e39585370aee32bc27082bc812b13b4479819e80b725d402d809501cd060e0de896e82af023432241519822029c12c40c989da1cac4798641033d030e0ce85e880b7016c07380c312e1016e02d817d02a225c4276886f01ce1cac0e888f30c66185414c8581019105464bb815103360e245f3886f00b6273c0c18185144e2dcc0ab81a683370944073404d809a27b20a8c06112f2098c1cb842d02a225bc10680e682af15dc0ab4135851604d4444416999de0cdc119415182a225dc0cd8168834f084c5a0419b81ce016c0c289cf094621bc3a7896f12f20e14068887d12e2099c5138ad709da1cac298804f0be6180a0b4c25101cd055e02d89cf0426039c04b804f021629d42f385ba82a325dc4bc886f01ce25c427688f30e5618cc30a8a77043a25bc3e88250826b027c67e40e792ea008402d817f01ce05f464c40e792f2008408a805b02f205ec073897717ce2e0208ac8b31a2d039e4bb80e70042016c0b9817902f622244b7857710de05fc4758da717a604542168978822b04541bf8664822b25bc4b98741056e304415680550a8e071c21e86230b8e) (ReplayFast.packedGroup 6 0x1d3c4b74033866e039a010c02312f200cc6938023006600844bc817d03d9008601080290e9e25ba010c0230896034c014896f0066059c010802d92f225d4131802d0395059e459897111da1e9a069c0230066016c4bc84a112ea08fc06983b1161d034e01184a1006612044bc403392ee1fac0198029187225ba040c02305d625e423c805b04fa0e643f58ccd01a625d40538d410acd00ce014897712de1fcc0198021010205260d0861e810325d4011897908f20bac0a48a8d12ee00cc0108537127a1fac014896f10d220441b48845010225c2019c02912de25dc0198577167100ce4bb8029006605b44b7403380b6059c13e802312f20ea423c82eb12ea10b4131837f0065059e4b8864102cd02063958081048d05b62bb8869083505ae684855482cf22cc6264149805215dc4b741459aca174a09fcd6b0ac104f66b5867a826f35ac237412992a2242208cc6c91211045e664895281df25444a940e792a22552070c815178d036e23888c91b71033610f816d01b502462bf897480cf125c033400991360022045c9710c822cf427086970d0619e40988caa80c725c42c080908053008c014897900c605f40f640758bae370a033c2250289018e014802312f2016c223844f089611444ba823f094203844b987d101ce25cc10d87d100b601d404580cd0ad6019c29c806281cf039c45f88bd1a5221bc06f40e792ea016c0118447089611344bc80e70932159c4b883891ace19140248263055d038601184a101de038445e88bf1a5221bc06f40e192e2008c24f86410942038407787f70d82039c395802900b625e458d8937126228643d38c3f11ea145409884c281df25e4073805b0046111c4ba844b089a12644b8849f089e00a4592838904c6171c6728049055e10ec39340e792e2008c24f88b311da1e9a03ac973043606fc09e8b7300e90386011849f004222cc4b886411899034648285d0812b183c669409189c21a4459e406590de037a014c023012a117c4bc802101220194014897702fa1f9c49e8db117ba03fc5be4095812225e402d8975071225dc49c88690fd616a43b989710c8223b415d8a6b196a185c3088c35143e1ca445988d90c862d1c3fc80550ef62c642ce8b3c812300a40488149004102464bc802312ea1e1402d8263012223041d480948123016c0118975071225dc49c87eb12e2190447680e101a2104c4bb886912ea25e41318389004611e402d8091157636742168275164601a458c40d180b6008c4ba838912f225c432088ed0f0a17fc0688011170222cc46c40d192ea25e413184790ada22cc06840e192ea25e4131847905d609cc45980d1984200ca032c02312ee21a403287e301a225dc03287e312ee008c24f84a113fe2aec5bd8b6310362312068c02112e219044b8872b12ee14dc5bd881b10221b6c300406592ee016c01184a112f211e44ba878501a20e6422f8d8712e201944f285ff025a0f2422789ff12ea098c1c48aaf01fe0382032c0d10042008c4bc805b02fa25c439586410732117c24b847900ca04c430040e1809203566b382ae80cb361c4ba826307120f241f383e507c61e540468323067601940358b9d035d03464bc802312ea1e1424f805b04c60344460809481a3008c24f84a1012225c204ac3b112b217fc3c6897108761c92048c97900b61904011847912ee27fc38f8a3d0b022d744bc897504c60e2421d83df006620c44f28aaf00921812019c97910623612014c02912e6086c4bc809718b6008c0c3847b038a016c0e9897515f21e141c48567022e15b2014c97710d21f8c4b98023030e00a4611897908f6074c0e1802100b624e445987730b5225c45358cb50c2e102400184071b3a3132014c97712e2190404a4023804600a467080328053008c0148021012203444bb87e7172600cc45d86d30daa24e44bb8825103e20ac27785890ed903460148021012225dc49c802300661f9c5e089730ee625e402d88b30caa22ec426848902fe070c4b88d710e4223b465c840912ea268c210838518422702048c02900420d344ba809112e605ac02d40918052008401980230fee2b1a033c96f12e6022c37280670ad500a60198023005225dc3f38bc317622ba44bb893d0a6e1f9c4348bbf10322172014c971004600cc67080330122016c014897912ea0e1406a80e6812300cc4b7898912e1020636086fb0a09010e56b8146806725d4021802100660452021c023008602043f389ff157603fc15140338046010c040853912de1f9c4bc805b04ea18ec6ce809112e6086c0b980d10c7602444b98979085a016c13a80230a7225bc3f3893d09122ce41c48579006623c4067839716b1034601089390912070c0ba83890f29010e4ba808101de008449c80230fce242c45989730252046410d838501a2230c02d827309461e1c10080e11846010c43489710e661dcc4768d3e823304644b841298102008c656896e823323b432088d8812b25c4395893d0fce21e426a85a1012a16e207ac93d0d821192077c975004602044bc80ef12e224f429b87e710f223cc27680f512e203441c2805b01aa039a07ac83506d22942077c081004632b44b7408180460204077802112e219043fb872f0a8a2eac5ff8a19145625142d540ef8102008c4b8864111661fdc17e854517fe286444185ab0c5e24b449440818102))) (q (ReplayFast.packedGroup 6 0x2450087f705ba25c43208a3b126e124439585770b62218c04a8040811706bc46088bd117e039c0688a8908e224dc3958b4b1a520b6c06f88510726022c27085ad187e1be447340e7801625d403a897905ae039c51381b3843601bc16b809716660ff203ac7f712de06bc45e88bf00e906be6e18970831301844ba4181965e079a0b3c49f18ae060456b414592e22e1c3d4408991e606d40e68976804b33bc66e89770466241c0fb86a48017002c01289770fd6022209fc48501ad04de41385ec821f050423940f792de086c1c4856f071d002e01289770fd6002c07b802512ee1fac00588651132224c4b740f7998e150c61c838b12de1fbc087810d12f212143c189710187370c39388c107bd002e012897712e6002c36080c280cb06f44b7400b92e61c045f0806519de3034012897710ca344401a80f70fd604542a18ba1187225e41c58b17073211e433787a502ce2dd460c897504c625c40d08dc30e4e319c654891907be06240d9845f12e6354c6a38c930e022f84005866715de33743e588ff12ca25e453080f917462bb40a281370a2e04fc6b18a5b16e233cc65e8c97121e08ba0c4c9730d82188c37d86e30de2087c04c8d1d0bb103e666e8d2114c233744bb8233120e30ac13540f792e60194012897710ca127c49e87eb187225e44b7897511561e141f589710c7223cc146824d064e06ba032c02512ee1f8c0328ba1104a2eac092406592f200944bb89750fc6019407b806112e901965d08c3907160e64032847b187636446d9864508761c9c4b840f7804a25dc4b980f716fd027e4b884eb0d6227e404f40f792e225cc4a686c112ee1f8c49e883510ca22f44688a09036a29445b289e309ca193430640a798da0542012c02519c2029c07b406592e603444a686c10fee1cbc2eb80650b4a28642cd87a71256220c47286470dfe1cd43aa86ab0d0219f446b40f7804a1fdc4b88bab1b85035e5ac8644814f00945a180a7112625ba053c0250fee25cc4b886c1129a23cc32080a71a4e25e2053cb8f0dae1b6436d8a210ce2154427282da813f07444b84075911a09e2026cd2900c900b607c899e804b25d4012802d12f21f444b780d712e100b64ba8061004b25d44b9874312f200b4337826312e61b046a380250712324c01a870117c230346a9804d013e2c5c3d2816716ea306403a800b0cce2bbc19b8cef1a2206846338ca916d2298407788ff00522e8c0b48d210186337a03ac04d00ea25c204fc189172e25cc3a086c113da0264437872f0aee2b642478709110e1d446e48895099212cc3048bff0dfe0a7a026c025071202dc02681bb004a027c5cb8188813f0e5c131842d0b8a0dd41c480b707aa27b40ab81d3071a024c07b80cb07c62d0404f8201040e029c50541bb831625cc3608b9712e21904479819f18a6249445f8027034e13b4395897f09ba1bf4335867f0de9062e1cb8263085a17141ba8389016e055c0e9838d021e01241f18109042e029c51b418992e61d0456c848f1b92172c377413599e62bb45b8813a814f129c54e81ba809b10b45f3839705b211e44d8849f014e1914065818a805b00941c489730c26045436088b31276369c6cc8979085a314c1c689ed0656024c199832f005a30cc206804d03a62c8c55787470092105420b813513d207fc1678a0a805b25e42168389016e127c45583a9014e2abc0658188804b30344b9896f12f200b430981150d8222cc0c3893b004a2b64619402d992600d44b9870117c2002c3338b1502ce1e945ba8c1915de25bc19b8cef1a22351c337818719be1f2c47f802d1aa607cc4b789730d82098c3a0842d072e21bc397857715b2123c33287091b922f4c44388950992194416241f380522e8c0b48d210342319a0c6c86f172900b64b9896f030e11e4016802588ba0e6423c82d904c6127c455842d17ce1164591818b031a279c09a80c1074200945b3404d91822eec629804d165d055e4bc83970712098c2168b2302ae27b20f7c36f146d079e56b81f883a725e4216879083a313ac69e41cd90ca2d5a0e5c72b19cd072621682631335071e4b98741095d070e49e85350a4e12c20e0c89312dd06fe62a8c6c837b2fc428d89b283770b2c08941b593f625c20d9c3eb0c7231120d7cad718ad069e437826683431e945cc8971170e21dc6368cfa833f25c4276872b1b8d06764b780b7169d066e60d883712ad06664f58462830f1fac68941859a5220ca03fc37300fe0cd464f8309124904f609e86e8830730bc0a8417797b21bda0b6cbdb0ded059e34c8bda82a334245e28ccb0a2104f66ea8dd117bd04a65f189730e721f52069c23301a5039e10d8182804723fc01140d391fe2e8c014408f8fc2353a040c3a705e2170202dc0e7189204a2014caed12ce04f40a28736804708cc4b28ba3027a2bb40a2850a804325e4011802112e6016c230802912de25dc3f5808110d22262040c02912de02042bb888d02cd020602d808112ed016e069817702da008c2278979004225cc23d8975011e25e40698023005225bc250897504c615dc226844f004225cc23d805b0bae1a3c56c886f159e1d446378dc90b1e349421d815082ef008c4bb816d005225bc2508577167105d64ba8429057e0ada0b6c02312f2264c4bc802912de008c010897302ee07b414a897682cf228c4bb40d38052) (q (ReplayFast.packedGroup 6 0x21ca0b5c977048629220a4c4f503f101c65118070828b0fec1fc862680af25344bc8b9713da015c543412592f210bc1d68b08822f05e46474111979a36fc05d87a5149a2e644b88b8710ee31b40b540f9872e25e207bc7d511ee1c045e680ba817302e45e740f5849a2c72077c21f0e76080202cc97512e203bc16c897708a6112417982f105d60084004820902fa01644bc82631226246c5cb80f7085a2b5c591864510ca150c6978c65019616542c9856d082604b407a40f78c8224646e040f598f22b6a077cb9712f205f4077849f0752292a077c6411232370202cc0590412008202cc021001201f44bc894d04c6246c5cb80ef08ae0162077cd1502fa117c0d4405985b211244bb8b6d00b22e944f840e7822e2ac407740df9732051206bc583167d00960b4802481a71f2c069402594c233bc0124009801225c2064c2170455027e0aa8c16806b1d0434f4009801200d4251864111e6027c21d88da813f00d400484a10946027c064897303f625e44ba826311820dfc32088f3127a1b0407a835306ae1fac46d8c11149e348c1ef40d192de26cc046821704fd032604f8009006a128c32088f312ea25e4131848501ce07ec45f848509461904479874b06fe098c062835306ae236c061843b07ce1d1c54080f6813f00244bb836705aa13b44378afe812b32fc047c08f19d632f2045c37f12f2098c242806f1b1630f406b408995b21dda040c8f312e101a6365897680cb1a7c46681b6804734e401140639466260c023c97908520f8c313404595b21322011c7cb004500d601a80c912e100d600489791326011c360803512e223cc0da870112f200244ba837f17322e1c25c8b8517b602245f0871d00c62e445d4893d04d632242f487eb10ca17ac6778d47172e252c46088bd01be30345f68c1901a23374045896f162e31b40d0806912e2011c03186c10bd222f4045897501122e443f585eb19122e5c4a588c101a2037c432893d11e625e4131800906fe190406287fb153e074c0a0804500ca0b2404a8783049a02040658a35131e285a034cc670e4e030c4748ca908760fa41f387cb142a2f2464b82330a76027c6218cf3197a2984649827300d23182045caa501150346479897904c600241bf8641018a283457d88cf05aa1c9c061840b12020fa4068896f012201ca031c03512e22e1c25c8b8517b6022438e8be1008e1b04479870112ea25e4131800906fe05b432080c512ee337c1b38a0d15f6233c16a83371b8604543a587270816324c65488c1117e351c06f8901120a143452f8c0d18322bbc0318975001225dc06288cf0112011c360894d0526069a031ccef0f96034458b81a118ce348453081690a76027c1028cbd17fa0aa40cf81cb149e1cac031828f06bd034624586c10e822a9454580270d8a21842a686ff158a1bca044c04712f225d44b8800902220224092897712de2be403087eb127a20bc45e88c10d8224944bc8a4f172200241bf80350c821b9c3758b5901f20344522896f037209da07cc97904c600241bf864101f21af40458657081a10ec45a84fa81f325bc50882771b1610ec0dc404792f225d44b8800912e6121447980f9022225dc49e80470fd60bac0a4404792ea25e44b98009022203e4092804682932a3452089f516c904964bb893d12e223cc3f58aa510ca17ac0e18b6500c20da46e1852f099104461558afa81f325cc044c97500120aac57d8088808f25cc131804712dd039e5ac88591182360a044c97112ee24f4044409f9aa625e46a3866f013d037e39d8b21130d027e57685c8812b027c66a408192ee24f436086fd148209845438a2080cf0dac13e800a808715a4651403f850e2ad2005c4a3131e2372004c0090016223c566400992e223cc0218975001225e4033847912e2002c04a837312ee19043f5803f073202041c4897904c60dcc4bb837106f202dc43588db08760f7c2e283e707c6044451b8cb315a626cc02488b0812b0254479897081a3233445f88bd0c821d0435e808b152613f433686a2812b025401f80750f4d0256005800912ee0b6412582548087010c3f58c3912dd022e35e86c480872b34005403f807e1fac4bc8975001609d4004849f0116010c068897512f2002400582750116059c04a40d18f0a30e44b74095801625e40048975007e127c13a808b008610440a4806112e5022e1788241128100fe0058979001225d44bb823f093e010c17383028013002c56687eb1756002c004808b12de25d401f8acd0fd624f44bc8389016e20bc4918a2b12e605fc3d38b97012e1fbc3e881c50ade17e43c984ee807f002c4ba808b001225bc030803f12e625dc36082cc80ff1f2c69088ff04660252022c2750c8225bc1c4897900c20e5c13189730d82293c3fd804503a62c8c0a083e700ca1e5201fc275083e092c01f897900c2055c1cb842d12e62e5c36087bd00fe1e0c239862d048a0284203402581f2065c012408b81161fac61c40b191fe02565d1804081172b34005404192f2354c337802880131fdc00489770bd6010445e80ff1a521b1c3d886631046322203ac0ff10d21c22020c7f7024a209450c4009801225cc2e688bd117e0132004c00b04961fdc4b8864103120024005897512f2062403a817f0d821b1c02088c1099210340d940418fee04944128a1880130b7404589710162) (ReplayFast.packedGroup 6 0x240c4eb8c9500da34e408c88ff01ba25d402e806117c21fac06f8b1710d2226206ec0a718220e2c5d040a79a8e354c6438bdf0466109c5d180950269015e5cb897912ea098c02e8003085a04946c9896f00ae103c6b080dd12ee029c24740dd92f2000c6c9896f00ba1fac61c405792f2000c6c9896f00ba03bc5cb897501ba25e4131812502b210b40018021072e17145f389c70f02015c0b28a6c81df25dc3f58c3881bb088c0a1843280af2e5c4bc897504c60494001837d065e13e402b8b028167121c16381da814f0e2c6b48a1b152230440568a78813f25d41318b17162a0e2411480f313d901b65e6897500be319c58a8bdf07123042034c0b70301017e0768b9910ee029a001c03500d200840048209013e017401a8979129a25d41318a2d172e10b413a828b050a01841cb8d61153e074c0a083e701260ff4036809b12ee1fac416818710ca329c2c8896f00be33c43ac80ef0ade1914001804912e227a4080845b0132281c327876f02e1024e4bc8975172e25341cb81d307ce358401080090412017401a8263145a01dc0598ca7034a0eec069896f071215bc04940d39132061c1bb8a84816700840048077041230243f58b3112ee25bc4b8809b026200d45168aa50326009a049c96f00ee024c05988470646012407e409f806a25d40bd8179111201a66e1897080bb017401a87a711e625c202ec4a3129a2e5c4ba837f12f210b41cb8d61050e098c231874705aa25dc01a8dcb127a11c455f8a9f034e3044322802108320ee4104805d1a3100d601a806912ea23045cb897907d20f740528021001204bc10488bd117e34a404f88bf117a00d4694802101062cfc4bb409f834611b459f8976806b25e4034897511822e5c01a88b307d2098c418843b004204bc488891701a60214041809f0ed609344b883c70c8223d446d409f804225e44ba8b97129a098c460806907d20f7409980d3013e2a341bf832309f60264516840d0992212c0c7409f92ea25e403488c1172e22cc1f483dd02660084069807714620dfc13180a5014620c421b84290412244448b809f0192037423481211a5a186c407804f049a13ec255409f92f225d413188c1172e01a46838085106210ec1f48c83117a245c516896f0e82027c55484c881bb25e41f4812f004203d41e240d3804225e44ba826311822e5c034800907d20f7409980a5014620c421b8429025e0824488891700b2211c0d1817b01a60084004806912ea23045cb897907d20f74052812f0412068c2368977129a0dfc1318133145a2a3419184fb013210343f684c881a711b44bb8975146211a41bf820904c6034c1048975081a1ddc4b780c9009e048415a40d387fa28d4126808910f21c8c4b780c91a59017602e8d3480d3034c4bb80691222245c02c808881a701a40698917004200240418209022e25d443788991462104402240d3804200241048083022e01a44bc87dd01a60084034840d0992278448b8a990b5e1fcc567886f05aa2bfc4b840d387fa10444b88b35099101a60108009041200d40cf891712f225344ba8263172e25bc1c4806913da020c3e38117011a034c5188baa81a7101c4ba838904c6048a034c97512ee034c03a82890506288c010800912ea25340cf896f0ade0e245cb897904c6034c02f8407009202cc05b87ef12ee01d4518812d01ba042410b8225020e026408180031222245c4608069010a28bc41f833d0686211420486230c9e05c43ac846910860662034c94d12de25d45cb897904c6034c0a4896f129a00840cf856f016e25d45cb897904c6034c02f840700920e2408387ef061e00d401080090412211c081800312ee244448b88c112f225344ba8263172e21e40348171132e10ec26c4149913a0d4403a897681bb25bc4bc894d12ea098c5cb889d06a201d202fc96f016e0e24004820900fa017c5f8808d01ba0522069c021129a25e40cf8cdd006a22cc6a380591aa62e5c4ba896f071200241048263029a25d4131896f016e034458b856f033a1e940048bcd07121fbc5f089d71b7e2e640b680bb0cde32a40bc817b03d630344818c19192a034c608843b0e4e25c20a6c123080e01f40468d35108d05260278323144601ac4234123982210ec393897081a725bc1c48cef080e321c5ef8bf1011a319c0278ae51a72344406940d192ea25bc1c484cd1366101a01ac19f118225e44a6897504c600845cb842d1ac2074c0048209006a25bc1c480b7071a0344010803512de02dc5cb894d041225d448b828705160a14511818912ee219420a84170291034615b8c110246101c03e89b3011a034410b8323029a053c24980fd14da211c0f48418831300844b7818b12f100d64ba8917006a35cc2c58587099100d65cb8021001208244ba88c103a625e42168917117e22f454581a911aa234c4a6897511822e5c54f8141033e245c02a8189009600d20c4c021001208244ba88c103a635844bc8263080e2abc03e8189018a02f4060854312ee045c5a0418991aa234c4ba88c1153e05040e98d6103122eaa0d4cabf09f22edc59f828b0692288c4bb8a850776026a0c4c021041225e44ba82630946263c101869f024a06220d3c09d005613ea0d0c0b7179d067e4bc897504c6067c4608b9703a6118c21d872712e1067e1f38978831325d41318315157d05b605d8a4d185e)))) (q (q (ReplayFast.packedGroup 6 0xc64b888f30c82236c019868912f225dc05a846d0042020c01884ed09e219cc098821105ca288a019c067170e12e44b880b5179a02ec5c28a4d173223cc32088db087625e465487a710ee337c4bb874b022222fc6068171183200cc010897111e61e9c45f86410e96236c4808905087623044bb84ed009a2a945458045004e218402f81290115017e4b980030e8203e432f854d038e1bcc34083d30ce60fd418e8984809b25c447987a712ee008405a8031010600dc32088db087623044bc846d12de0e14047897300da01340bd8a231462013c26b404d92e625c447987a712ee008427680c506ce082445f86410e96236c21d8979016a020c04d813109e21ab434286810d0e01344d1802f13b621bc694897f06a202440b78064809b25dc010808306ce1a32019cd11006625c447987a7117e2a946e4403392de2c5c636805f1a72285401985b500da0614276886f009a0e24604818f01222752019c115197e00ca047c20902e625f42128520806f082408b4031804225dc16f816a805f082401b861b006200bc0c440339a8e337c4bb808f0065044645e88bf164200ea058c371067100ee010820912e204440b9803b0fae10ec52188c10012064c088802112f202c44ba813f033225dc04d81310c0d06664ba8bf30716098c1558c10827f00844bc8c7f00fa04fa0c9c111007625e44b8848507ce030a088c971175a25ca01dc0b112e223cc3258975050e00844bc806106fe2afc4b9803900aa000c366864900761c6439d8a0d14e225dc3f588650f562e6c46985230d4632143348d8d14d500ee010821500760442058c0b112e225d45d6806112e5063e6048d7b004102c60c78b06806700cc0d580b0831f25c432588011b821f5c63b891d1bba1a5c2204069841201a2092c7eb00120492075c0bd002a22b2074c01301d1028607580a0817f0b5405f40ef8e8203ba02bc00900ad01c63c0807082cb006c0b2418b841206820c4c209170501b6036802081a7125406940c98412032208bc009022d04ae0bc812a830f000c614418182f62cc2047c08f12e9025604a8974825300246da40f781ee04a20bec009179a2f620b8ca4d120607720b6cad90fe610120b4cb8700bd059e56b8c068013002401040b580120082053c0b51b79019e05385d700ce370c4b840cf819e059600c801d0f29055e4b780b70ade0e245b7414f8c8225c2033c97902fa127c03381ed12ed035e47984c680cf029c0be849f00ce25bc010845f0b860bc406b8166829b00246da878280cf029c049405180a205344b986cd00ce15dc4b74067829a25cc028817f180e055c028817f180e25e4033805102fe301c2018417072e16441048201044a085c0a7884b12e223cc263824d137e0d8400541578cbe000456b8077114d053e0a68973014e01440bf8c0704a6213c4258971029e05344b980a700a205fc603815f02c20824004856901360efc5d48a48829f25dc45c858b0eea019c4b7414d80c225d2028c051029a25ca028c00300a105362c185770381039e457855881c7093440488fc81b325c45c3805f0aee2c5a03dc427000a16942dc405994c2039a028c0a7109e248445f88bd1a5100e64ba842d05dd00d601a803b12e201644ba802104121fac4bb8083100200d401c84350ffe20ec6048be7013635ec236811715aa1e040bf817302f6288c4b98889081a032c0288b9f0102000c3e6840713be12ec31084210efa1e7201cc7eb12ee1324236840d034a2f9c5114035806a20043ff87eb12ee0084041820912ea0164604803900f6132445f846d081a25e40d281a31af6045c56a843904c605ec5118b8d048603646ae859f12e2101c272804b0f3a0b4c157838b071236844b7407b9a8a1e9a01cc02100da01ea01ac0590fd60084604897905ca00d201bc0370072038a01ac20912ee05ac01a414b80ee229a092c12503e224a20a4c847034611c40bf8924824305f4090414390ee25c2090c17f02e60484078413592de04340ce412582fe05cc3d58121800625ca088c99112ed03e600180f88203082430c40f98cbe249207ac96d060103ce254863d03f1039e5e680e681df223427b85530bb903a60068015181d039e65e813d012903760ea817112e5034e1b684a4814f264c4bc40a5979a2e645c384b912e221dc4398bd9149a30640888c0d0e7a2c5a050c97501d2043459b409f92ea116c1fb840681271fac61c406d801208240418319000604bc236809b015601740bf806d1182189c21d872712e101b6490814b12e1008e6548dbf01761e9452689031832325402f802280bb029405081a280b30024010400380062eb44b840359446026a001c003006a370c4b840579446269c1fe4003804200240368083041225d408b8be70f02000c0658b411446024a001c94d19de32a44ba806d066e30340108009179a015c5ec8b9712f2000c04f87a5149a30644b88b8700be28544818c9501ce037466f8d3902d201746888ba30abe0e5c0e983e700c22f8406f8d6100b2055c053896f077a2434552802701a5037602e800312f225344ba8263172e1fac06e8975085a30441c58ba081bb055c61c896e80db00840048bcd00ae2e645ec897912ea10b402e8c0d000634444a68263195201646778b9712ee33745d480f91a8e35840e9806107ce2f844b88b8710ee12e40b688731832) (q (ReplayFast.packedGroup 6 0xdac0058c0680bf00844b9805f0d9e00dc4328b3f1a52168c3b382310f45017e012897300062eac08c4007804202142518007007636b2003c037004a25cc001816b000d016e0108a2302960ff2003c021006e01fc0428971094602dc1048973000e05fc36786d101e60e0c0a5886500a2019c43a8001080a017c552898d049a02bc02a8975140e2fc46d440078042021401b802500a2001c4504043804225cc10f874117d208f412d80d0800f008401b807f010a128c04d8975050e057c4b98003004a016c49789350236230405b808d016a010c2d5800700420a1c10784a309f60dec09b89790282098c54f847f00c5010e01080b500fe0214251803712e225cc001802500b624bc49a811b1182026c2548975050e02340048bcd173205dc6498bd9170e12e45c28b750a1a00ec6068c1915de057c0218cdd17c2275c6548c7d0a5201344328d47016e050c67784fb06f601a4010828700a2083c0128861112a173c4c2868b0d461aa44bc80070876050426b826300c603ec09c4069962e037c636808f021233cc29d80c70d621ab41358c97188601a42ab88a519b6109c3c7875a818f021404d84a912ea0a1c1c280c7006e25cc00188d30235031e351805509f225e205ac07f010a128c01b897112e6000c08d88c1013612a44ba8287011a1acc4b98003050e046c4bc842d09ae234c5e5408d80420e1401d80b712e6087c3a08be905d208f42b78103020a012404684068137008401b808500fe25c401d84a312e6285c4ba80030236230451a824d0319026601d8c0d00122f3406c8b3e810b00dc0108b3f0b462b3c0128abb12e200944b9800302f623cc0fa865e80ff0044007800d12f22e02034cd4712c604ea033c02102fe1b340b34037804208244bb80370062128c004886f004a019c429806902fe01fc04d85a5191501fe479897080d3168c0104067804a00dc4b98003006204642518baa806f25dc3e380370062019c444897480cf019c4bb87dd12f1019e4bb87c7006e00c44bc8b80806f008401889770076005c0bc8068804f0084009801702f2059a002c03b181a00245e6897301da319c06c8b1701de0012012c9710042009406080bd016e25bc3f5803112ee2a946278974804b00dc01287eb031d009601087eb12ee020c0188209004e00944ba802112e6189436787eb12ee11b460483310ade020c018820900060e240c1804f0196040c20386f503c6309a013c027081a060c4ba403792e625bc3a087ff1002277401b8aa512ea00843f5897700622f9c4b9800310021ffc32f800908da020c10480270c4a1bd40ef897909920e5c304813101361cb457080cb1445009601087eb12ee002423687ff100227740418031041225cc00181df015205fc0128a21004e026431286f5043e284c4ba8389016a060a01bcaa500cd0096010840d041201fc010802512e6000c0c3805b08e210340b1815d001208244328037010a25cc001818702ba04644608163030a25d451a824d14ae1f12042ca23018e052c02b83fd010a04b44dd87591a5200940c389730006137c45080dd05c1031e0ae8163030901fe4bb80310106060c4ba402592e6000c0c38025006e337202fca3512e900964b98003030e016c2388119118203c44bc803712ee24d44328971154a139447980d713aa29dc1268805045e340401288d3004225bc063897500be33c4210813513662fc4535821f1795017e4ba8cf1085a098c22d809f01f2007420087ce804b324c01d8c0d17c22c5c6df80f70cce00245e680bb12f208bc4b781551a8e10344b9865712ea32a448281e50eae3064577802518ce275c5c3805e804b008467787cb12f219bc6a982091a422984012807f0a7634440148a351886288c679814b197a015c03e86a6806f046402d80f103120084206803b010600dc056897908e223044b888d106ea2a944b780b703020ff412187dd15fa10542008417098e1a841e581ef01c506260188807008a035c4b84187830e2a944b8418780421fac018897512ee020c2068209030625ba087c9730006108408782688077160c01d4183822e0762033c90d004d011603380448077019c01d412580ce04920bdc0671735052603381488047019c011407f80ce01fa044c0670111010603380408053019c01440f180ce03c209dc067027505be033818682d7019c5c9416980ce242a0a8c067175104fe033882e827b019c53e411d80ce249208dc0670f550466033892080b7019c492403380b600ca077c5e101dd04561be811d072904465e68c2f02a1042663e8bcd1a120544294802481f307244ba40f5833606ac4bb4059979a060c02c40e1979a352c09e80e0805b118c418802d056d03b60b48970816b25bc0278cd6811f2f340a88058811702dc1f840658ace075c635405f96c203b2026c11918923762025c4390236049c1da40459006202449240358676101a019ccdf12ee0cdc6ec403192ea25c4479864111b600cc3448977016a0084104804d004225c447987a7041222fc320874b0062236c01986950d361a7434488c112f204544bb80b508da020c0bf817312e6000c03686ed0dea00d42068acf099100d65118243008a00d40d18d7903c60f9c570804b00be25dc2368021010608dc07a405f8992356c27284b512de1644110856f0211013604d804592e2190447981310979) (ReplayFast.packedGroup 6 0x1dc518878d056e017c009892f126a245406d800b0f421cd42c64017800a25c400a88f3004225e41cb8975085a083c143801f00362afc1318d610b8a11cc07c804f0ef211fc051805b09f6017c0648a7305a201e200ac8f30c8200944b9801502de25e4460812b07d204cc38288da802b009c46d897908760fa4099839d0c4d004e01283fd14620ba45398239049a2194146400b92e6000c46d843b1202241415683db056e01540a086f504d21aa43be831f0f6d001e4ba8005004a25cc0018013000e11545334007800e25d40058013887225e2005c02112ea04040a581531462073c56f4007800a25cc012897502de25e4460843914cd001601080b7004a00dc4ba80050442014c003800b12f2004c093856f16de042c6a18092802725d44bc89710872095c1578c3100e5001e01b80250026001c4348898800f001c0028975070a09cc08f8978802700844ba800502ae0e24010801d000a088405b82b112f1001e0108005011625d2002c02117c2001c0048973014a32a400a8c7d002600ec6068bcd173205dc5ec8143170e12e44398b750a7a32544b88641006e0094002816912f219bc6a98d4712ea0824479874b002e125424d87a7118222fc03488670222298407080330e4e10ec011802112ea005c00982090106045c00c828900b500660108037000e00144b888f30c821d2c00b87a71182006405b897512e600944bc800b09da27341b3808308da1c9c21d8003005e0d4c43280910f320934022830d0cbe2f441f783128047337402c82630b8a03d429d802901ce0d5c4cd878d0166288c213894f19b500660108975002e09cc1b5800712f2001424d849512e2009401b800b002625cc0b4801900420024104807d021a062c01e82a50542288c4df8a55108e0f8c1f2806b15a10066067843b0e4d005e00389710c8200dc03a8dc0802b00544b8801709da0084649836b000a126c24a897111e6009401b89750016004c320897912e605a40048209000601f4086818b007a0a7415282a11446211c52a81e100d6044c56889eb1086110c4df86b5118219d40988124802f25d46498273000e25e44b88025006e002c067843b0e4d004e4bc8975002608e41748015800e25c4320803700ea3702009c00712e2190401b801312f20e6c4b8897505d20a0c539824d0319004e03a8dc0800b0014479897080170e2c1c28cc6800b00840028209007626f40038025000a056c0058adf0002236445f8979176a0612002c03b000e00dc00a89a90042001c00988c111b610ec4ba8385000a25e405b897312e2098c00b801105060ba451a870b02460adc021823d049a29c42038ca11621005e01088c10016001401b80b7002e25d44bc8289009e135a00bc3fd14462fa450b812d013a085c112802112ea0e144bc80090412098c2e280470c4e0f9c1b08073013e006403e8b53035a11a45d980fd05a2045200ac0750f4d004e00388d880170034009801500b600840048015001a00146498ca912ea001c01b80b7004a2f344b98d110126331c01d8151162e0e2c6068acb01d22fa40be8d470f4a19645ba8171183231f404c8a61001637543538c970ade021c3118107148e0332005cd4b006623fc0208ba301ea1f1c67b4005800a00340098065000e00dc4b8814f1b82104407f400592f225cc0128003000a05fc0bc811d08e2015c0258970800b00844ba80b712f20e2401d820903fa07e410b8225002e05940508005074a0134005802300f6186a011c02106d625e44ba826302ea002c30d81a71466018c56880b1006900166888975000e25e40028389002e317401d8009179a31a401b897302a201fc66e8cef0cde354c6a38c0d12e22e1c024802280f7013c4c5404d811a0082025c007004a2eac6e1401792ea00ec0048bcd000e25e40028c69006e25cc0a8807f19ba33bc3378d531a8e303413989e51a2225c45c38017190e008c024c093162d005e4ba826307120122002c02112ea0e245f08b87097203dc4b88007006e00ec6068ca9016e00241048c690096098c5cc8b8509a232540a7807f19ba0214007801702f20e745f481f9013a011c519800504e627940df81111a720134024807a800b0084112821716522f840048bcd12e22e1c25c8c69170a275c003803712ea053c01d8c0d01ee134464a83891952059405080051a72013403d83a5062202345684049809201d406a408d88d2108c069407b80422e645f08009179a25c45c384b9170a275c002897302a2351c01d8c0d1952050c03d40858042001c01b897302a201fc66e8be100122f344b88b87097231a45c289d7029e00ec60680f70096134464a8b9912ea0e246a38ca9028617fc0b280051a720134042805f00f734440df88ff10ce01045d180f5012a2cfc479807a810b00844ba8389016e00f40278c15080e062c5f8836b0a7101fe0108975071208240418373022e17fc3ee83fd007a013c60a80a6809700840048bcd170e12e405d897517c225cc60c80a50eae014c1a085670095015e01089750bfe0e141d282e907fa2d44010836b041201f405c803d00ad01a6636816d162d019601080b7070613ec02d801504bd017e3da805a80170084004820900c9001e4bc805f0016001c4ba82c301f1017e003827512e9002e01d802100be128c003807f0016288c17483a512e9002e010800704fa))) (q (q (ReplayFast.packedGroup 5 0x1c43280c312ea33c4017814c800f21a444c400592de29bc05b809704361754002802b000d002e00080210076224c4b7800b10de2262005c0010042031416a82ab09460144547838b10de2172003c0210fd6335c434838b069e216a002c0210002002400280310fd60824041811702e601bc05683fd0486002c3f588c7000d002e005834705ee0ae41968abd18fd002e010800112de00240b9883908da020c18685c719220ae2003c57716b50016000802100760824041811702e6080406080bd0f0221d412187e912e9000e01080c101950006000800512de00944378898800300044b98003004a001c08c88bf000a25bc01888bd02d9001e4b98001006200144b78025000e24540444007800207ec4b8400192ea0004216897880030084002896f001625c40628287000e057c0ac803f06d62a94028803b1102263c2548a0d12ee0dfc4b982090e820094006817f0cbe08040008d6f0ece0ff41568a0701d601544ca8dcd14e21dfc3be826d0522204a006c9790042001c143837f018a002c0af815912e200fc1b5800512de25cc3a0839711e612a46a88a71007222044c7810f190a0034676824d0f4100360108973000601c41fe847301d60504405400b807600842518287000a25bc0628973001a002c1bf8007004a000c0138a1709f60a5c1d1835b19da1064440824d076e25c408c88f3098e189c2648141038d0036010897302fe1b34603400b885a25e2003c007001625d4006842d12f100360108975018a032c4b9800d0022019c0b0800512de128c3a08025000625c409e886512f20b9455f839700aa0394538810f190a10243b78dae80170084008800f094625dc05f8974800f0084008800f0946001c4bb80bf12e9001e0b084a312e225e4003814712e9001e0ca819709d623cc64289cc800b00840028025001208244b98003000e25dc018808312f211b405480ab00ba048422a81451895001e4b9800b0da2001c012800502a225e40bf86cf002600542388075027d00560108009025e08241f480a91b0e01dc460839d07360e5c1fe8971029e1034512839f080a10ec1e0824d032209944ba85ff0f19004e4bc801311820e5c04087a68027004c238800712e6009403a813e80270084003800510ca2cfc4b9815112f208bc52b824d0b461e62005c00512e6001c0a8897907d204bc0128003023a046423888c1117a22fc1e48c4b01b623d459f88650f3206c411a817b046e2884010843d004a002410481df010608b44094007804225e44ba8009000a001c4b88641002e25cc036826311e6236c482843b07d200540978385087a0094104800310ca236446087790292) (ReplayFast.packedGroup 2 0x2172003c00100c225d2002c4c91b85000e0008021000a000c3f5803100de00240b9820915ce25d2001c005004200043f580310012020c0b9820908da2b5463f800312e9001601080010076002c0188979090a00140008021001625e424280310412020c4b881171532001c00080310556024a003c7dd0f02)) (q (ReplayFast.packedGroup 1 0x370c4b8400180420004002838b000e25d4155897112f2098c24281291b861c9c460843b0059001600480070afa160400289708013000c4bb87eb10d2) (ReplayFast.packedGroup 0 0x70002000c4bb87eb1756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408084008006400000080002000000000000020008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408084008006400000080002000000000000020008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408084008006400000080002000000000000020008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 157, 175, 202, 205, 206, 219, 230, 235, 243, 250] 0x408084008006400000080002000000000000020008000000820100000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

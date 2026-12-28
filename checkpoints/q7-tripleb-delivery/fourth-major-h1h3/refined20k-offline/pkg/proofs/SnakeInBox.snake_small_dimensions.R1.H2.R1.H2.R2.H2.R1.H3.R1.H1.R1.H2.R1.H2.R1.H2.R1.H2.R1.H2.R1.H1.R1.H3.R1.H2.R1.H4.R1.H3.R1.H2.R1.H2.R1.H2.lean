import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf75e725a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x130830)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c8a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106605262)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b268)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba354668c5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf15db256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe9dcc252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c4f897)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe6dc638a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3a473867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xced96242)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7506a)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf55e3258)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3345688d)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1121dd)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeddd4254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1328b4)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1358ba)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd8daa248)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 5 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1298a2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a895)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1348b8)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcdd94242)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x101dfc260)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11d88a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12422)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xecdd2254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x107607262)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x128820)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbcd722e2)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x109147) (leaf 0x11a804)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x122814)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12d82a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1181dd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39462865)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf23e2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x104a07) (leaf 0x113e2026a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235464859)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120890)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c416)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x107145) (leaf 0xb155b2b4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x112a23)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x129822)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12689c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x134838)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1308b0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca38c62865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b434)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe45c1380)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbc5712e0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf1ddc256)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x138840))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1e3)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b897)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x111195) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcf597242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf5de4258)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1141dd)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d5254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x108e0a264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x102a03) (leaf 0x11361f26a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11318d) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf0dda256)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd95ab248)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb255d2b8)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe95cb252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2dc4f897)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd260)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x132834)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x111e1c436)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbd5732e4)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12c828)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeb5cf252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124898)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c45688d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd361cd839d0be10d2e3ef81310fc90d26308861706510d1e2c485f0868b1c743ef41d583aa26b40e743438fce28443f243418ef2283c3be433f8f121e0c0f3412b82560704433886312b625541e883be867b143c4a4433b85e60f8c1de4339907e210c4b3433787ce24844a843298fde0ca219ac827103e259a199c9110e2e230c454432d86221f2c194c7f303cd0c9628989488647090c0d6406d80da18e2190c07b03410c7e2468491060e254a18ec5fb13fa17d218bc3e307ca1972181c2e70606255448583168637243c1e243178e0a22e444143138f3e1e840e0431192a61f1c0a887ca861b0f5431c430992920b2c03580b6860f25241658071016d0c1614c829703590bf63ce881885f30a1414581e485eb371c6eb425984b23112177c25918850b8e12c8c4085b7096461f42d984b230f210cc21916b50b5e10c8b5885ab08645ab42d384322d52167c21916a508b61168b4c858308b45a542bb845a2d2215cc22d168d0ade1168b44846308c459742b584622cb2159c23116550abe1188b28855b08c459342a980162c7a153c24b158d0a861258ac4853f092c561429d84962b02149c22f154908d611a8a94852308d45494237846e2a1a126c237150908ae53b824d045629a213ec24d14c909ee4a1870a84eb250c2224123928a048a086c9410219087e10f870912a909ce40a8a17103109c611f836e84df17ec4ef85f884db160c2fc425f8bfe15bc2e6425d8a8615144b342599872000461d4257966215dc599425580d601a2128c94d0b9a27542e54239953a2a7c119c495129d08c659181fb164908b65a08b430b21088e5988999166508865ae8b5f0287050c2d6894c84332d3c1008b50818b2c3c5868ae113262b8a044caf70189002e0058b0915ee084c005823b04962c240448ab7158e2b64005824b045e2c240448b0b15de2bc45708ae315aa2b141288ab484272b2c4c88acc81132bdc5568987155d002e12a808904962b2411d8abb04722aac11a8a9b04420864111822d0462084c0058dd51ba628aa005c00b1471084e1098a46846308c4528422d845a297a111c22314dd086610c8a7e844308cc5464089849608ec1178235046e2b7456f8acd158e2adc55c8aaf154e2a545438257045608845338a6914c6295c0448a5484af29dc539851a84ab092c11d822f15e62bd45708ae3049e2b645638ab904a32a9454e8983153d093e5718ae115962634566424d849a294c0f68a54849b088452b424b957a07fc55f423b845e08e4554422f8476092c117822b044229e453d8a7314ce29a45318a57010e2952125c237151108ee11a8a96847308e411b8233151508e611a8a98846f2a040018a82846b2a3c0fc8a90846708641178a7c8433088c10c8a6c844708b41118a5c845b08c41168a4e846308c41198dd31ba228a2119c00b146d08c61098a44845f08641158a6a8433088c10c8a5a844708b41118a4c845b08b41178dd11b9e289a117c00b146908b61098a42845708641108a588433088c10c8a4a8447088c1158dcf1b9a2892115c00b1465088e1098a408443086452482210446372c6e48a208447002c5174221842628f210cc219044237346e58a228443002c5184219947e084e4a28a3a8017250451640098012274c00542098012274400542078012273c00542058012273400542038012270c0054007801226c40054005800a25dc0034201800a25d400341ff800a25cc0034003800a25c40034001800225bc00141fb800225b400141f9800225ac00141ed800225a400141e7928e250c4b141e5928a25044b041c19286251c4af41ad928225144ae41a9927a002a0d2c93b0015068e49a800a833b24cc00541859262002a0c0c8fd001505fe47d800a82fb2174005417b90b6002a0bbc859001505a642b800a82cf1cd400341658e66001a0aec731000d0566397800682a31cb400341378e56001a098c727000d04be3928006825b1c8c003412b8de2000a094c6ef0005049e375800a8243168c003411f8b42001a08ec59f000d046e2ce8006822f166c00341158b2e001a089c595000d043e2c980068213157c00141078aba000a081c55b000503fe2ac800281fb155400140fb898a001a079c4c3000d03c6260800681db12fc00340eb897a001a074c4bb000d039e25c800681cb12dc00340e3896a001a06ac47b0005034e23b800281a311d400140cf88e2001a066c46f000d032e2368006819311ac00340c388d2001a05ac467000d02c62328006815f118c00340ad88c2001a055c45f000d02a62158002811f10a4001408d884e000a045c4210005022620e8002810f106c0014085800e10640024083800e105c0024081800e1054002407f800e104c002407d800e10440024077800e103c00240758006103400040738006102c00040678006102400040658006101c00040638006101400040618006100c000405f8802002202ec3ad0011016e118800480b30824000405582560012029c1270009014607f8000809f021c002404380c6000201ac05f000100a602d8000804f0164000402580aa0012011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x254a105c0010415171e3e5895288e7000c23945c583f6040216ec20305b9169610085a48b8307e403440bf817e252205bc0b7129102e605c8948817b02f44a445ad83da00aa18ac31512a9058e0b1894c80af000c02b436d86da25621b3c36712b10dae1b5895886d30da44ac456183f615820d3c1a712a10dbe1b789588b4722144aa45a1910e25522cfc5cb129916762e2894c8b3717344a645998b8e25322afc88912a911fe10489368013002449f43bf8c72253a159c87f12a90a7e1df895a846f07e423f40978566025c58b8b19161e2c340628237012e2c5c5868b0f0a7508de4a480e115ee2bf4573823704272b2c2758acc812f157c14f8af704260a7c57b85990abe025c11b8ae9159e0a7428d8239052209342a6827d14c225f45314599853e2bdc2af894915c62b9c04b823684272b845738213046d025e5658097159910c6676843119dd05860b0894c8b2f091c12481ac8b2b252435584930679164e30d83288b1f204c50a88188afb2e443038b9285d70bac0d6426d8bfe09b22b3c31d0976180c0f3454d8a9a29d214fc29f16010f4e1e98d9a8acb0f4c6cc455f853e2c0a11cc2391541146e28d8ab0804b00e401282648abb253c334863c8ab732a41468caa8ab32f8c3368be48aaf33b43fa8cee80b7098c02d82648aab183c0c481e70aa700140f24551983e07d460e454f97e22fcc5f18be517ae26bc5e7451799521e2c65544f18cae254224bc26b12f6099a216c95905ee0d961cd830f86da26ec1b242a98fe21fb44b342a18926125c4a480bf12f602ea149c95504360f44187424f874604e41b841f583ea2544370424b83ba073211dc1dd039a08c60cc8197035908be2578524845b16342f84223857e1fd44a9421992aa0b9c1bc830e814b07b42164059929e19044fc863c80a3014402c81ac8113205c50d88128017088c2a78219045a08d459f823105420a4c005822f0476092c58f8b0d16422b2c1278089159a2b2c5878b0d153a2a7c05284f1129102265528ab901122b345878aaf0a2d02265638ab5158a2b6c577808916090a4e1498ad50552031457542a1855203141508aef160e002c590454f84422da2111cb7d16f6153c5b5822316d9153e11a8b3b05820b5c15ac22116cd08d615a854f053e2c1c11a82a115e1153e58e829f16022bdc58d8b0f132a2c3214fc23515da2bac127823784562b4211ac22b05262b5a115c29f0a9e154411a82370a9a08aa2a8c2391545153e28d8ab28a9b29c422e8a72800f30ac0038c2c8a9731940028c668a9331cc3a38c748a8b34744238d1a871f0e3c2a289551aea238c6bb438f929a35d41c78d768a8b35d41be8d7687a7256c6cb83d31b29150e6db82091b710a9e6df80091b810a861498adb054e146c11d8ab685270a842a182390525150e28d8ab484732a744a78a9f047201c44a4453f98ae1c8462c453d83422542290c5750c71146e55684b1155d144e6518cb5196e32a46558c9d137e3252288c4330a15143e0f3850183fe079227cc745073913de21c85ce89eb160c2fb44cb8f1a132a279c63f129d132e3c981e68993132c219842c898b164425886530341130e2fa84bb019e079a260c955110a282c44344bf8f8a254a25ec637129d12ee2f881130be912e614a828f03c912de36e85870be112d65f18be50d0a253a091c951034e06840298122835706ac4a8427192b20e6413843d387a612144aa43c38786256a259c4e709371b5c2924499929a05041c18162892b17244a64485921a253a23ec52901ca11ee29a81e688f31c7c3f444778a22252223ac099013606b2238c30105fe06b2237c9530f96282c3e640e58a520394292446d8f8e254a235c88112a90d8e3f483630fbd11a62a7855112cd119e45d88b7116a22e40f385490a96259a232cd5d117a357a231c803100e079a230c81b13e620721bec37d12b1117e4ac836d137a0d9a13dc95306221f1c10f827a889b186430b8966888f1cfc0e044458b120702218c7fd0ff6079a215cb97175910a62d38346884f1fa44f487e2884b25641798399082d108e3e7895281a712ac069834286c31c7c478836088432564179839b082d107e3f489eb0fcd10764558a0f115d03f607f80fc883715ac2b0441992b20d944e28368882f0d944ac42059b0a08146c34415935207321b1c0e906c5104e17383c685370a6c208c73b1035103e6ae8d5f118e23240f3440d83ce1c043e7440b908a0d0a1cbc39712b110266638cd8880f349c1018d2887df36841f7440593820f12201c66112a1100617383be87e71c6c09488ac840f081c6d543ef840e36a21f6c8b7116a259a1f5c4cf0a190fa636e86d70dca0e944a843e58a56276c296419b92a2066c4a786670cc10f5e2b881e687ab1c4c3f343cd8c4a15821d7c91d075d0dce0768372878316a436586010bf10ee6300860512cd0ed647b836487671dfc4ef877c840f36941038da6875f163432b43ad8a4a27b42934389871225221d5c8410fcd0e960c781ca81fb03f42e3439d899e212440b439791be23944aa82e706cd0e462f88a010be50e2628589ed0a110e1e07981e6870325342e38a010b890dde38c877486e705440f3436382ce079a1b0c77714261dd2196c32d12a50d7e477896686af0b9c4ad43518782256a1a7c241047a06b2038c071092e254a191c2450645)) (q (ReplayFast.packedGroup 6 0x2474278476f8d5e1cba0b2c1e702ca04dc15943d9921e0f644a9476d819a03242e6476b877e03ac2794767929214cc246833c8ddf255436f86ee8ecb25541c1894d0aea238c2d046e58dca25423b1c8f306d1087610f821d12a51d5e411883107d91d4647983a30ee91bfe37f84f48e9f25542d086df016a032c2ce4737870600ec131473583821ca405247338b0a185a398c6a90e5f16a4352472d91e60e643ba472b8e0a0aca07bc0f901ee2592394c5b50b6607022dbc5b706cd1c9e4a4832f0dbe10e4286472592aa259c1f688d70b451c8e47586050be91c8636686db07d91c360728529019a1b7a385c7750ef204bc26147098b6216bc0e046f9886e029237ac265136a09a2359c9530916242c359441b8b5e106a359c9530e0e1aca379c949091e14cc19e46f183ce0cfc38a877e8ddf25542af85a10e061bb62b981e682b316840ac846a8dd7218443181c08dd31bec2f246e792a6124430580fb0b8d1b9625186690dc3100c4ff85ec8db3218436c46df917222ec0f342338466252236cc6fd09e91b3e1b389a106dd0bae17482ea8d97083c10546c98d4a063c36a89508d8f06540c981ac8d8b04642e2438b84360e2c131448583de077409a81d687b312141ec89548d8700c40a785ac8d77137c11b46b790560b344a946b392a6209423646b186f2256416f8270817f252405f898101711a9e1bc823f06d50b6e69b8d1305b51a566788d008c9b333c6714647999e337a320ccad198118fe0038c988c7b321464c4549990a327a16cc2d90a9118ee5f48bfc8aab2fa46014551977a2f4a2a6cbbd17b10ade15b8bac844308845c4454b96e22e222a1c221170514fe5b88b8285730a442a88cae8523001c2a58c9a800f14fc14882b9000e313a29fc53f190d0a4628782910c8e3052287c4490c822ffa224c3fd0c7e2faa1fec2cf0c7a2f52167c2cf0c762efa167c2b70a9a2eba15bc295059e2e6214ac221056e2e1212ac1f900260c1412a4221855a08845b9402b801e00340f68049069e00aa147c2950f221e6c147850e87f718340c38554879b16cc43181fb0b1215b41e643d38dce11221d4c92f0e190e3e1fe83a8836b0fec0da422b84561932126c22b15fa09342a18b14855b08ac156838f15fd081610283d28a8b15141e946919ab6359a342cd591acd1a0669e8d4c8cfb34f46a546799a160bba33acce919f919ce6758cfa8ce333a467d466f998e336a330ccc919b1197e6528cb88cbb329c65c465b994e32ea32cc2d51921096660482588caf302c12c465597c22fd2329cbe117ed19465da8bc88017002c5d2464f80162e8a326cafd055908ae326822b15a519365678ae8854f36bc15342d79b5a0a9a160cdaf1b650ad66d68db2812f025c5c6427d812e2e2a005c09700162e3a11ac27d16e9025e32682b505ae0b0404b82351679193613e8b788c9709f45bb42a79b620a9a103cda3040d0f4e6c883d28acb363c2b242059ae608122a2cd710409146e6b6851a85df346417742e39a2e0b8a203cd15080e15146904407880e34b22a8cc970a9714fc64142d598aa0b52169cc5305a50aee62882ba8a93313415c453f800e15242a58c4b0a7e316a2a5c54b18d115262a48c7684b3306c12c42af98320aba14ecc1705390b666098290800f191c16c8007182215446104007800e30ba323cbfb0c832f9c31fcbd10c7b2eec31dcbab0a9b2e54167cb81056f08845b742ad96260932110c54304420b3c15b8b3516220ab2110c22116c1150e57d838f959e2b9211cca6304710bd65308238854f0bd415385431b790a9e1538dc485eb0bd41c785431b750e3e1538dc2840b08146c1838f1af508161028d8a8a37146c6c0838f1af1146e1028d8885df0bbc2a28d2485df101c69842e385c6151469142e3880e34ba16dc2db0a8a347a16dc4071a550b5616a82db0a7e318a16dc54b18e10b562a48c7e85a70b4c16a853f18c10b562a58c6e85a7152463e42bb85760b4c29f8c5e85a7152c63642bb8a9231ea15cc2b9057614fc62e42bb8a9631aa15cc54918f1096612c82b90aa230a215cc007186d0abe17782af0aa2309a157c00718690a76171829d0aa2309214ec00718650a4616d82910aa2308a148c007186109f613e82d5012e2ce415d427d84422d92126c24d05a60ae41578b36849b08845b14239853a146c11c8291049a09f42a645798af2253a220c441007a2522176c2ed10ca255231bcd7d11e635fa27bcd111a1e13dc68782cd1a2113de4158952824f1b4429481270be50f9e1f38478820307ec0a48119020113d600087430e361bca264c141049511a62ff84f485cb07ec1728105020102464a6860309ed01a60fc809100f601a2209c95b07a2104a233c1ed0991106e0fd841a865f22d445b846908cd066e0c7819a84bf097c4a641a192a20cac19781a086770cec4ad46338c1a061c5878b0d0a8214ec2aa80ef12910c3e18789588a1b252428689e3064918664a7864113ca18fa07ec0fd12990f161e2895a877b0ef44ad43c7878e256a30bc65f12a1184632d89508c1718f44a746098c76253a2fdc641129d17b632e89508bd719644a845cf8b9e2532158c2b112a5179600086f28baf220c4aa43ff800a1cda104c20907fd02ee05d89488a17142c4a445098a1225222e6c50d1291131e0ff84c68b971f344a945c98f92) (q (ReplayFast.packedGroup 6 0x2592012c05b004a0792356c4d71a8d11fe35688db08fd265e24781e68d4f0e8c35344ef89de13b40e049958d520efa4c9c8410fbd264624486fd038126363a1864a89e31b542784985930a25524c4c8b113fa22aa4c3c6ab129d08ce35584930a1501c60388232930725341c18982930b175c4fb855e930700ec0b049818e3a17924bfc84106c125f616587368dd31cfc3744479908211e22bcc5a90b35042e085857912a922fe64a8cb11966145c640863c8f6b05740f3462389c21ed20c8c62303222542027c0b7009e02e20c4c6d1117d061e5c88b93030e06240f2447b8a6611ea4bdc16100aa058a4bcc52913ce14b2487c73b105e205a06fc45b0a51037606e80df12c922564a6837912aa15d44718598904f1b5c398480991c608fc1b4440192b60f442004679818a0ab44878af684c309844dd82688c97212427388128c6f08040f345439012079a15bc95311ee172212bc25716fe252444a8ae30a8610ac48d82b689ef18dc41342f589ee19e216dc2f509ee0b6a203c4f7080d0b6612b864a8473217416c400784ae217411c8007193d0aee42e82ba8893095c11c844918050b4e42e82d28cb3217432c427d84ae09f211ac2570469088611c82570441025e12b80968523095c42e8239052118fe11c825710ba18fa1fec25704720ff215cc23904ae217415c8cc092ef08e412b85428a1f095c11c850e92eb08e412b844917f925ce12b8239056d0a5612b823905290ab612b82390559031612b823901890b3e12b8239059e2f62328c00b0ca1151631b8544840b18dc102451b8c6e146a340c2f50d0119f617a867c85c713dc17142ef89ee3434177497185ea34e226bc2f51a75134e26984d70381051e0a3814b035925be0a98155035925b61b589a306dd25ae2a78bb7178111f603f844f08f925164a680910872180c4a249698d0619fc0f34963929e18744b0c66900b1257e0f386df0e2a22b24aec94d03ba05040b0495791e6105a4a5c5c91412171a4a3c94d0b9e25164fb8494928732a41478caa928325641d1814f082d23e641488f8927f116c4788774927b0a2c01b826880e301c44a7493b961e14ec5864939829a24de0f781d2926b253421989338d721662498c1f1012a0742497c23904ae0a542be842a925b0e0c0a0892386ce271c1b4444b8d6e206a143c28705122592217c44b085e029239ec959070604e41b547398bd62814278464f8e721cf40e046238c46253a005c2570c9e24b45bf892b1246002a496c27d001524ae0c18b6a85eb256469982ed1a69095e59882f516622ccc4958257129d24ae085894c85eb25542bc8b32847324ac11c844105e924ae4a682f5007e08e2491c235012d248627084a9046d1be60a0839906e1139627284550df1246e2be8b6c922b078c45e83be921f2c3c0708b0c921b138427281c09213057409787e0805f0124017490382ba04bc3f4402f805e16b247ec52b015a14923e1c9490a6a032423b443b929214d421d87c311f727842e645378a6e14e44b347c38f86252210fc953043e23e6249846c91ef278c21148f582ba04dc2e448e783ce114423e483587360dc2305c94d11be15d41c0437d86fa255208bc3bf022e182a3e6c94f0d721f32113c22704150b36166883512a5239601985ac91c30334064850891a712bc1d648d192b20504467c37b06cd09be2ff858104dd232e2578662918b25342ff856f04be27642e7485783de215a461c5ff03cd03a63ef88510fd203a40f348bf8c0217d2126c4af0fbd08ae4a7860913ea182a062c22b018a093245ec1dd10da253a44ac2f5007a08e2447cc89193918565c886151725060e5c881831725222622981e690fb21f44a848878652109c1a18717094a079a442c583115e047c2fc47e58fe612943f2486f845a163443748839722183c5c9488197722f02231cced08c633ba075c0fb01d6171a0c6c5ed022a13c20c5c18b031a06b243fc779141a1dea43ec4a70fca03ec2f6487b8fd203a43ef487997c619fc5f2487783c2076c4b245638ac61582437c0af0bf1219633288648e672544333873290db15d44a640f580e2124c05b40ef961e2c3407780f503c9219e08d84f290cb19ac4b3485f99ca33da42ecc47043a312242dc1f9035921660fb8857829a072a42ac39906dd08a6114820a9007253441d880290a31c4c3f4815d0efd212e42183290fc90e960f883a4908f0cfc0f387130efd210e4f584a70f9520fe2cc80c30b3520ee4fa84949073351c6aa8d628447088c0f248278a8a146c1038565056a0fbc16b481f8aea16720cdc18f12a2185c4f5819a901f19a40f348098cd2131a403c5a70b560702402cbc117ad200e2ce859f03c6050c0ea46cf8d9e2562400c48b046d1ffe4ac839b0f151ff62ba82b28feb116c1b047d3895e1f941a583870a551f3e24887d08f9b15bc1df47c9909e1f223e5c32903ce1c4c3f447c9895e116c29247c7839626740e8461792a2160433386168f8b14bc4f48528881b254c1968329092210323e1c43b0a6a11da3e0c95902821efe4ac837b08bd1ee629984a50a55066e0c7819b12a11ede4a98707121611b23c2c78512b11ed625582368f472524419843f0f3f252424986b90a151e2e4ac814d082d1e1e22785f5019614a23c2c14d0746105a3c1c1db03d607420cdc58103351dce4a8858d095e) (ReplayFast.packedGroup 6 0x2612540c7150ef529fe1e8821b05ce0c5253ecbe3035e2f9253dcbb717ca2f044e04a7983e205040ee809507ea075a0b3c7171312059c21347e38fc628743f04679870a0da22f2c1c1136a179214ac21315ee24ec14a42ad84260ab433c4a2d97862f5c5164a7788b6213c3c04a7589e6328225fc9531066124c25f4a7387a20b9c20089ab078d29c63d7840094df1a745fc4a6d8c4a189c0e04a6b92b20fd453042ad855a24ea534c95905ce0fd43e04a6792a62094211474183221372272c74109c9299625787ea94c725641bc82e711ed29860a08a5f87060da252ec0dd01ee14a23ebc3290fae1f6447e499192a60adc4c8846e942322b450888ae8ee7254436e8772897332a425c8caa94b70a745f68c008c6f32a431b8caa94b320a452c41178aba045a52cc4930fa1295e30685f2853b1a0414e42398d0208e2157c681055d195e340865684b31a0412c42918d020a4231fc6810c7d0ae634082b8927325541e882e1062920e61bc89588cc321243854209879e08221b5c3f51271010e1bd836a806b00d4021853c8a270d0422986f088330e8c20c44f79912328c289865b198a198466a867119ca0bd467b8685141620e427b4a55929a00ec4ae4a53899a1aac352488197e2153c2ac888085db0bb44ac457b88a615ea19bc33707c622a2528c969129d293e1c283790981262e4ac838302820d9a49cc9391316215a500c7451401186e5c8861b1725293638987ef083d292e43c894e8977116c36b84ba949332a43cd8caa945b2fbc5db85508b6f25642d48a2d0b6d047e41f811f0b351f263e486dc948f1d1422c8774948b229c50f88a89487209439d84609483114c3cd8776947f1b742c6866293b3173c4ec859a8217042c4a74a3d904a27523e5c7e50f9528ee22986030be9265e35b88250e6d18064cb8952867318043028338947325440f881a700a614f251bc3290fd2129c1a14a3589561492519c1e903ea074a4cbc997065923364a987ef119928c638b88b0945f25641c1814108bd28b61c1894c93ab210420842d18ade199c2ff85a480b70b4402d472b92921cac4ea86f28d03303c0f48c0c812f1a0404b89a7170d025e04b8b9e934f2e445c989a716fd28ae4aa85750e0e28a61598a1f08d5151e45d89530dbe123c19645418a82151c0f34a2791e6105a475c4af11f91e5e47587970eed21561798854805f051401744df89be138c0e04a25891208da4fbc7df14321f824dfcb6d0a9625345cd8b9d03062dfc29f441583ea116c2fa41cf882a073a4d7c9531056171a08bc11703cd263e22d885c91a725342ff85710b35233638282b68fd30ca40f387170fd11cae395894890bb1b74116472b891e14cc23b4721909e234a32ac1cd131e074a329c6550ca62f8c5f28bdb179e26bc5e6470d831e24c2214c8f108511b0606680b10a5916ee4aa86050c0216ec2ff833503ce2334395467d8e421c3226bc95507da259c48085d685df0bbc26b42bb85de19f214ec29d057509f613e8b9e8d03025c5d044d789ae1a0216ac4d71a910b4e169885d05aa324a35ec2d3191d13ce1698c8c85c7342417141e989e6253c36081e9129113ce4a686bd129d05964a78955129a15d4471876b0b3613cc067811d02c9225603e89f68e231c444df419b8322066a373c6e7129d188e3ce848b0c451a9e35389588b570e0c44a44e58b5613920f1c1dd03c622f42cd447d80fa11f2017c093005d24b649689588ecb07740f188bd0b311bfe43086fe8d870de43b246bb8c4e122c35d42fb848a1b0a12ac00d04a908f617d823c92db1eb431146378f2212e43cd86369297252c4a948f792da256224fc6210906127c11b48f5826e254c0ae88f711e9288e313849d09061aea36cc7a50db11ac63588958944306440a186970395152e16c854a943720a42678818936718844d94a1583ea07c439cc73912a1284e4ad8471053d283e1e6894e89bb256c1fa829e813b206c23081cf09ba02744a44a0d86f20d9a505cd0705c5282622d85f093ef27dc4aa4a058f4212ac1a1414b8296012e02585ac8147025405182fd1291280e369870a9403116438549f78dbe15cc2eb49f58ada1582455c8b90e2e22aa2bdc6030bed158e2bd8562938b253c4e283be922b253c35e8575138a24524d9c48b13650bf641482fc93df027c05081ac85eb0bd433e49e7852a25cc215818316fd0b16162855712a527863a1874513c125c6679840792e2340c20349e392920cf44ea84769187180c461459397222e4c30a859293c318ac31481c0823f047c0f342c599da0b1467749bf8dd61bdc2f24695995226fc65542db8d2a0b6a4efc7af1025111e3a0844693af212422d877893a7212429249d18bda27ec30843d987b2253a4e7c4d5090e18844d949cd827604fc0d649c5940a12f24e1c951179a15644e0cbd717d924ce4a6843f126519e64a48ae30cf120e626b8838937b20744f7881291f323e44a949b98b0623c42f98a030bed26de2ff85810bf10ebe1d78950936b1eac3d681c093671eb42568236847b0a5c113c20f047a089a063c949012a031c05f49b182aa00341228031134526b601882628a9f2fcc2a78bcd17ad26a60e9898b0395268e0d684750b59267622c85ab133710cc052499997c625a45f24577929a07740b142c784ce26cc132410b821615dc4a6405b858e)))) (q (q (ReplayFast.packedGroup 6 0xabe60382ae956f2e7455b46e786221b9a559cab312a52a16542895895532ce44ad46c983221b2253ccad9129129ce576894c886b10d44a44a61831e29e244aca7312b521a6530895890ab21544ac47b78102225220ac1ef0829187e176886885e31e9c585410585e20412049c8630c3d00ae049802a8b4f1edc4a945638b4e158a314c62910c6162c20d410d8216043209fc13f1551248609f892084732cb411c462b81ca0cfa1d7c9510c5612b436983ae9637113c294457f8b1613c2077cb0f161a2c6c07744f192a212bc2784225917615fc508420b844a082a59fca111162247c262497592ea08e2221c443129123064608d5e8e73254448e86d30e712cf63698a9d8c3a1a92400c4a1100111f654e847c8887110c1334b3b97da1552590cb2114592c9666e8ce088fb0ca436f8b2503cd112603f847c853b112414e42338466252259cc3d1060a26aa59bc6df11612cd625284c6966710ac2a647cd81021f32598c90b14b12cbe0f8818f0f8d2cb65db8974965706141544b29908a102c1f287ef08f52c9e22a85f0964b1c5c38283fe9647254448e84af0dba1ce62c68738937f26fc55b4abb99662aea590c63317d92c7e19f89d68a0310ac2808b9295530284554463b83ee075a319c559179d14065b6863312990d5631d823886a735746af840f06aa0d4c2804b1d9216255258dc0050a812c664d481d5013608c248dcbe317ca06be0d7891a826722e438a88b0820b04cc08246ed8dda130258bc08500fe020c4af41b197c62f944cc81b1035e154a575cbe317ca06c40d782f88c772bf431d461f8c3e2baa524cca91956292454e48bf8e3624fa285c45112f1045e08b80b5816a142a125c47504951a5655d8695117d03e658780f916192c5627984f68c6710ac109863317212c4e60282ae8fa31c143e84b1197362ada585c48b0c412c266588aba960f00ec2bb4b0584ba1b7a13fc27904fe125a581c53f0855248612085ac8c4318844904b0188562f0a57fc6d714112bf621585508c8318f431b864095f7322c64e4af999622aec6684af5889e17ca579c6df11592bc6600829c95df10ac5e18bd68a1f143c11c4aed8bfe15c42cf4aeb8b1627d217dc04701260bea082c19302092ba62b78618805700c40154ae783821aee25586ba95cb221c3f2807f0acd2b7e31e864095bb187c31081c08f9b01dc19484a5081514864a7890b0a4119b65f1866d17c91b9e4a786b90f9a1b9c0f34adb88b610a256cc4390a6a143256bc4510eda1dda56ac5870ac11f2e42787ca8acf09b40f3844f0acd1e4638a87910eed2b4e38b842695a325342ff856f0b9d2b3e4888966959b15d44e24a8d929a180c21c8494949b27fc546485396fe214a421c849103502d605a833c8a87293442183290a852b2e06680ad0eed214e4bb885295930ca4247846e8f6f124c3db491b8cda0792429c42b1236084a004c85300112a3603f8083083926e64aa87051519183630689b8958f233430049e98c1a183c0f3447d88f611f422789e90a5d107636f88b1083a1c542c281e6958b11ec19e4ac38dfa29b2560c0ad019617d235fc1ff03cd1ad635f86b512cd010618880eb03cd00b6016804083b307640f581d28c7f18fc3204abf815a142221ac4d9086a142a289c33f0a2527763bd89dd0efd2af637e88f8918f231c0f34a9d8f22079a54dc79d1082206a2b2c71f0ac916b601985ad04ee099a3c7c6690cce21943c781e68acb213c257891d13ed029e053873687df15941f74a9990521e7450d43c992b60f241ee83c49437133c4f3c845103524be3ce8845143513de54d8a9d09ed084e54c821313cd095e1098a9904ad1a0654c8213125d190654d8640800f2a641098681000d11261098a99089119be54d866e88132a6c20442218426088231fc213153218fa1fec21315320ff24bbc21312ed143e1098a990a1d25d61098a9912e925ce1098a9912e5031610980c488572a6421542cf9532084c167465195321942005ca9900162ed45e54207953a081a1f7ca9d07dd2aee54d8cc295732a645d94ab795322ec2543ca9b1989110e2218a8704d5110e41984430a151ede41987b6954f124c3558aa7016a142a553c6ab0b2a2a9c28648e191c21dda55ac84f08ae1dd2559c8e10652079c09b85ca95630c5418c83c6955f1c7c4584041808216b24d5c95b078e26ac14f4aad899a11ec28a4a87859a2a1a512c7d9144904862c1812114212aae2c188bb1421203e333880e955300cc0154aa7807e0b34131411b822a12f408d810f14210ae6266884f0f72239a08ac115024222b2148ca991536084c1488641153e0ae2552c45b01ca1c2a2aac55505392a8e42480de954312a4547466181ca198254fc69519292a766ce891f1b3d2a6e65e87af197d153e5ee854e90cf1ca436b86a48d8b0484433466d8cda06c44a84105820a1b122e3c9530f3a20a42e34a99974e06445d44a9792b20e0c367496b92a22f3c5ed896a952b14a427d80a4807300e414582c695272044406842295231ab46aa4a8f8e861d140e04a7f810601fc36f88c712aa0de453f4a7b807e098a4d6c2cb135918b64a7862d14f52a364aa88b90abd08664aa821b0431110631d8238807f110401f894c9517181429b4a8983e227bc3e34a87807e142a4cec4d90e8a2672542c2eb12de0d9a541c9551172) (q (ReplayFast.packedGroup 6 0x15d435484c108d61bf4384811f0f99021e3ce83a31252256c573894f05ce25543d982ed0d76021c0a68808810f25544a7890b0aea11ac58380868e4f1aa42ba859a8ae325542b888bb09811c964aa872511fe1c9a321c4910c852c1e37e8708954f1e744228aa68bfb230c2fe4ae7847e24a41d1878a95a720a456349f18c06167a043c955129e1aa42ba8086889b1fc42264699870a0dba297c32915a6079a0acc90b13e1021e2cc894f12aa242c260846b02b21bf408f84a50ed61244345869914da12f404380f10a5d28ae08581009433124c29043d792aa1b7c2d089b907ad281e49a81c093e3255446f8a2a936714a407288b48a4f14b44f88526864307f4190444d8fda0ca421e844c916f042c30389d88e4f25544c288b70e49184e4248a8f0111184627689b2814f18642cd883f014d010e09c80428a372114273858e86270c4c573414f829e2862286c613055112566b5851a819710e428680cb128d0cbe393832f091e278a226c44d092917ae2f58611140e254210fc90b043d2c1625783290e2e24743f54905885e0702392c9550e4a23744aa8725120a11aa576c4ab0fbd0d161a281c094bf202423548b5916a22dc58247b38272297a159c9550f660ca42b882b2954f2094223881a93832704578424f8706093a551c6eb167d2a862a5857d1621295636a822e949b238c1b74a3d8746250450c8416918323046ae4a19829206b24ffc2e706dd017e5db8bc100be253a4f4cbed055d279645889ff1159271e4e389588aff254448e857e8dc31b844a849d5855e2c524e3c95b0f3a017228cc73b12a2187428c44bf943212fa4bdccb50cdd24862208559129d145e28b8c80915f2c1c4a6487f85ce1efa3c7c4c9032e0664421478d8f1a1e3a25bc6d309ce116c25b8aa1071d118e03b8462908f2c3467b484392b20c8c4c548019782270a3fac7471259140622d89d28807128c20142a795ee1402103c207054d0dee118851480bb25340a0894d00ba2554173837b15da0d9c22f87470cc11f4641484cf15351f3e27580950f911cde24989488c571b5c39d84e71092275c22d862a86bb2544369861d06b91bc625485248dd3213c3fa46618e3e213c49f46338aaa18cc14e463b855e0b4a30bc45b01c916d636b85b30e52137c51a45ad8dbe1bac459444980fa112228cc8490daa1b9419f86f108a20d02171ccf305c5145604a863a871f1b5c424866083371b5c593416b8d7a328202ec19b12b205ac02e8aed129a299c1c743a7832a01a21c7c14103ba073c2758a3c86bb25442c086670c2d066e4a8819b11e6015a0cdc05d14ce01744ac83990e7625444a7890b02d6209438388f315da253436e8849103613ac264873b104a21040cd835d0fe61f3a1aec33f108e114c43f435b83f211c217cc3cd038108b636985b508aa08b216bc6eb0dd2070215ac6df0dd622ba0b5c05d1292209426789d4825f13ac0974163899e210a097c8491035047611881dd03ad02ce38f8841079a02ca02fc54d164101764ac805f00ba08fc42088f308b61dd438f40b3948e070202ec94d12b202cc02e805f132e210423041158dd622c2088c4530ee902ce4a4805d09b620a402f8a9a80bb017c4ac894d07062bb40a08111007615dc02e80b28223017c4a48829099e2a6a02ec94d02820bfc4e3830106b60b9c02e40b383ba0504479898b145e0914121823b163213ac04a81f502d6212422d8aa313ae03943ba80cd025e079c4f485f30b05029e08e832881170ad416b40578b1a015a02fc05f12b22d0c4a78747129a0e0c0458949092e09fc4e382ed11e61c7c3a2874314da285c4f28a410221022e02f89591686271c1ae82ed129e242c3a3894d070623cc24986ab09b620a4045803b0e6e25f424b80a7016623e4188898302c625ec37e810b022a0d743a3838311e60e8c2d682f908e21b5c0ff83cd03f227a40e08729071d04563a28a1714da190c0758114811720a402f84db129e1aac24989591686271c1768747129a0e0c4798233154e110c045874314da136c08841158e3e045423e828f0eee02b40558514871f02342fa4111879a2aac547880108f904365268b1680bf25645a189c706ba0b9c18082ff05da253c4858747129a23cc576805d1292124c088818f1512133c4a488291556211402f81f503a607a419e85191651017e3dc844906521f440f3405d929a0e0c479803b092e077423a8a55047615dc02e8b1912f60434490817100bd04464ac88f31686271c5a2405f80be04441c783a6968b25442c6805696872bb44a6874713152d062c188a8961f1c5c5224033806611c2550caa113a52c365968ce495832aac4228a1108921ee436f49eb9582079a30bc40313d6185a2a0cb0f0a822c324e4c9c9053d18ee0ee81350c752ce6062853e965b32d455c4b0b80f6170249bc135126d03de58780f716191c8622d86dd0e412bb61fa895893cb0f344f24a87805a06b2533c8411485015e48e871f14890116022805693cb1b6427749cd99ce33da4d8c82514ce27942e546018fe61f9a2dfc08100ee18020eac9cd03a916ee22785f4818716fc06185ba8e23019403987108caf004400789b085a7195c169425984b20b4a32cc6570cb10b0612c8658840f081c16042b5840e0ad2337ca870cdd2b665438cd695732a1c66a427d84fa2ae204bc0971571) (ReplayFast.packedGroup 6 0xbb40e481c7037e06ec4f288b1123e00d423881ed136a07043a1809c97371b5c2244b99976e0b3a59ac9590e8e08fc3304a0d941a256c1738958952729f4077455394fa154c4cc4a719192160c5a28314941b2834538438f88b60e3a538ca71047e2562538c7470cc1277e479836c9267237c2ba89328b9b277c044840112a50e2e54c882f12a629c450d4371859600ec1c542cd86f20e8c1b8426784d60b34133803f092e1732506c1c9038e14ba380c48712d9155621f85988a1b14cc3f98b34853b247c1e2400584262edc2a882ad03b2017c4a78555053a19b44cc8005030d0d261a4850c8a5f28344ac42338dae16a41368a77104a1f342978233108a0ca42b3891f16f60274380840507b22a4a5cbc23f0b6d2e564a686a90c1511ae4a786a908d527ae25d89ea97271b5c2738500972301840318b8f951e21043ba4b8d97262e445f18be50cda1a0c1fd4b8b8286105a01cc383047e00e25c4c0e50a5203340f34ad5900e2b525c2c57512812e0e0fb814d012a07840eb4419847e10620f2c66d03c9192e3a3864a970303141568af705f62b820bfc77502fe1df24f6c39911e60d34394874306ed1cde4278a548887125c39b8442828b051412288e48a1325243d186b9092627b428449ff92b20de44ff4b41929a10fc30541e58ab226644a8800314fa079253bc44f0c060c72327c84f0e3e21ec3ef833f0956193c53b48c991922d025bec9590b2e1e123b9c191031e1dca5bdc95b123e24741e2818f12a11fae25387f30fd514664a885190daa1cca018c9590b2e105a008c09b006200422b2c3050aca254a5bcc4af108a1b54273852a8d7f185435f818696ef063c400c94f176e200220fc3290e261e7420f4b75870a117a5b9c91f08092d6e4da86fa92c7256c11884008f13253c246896286831e241a0483d876e0f4e1e9883c856f115454a40bd92b60f441708350816f172415b8071016d02ee4a480bb017a00f43b24aa19066093c4a64a7b803a250a51ec7750f0202941468b5a9393256c4e483c284a70c3c12989c692832534384859884932564124894093a325641cd82f306d90bde4ac82f7082d0d1e22d88f1068d26be0fe804d02f1214e22e88490ee9127601f8324846f120c24e8236832b064c0ca8596906b04e441a4681855a214a109c68104262532131c9af043a098a4d2c083010215024b9c4cf108a0f9207dc0fb0dbd20de11f8a7a8c6707a435581cc84fb09f45c88097046a2db45b589a517250ede4a98949059620da13ac949007a09d21d8c3b707611136226894c859f18cc4a740cb81962532159c7b105650a7614e814792e60b3a008c011028d26c651e89588df7218437d404380862562144c23f05111dbe266876e8f671ecc4ac424f847e093a2dfc0830b7d10164ad840507791e864e88950874f0a641d3473d8e7a2562017c249005d1aee3d086ba8447088c67641d9954226fa00dc18f03b1006600d8019030d0076010801d030d1e9e4d88952890312043d3499f92b2105c4cf836e96e30de447b4b538d5e2d4a5b7c94f14da2d2c1df4b6992921abc05a49e38a66278a126c91d04992d9e100843090a7214c4c048fd91fa079a5b2c96f082d2d8e3a38b4c81c714cc071852c90731d1c41c86ce96c31d1c54b4b5f8e3e1d42271c21d0561088e67782c50445126e22a84e309352d7609c894c96b700fc132455d929e12342ae4b5987060b1a5abc4e710920222457c94d070622ba5aac94d0d5e16a44a24b53929a16a446943b1929e0f641d884bd0d06069a5a8c23113de21625a7c95902920c0418748e392b20de417386ce874f01ac1d34131826205743bb41638e8e058a235c46b129d0df6471837c969b25641c2836696970f644d54b49962215f44df4b1f82860d9a581c73b163d26065bf894d16d615f458146fb8df626025a3c8f314c510ee4a4882f087529de4788a76968b23c45224b219642253a20fc841083d0dde4208376880f33d42034b43951e192a594c7b703cd0e1e05a83868887125c221432f8b2e0cba39ec3a3047e1cf2362c76b0d8a079a1a8c35112b52c9e4ac83f51315013e4a482cb009d075623a87c70332075258cc1ad069e051e0a3804a91032f044b58bdd110107560ee81d4962f16442c6853c80af23c402b4acd929e1ae456640bf929221dc05f42cf855a0b645c38b1117860b3c590894e962b25342d488c4961b189c11b4b078dbe22d422885288c670ff43194ae7979e25d2561c84f094a1faa3d3c4a1046d1ace4a987a70d65061e0c3857d12991be61c186f8953b10f44a3415982b2255252fc4e7150520ce11f883286a30f8c1a8483394be256a284c949106610fc284476f8dae1dba52fca5f05ce05343534a678f3a299a541c6d51539297e4ad894f0d52021c273879d108a1aec40c8a8305da272c52f86250c25297e4aa894f121615d41d18521029a1ef452f4a8392b60fd43c2448b908a122a4c2c9550e0a2a0a47fc47b13c519c62048670891312244f1428986ea0a2424b47d3922e0022245c8fd0fa50cbe01781ac84671e7428d4087847e256c57382e712aa0bb44f98927124a253c354890b010e2524414849304660cbc290843315862612235c48b0a41021e1d1892912b62b9c4a782e712aa1ecc2ba830305da021c17d847103f211ac0a6880888d71e744a789551216))) (q (ReplayFast.packedGroup 6 0x283c4da42338dae0d1c327419b92a61e741194111990204441f1850108b612ac26289ec82232dfc13e82ad05b22e1c5a48bc712d60c3c57b8bcf12a234fc4aa8d4f022211946a78b7f04fa002c15682d9170e2d245e386530cb223cc4228af71b1a256c6b589590f5e1eb43d5879d19ba0a7c1de8953199a253c1e583cf07c20f3405989b5145e0e4c24d894d16d6260407b87d50afa28b45cc8cef13a9044608a895508ca2dfc13e800b055a0b645c38b49178e194c32c830f11e6211436b8d8d12b635ac4ac8d3f08be28bc5cb8393073e0e141bf894d16d6260453b8a2d08620abc279819b0afa33745bf891f07ba2b9407b8ccd0221066e20283c512a60f6419487cd140a102c1eb84c503361baa08ac8450dae1984280845b0e8a1d0c25585b5068e0702088cb9909ed041e04e8951011200d450689550392071c0e2811112b6256419d820d07c61ebc4a983c510520f64563810716a9044614e8405123e253c18788f312aa0f3417e8955079a0c3c47985a90aea04444aa85750b520f3418788f312b2117c517838516aa24d44da88450e3e0d8c34681148223210438f899d168a26d423c887b02221d1c5b1898b16aa09440f385d502610bf64a68a2f13161d1c420871f0222291c4da4111822203a214ec95512a61e74414810716aa2b1c485894e820f262c3a387d0813b2104083895305fa02544a488290f3a022401a8a0d12aa07240e381c5037e13a40dd80a3013a1a8434487471316032c56383d9053a212a17ec4e90f91041e4ac84e9020e0bf43d881c5039200d45b98089038e256c202848b014227bc1828243061e0c9c3654107869625243dc88410f62041c01a81c9038e071427487ad0f561ebc14f894f07b21aac2ae845b12b20c3c1cd88f30da61ca459e88110e150d2e27480950f910bf60e281c9006a2dcc04484e903f617bc42087b1038a072401a8b73020e02240e384e9085a1e2425687ad09020bf43a387f5169a25343578a8d0696079a17ec4e9039200d421682fc8bdf252404a87370bde122a3c4c1fb151e13a40e4803505fa10b60fd88410d4210b442087ad137a1d1c2db442d951e204c3d5872885fb06ec27481bf038e07245068955006a1ec43dc878910820bf40e28b73020e0224187842d11e61b4c4c386a5101621f4428888914051e260fd884101fe02743498689136a0c3c21688f30f1228023dcc9590f620e640e48035038e0c3a2aac55512991ec6506805712a903c625786d501e11306058877e89171b54257848a869b12bc422834a85fb07140e48035041a283402b8954831b079c40784a70cc5043e22f895913761e12078cb79108a03c447e41078c3a253a044c10712a2022430e894e8113071408381c9006a02244a98b7312a21b54257818c81132104083895109d202244a886d5095e24740c640898d3a2784044410785fa252404a8845141a255401a81c9038e07142748107101a23cc1a689530f3a25643dc839b044a22ec38f86d9115a22c43ed810f16f6115c26083d903822d8c2eb8a050f622a6a406c0350392071c187434d841a101448f88bb155d041e38f81c5039228344aa803505fa252404a81c7020e247c20283bd12a61ebc18788f30f72218c43087db08ae0c4c4a74107806a28344aa81c9038e256418788450d1a1c4422d86d70e5a1d0c5478729020e0d323edc30f12b20e8c4798b910626253a3dcc8450976116c350898d0b691d9e47983a30abf218c3dc42fd941a255401a81c905fa0f642af87668f73210438f868d0dd62a3c55a47678e3e2dec38842fd85fa157e0e281c9006a08344a98a0d12aa071c3e88b630fea157a17ec2fd0e3e28344aa88bb006a07240e2895b11e2160c555833710c6101454787d112a50bf638f8a0d12aa210417e87108eaf1abc344894d16c2204a388c58316890bf63d6806100ce00d4506895503920714274891f080a254c41482fd13221a74512468d8f5a2bb22f7c4571369174636a88ca841b256c1f1840484170834105455f96a62532286c6f7038100d601a894e89f707042238b5a857b33b415e8cee89f317bc2f48a10891f123c286441b8fb6262201ac03512b10ae62af89f90b4503fe40b8a1d102900d601a895b0c4e189434b868d0d3a13a418082ff13de11d44a4884501fe2a3c40989b508ae2a5215bc5750ba103fe547881681370e8c4044035806a252404d809912b211c44ad403585da283427486ab166a25644ad82f306020bfc4f78701006a1a8407f87ab10cd03fe347870112aa0adc07f841b129a29ac4798225142222e415c42b78d422d0a01ac95912b60c0417f89ef0e0221141798b350d560bb450689550392071c27484f9141a25541e6803512b20c0417f89ef0e0221141798b350d5628344aa81c9038e13a436b8a531016203427d88450f720bb447984491556079c267884514361c4415b81c089f70da443483850b56253427d85750a5217542cd44f993ea13e43498925124e1ee43ab88f3160e28423abc8450f7225644aa8369070a1d9c0e088690b56253421c85750dbe168c37b825f03cd13e64aa89f50e021aac52986cd0db62d0c4da876711e628443ab84f88ecf25641b488690b5610cc4a640358e0200d450683cd12a900d64fe89590b220c0417f84750d5613a44f78767141a255438f803517361b7a01ac84505e6) (q (ReplayFast.packedGroup 6 0xbfc24540d580162edc5e28653058219644408bf9129e03644ad818f073a253c06c895b031e2fe406a89290a522fe44a780d512b224a406c895b031e29845b582350d020534424845b06b625541738839061e1d4438f452995ee031401a82d903b21a042428b6a873b2b8c15682d903b21a045b581ef03ba04d401a81d707ea256206ac0d91082136c4ac80d512b60fd40c78a6116d608d4340835b12aa0b9c41c85cc81ab2e4c22d876f0dae0354294862509fe2a3c1ce4875818a0b6241acbc71786153a2a9c2f3106903664a88bcd0ab20712037c0d900de030200cc66d0032186c2a9486d895e247451f4217842e125a433c4b10a7625ca425c00b178e194a124c92904922aa2408c83316b90d1e2d986d7068d0ff61fe8810905727644a6457b91e215ea40fc0ab157d1d564a380ab06391d263a4875508c103a626080e8902b23c451d826d03cd20464908ae6901b039c36f480b92de26a23eec74710351f6e42284608fab00f401d85988de31bc44ad44c7888225d45258a92898313043ba4491892219a43f984c68fa7254430e86d50dc91a5634a8b088f7f13ac26d81ca8ad307042b48ad48f7325641fa8b6488d729b4235463d96122aec54f863c8f0f25640aa842489c322143c381e68953138425485008f632474532441190921042175c2eb0f7d11de47d847688371f7420d45e98e8e19821f9ca3b13f615ea1adc8f114c225341b5814d07ea0bec1ad83a31066254c1d38471061d0d6e530894d06d616a40a681ef07ea02540eb88bd03d2253c17d884106b62104530894d129e0bec0a683f506d617642f185e10e3e0f341f9871f029a0fd43a38421148a1ec454743f38eea1d44419830f0f66254a1adc59b06fa274438f83cd07e617a43ba8a8f06b62d8a1f9c94f079a21041c689b50e3e29143d880b30dd613d443a83f28f670e9c23847b1929e07e4313847108d61cbc4a94789874620cc5a7830512a51d5e4a6806500c2237c21b89408e7b07a435481d08e5f247c202420781160fe4103470f870a0de41c18955129a1ae440f470b810a29420c5c18b16151bc6179820c8db723b436d89270fa5002636b8927122e23bc00446bf8d7e254a362c79d0d7f1afc02e442d88b610b235fc21d08d91a1e0a081ce82b7056c4d7468196fe15f41df467991022c4a32ec37d04e1196e3f98ac28c9f1dac36f462b92b203f44e5873c8bdf12c41d545e58d0215422eac91f078516d633c895887e3255434c899f10da095a111cb6704450e3638f88f1148d082638f899283bf077c1f8838d041115ae32d865d153e32822aec91d161e0632295c45b11e216cc39484f790921c6c547877489d323c44c744df8e06095a245c95906462c9a244c959074600c2240c2ad0a7d11ce257842d909e14c2211c959070627421f5c57f13690f2e4aa870311720ae21cdc71b07350efe5c38b108737137c37881c086972b8c109434196ee0aba15cc2b912a9013e4a4882909aa1222012c94900760b2c0278024861b0bb4179898885fb1b4c39742d1848a26b205bc953084620ac05b429d831e24da0f9c94908f60faa0f5c1eb03e6259212bca2912a909464798868846721942fd422f8e1e1bdc2f241c990522a6a0e3c60308e507165ed8bf0837f160416841bb95c60ab416c8b7f170e2d244a48bed164221e453e80ef04ad066e4ad818f0419044636e822e821f186c35f41078e8e08fc49f41038206256207ec0fd12b1040e11f8a6a81fb0e8c11f87b281a308fc43440cb880a254a058c6df116a2c6a051c4b10935027620283bd12a61ea452140898d5e253c5368575090e0efa01ac71f1082071c0e48035020e2564187839b039200d408381c7141a255408788f301121eb43d580b3129d02260e281c9006a041c04e84e9038e28344aa80951292043c088895901121d5c058874301961a84274809d012a25240e281c7039200d4083810f12b21d5c4798a0d12aa0444044881301462d8c3a28b6112a6101448f8a450fbe03440f381330ecd032e4a4895912aa2d8c3a28b6101fa247c08184050196254a07ec8f312aa29143ef80d103ce04cc3b340b191e61d443bf80b1020603a2068c94d129210e407e81c101a22b2c1924111838a071c0e48035020e027404a810f011228344aa830f11e6252403b810310f61eb43d580b3129d040e48f8b7b080a0ef41ec89530f5e2b4a079c451068102764ad84e9141a25540448845038e072401a830f11e6256408383a3037e071404e895102221c7c0cd8b6104a21d0c3a28b630376253438f8845080a247c522855f0d1a04cc45881c10e12040c2b580f3107e1a1c11940f3880a247c42281e706c6129407987af0fc21a1c14f894f01da0c320ddc9530f3a0ca40dd425188a208cc3bb868f0d0e03240678946846701fc2288b890eed066e4ac8107038e072401a830f074621140df81c5013a2544088871f0ea211444798ab5011228344aa84e9033610141de89530f5e0ca40ddc8450f9a281420586df1545066e38f8ab5108a247c2af80e9026622c43d789b503ce0a7c4a786250ada03cc1ec86870d8903ce252852b01e61f82088c95907360c3a083c959013a25440448035141a07240e381c5037e13a40dd895b020e2524571809519fe1b5c1878111061e23cc4ac89550c5628bc5cb894d09ca066c202891f0466) (ReplayFast.packedGroup 6 0x256c50f82ed0e7208341a880bd07ee0f6440b86b70e9a08fc01f828d147a09a41c28383043a1ff44a643f189022bf21cec4370739089e3c6880e8167256c450894f10c2218c44f82ed04121ebc3ce87ad136a254c05981ed044e08c21d0c7ad04110e6e42087ad10250e5e42088a311421f7c4ac83991146218c44f8a4713690e564a7849312162b321c7c747047e2104260438b91e21c7c3c0434b99022cb416c8943193a007453e8c89160227021a0c4e7071d03160628b11156e269c59c431f90ea2e1c55b868116da2ce217ec9530e0e242c25f85a68583194416042eb87e22562110c87504410b6665b8ab8859f32dc56c42cd996e19ba164c6bd0ad50ac635e8ca2855f13cc2b542ad89e6328a153cbef055d0a7e5f78af084fb09f45e2429b84fa2f1a005c27d0015025e04b8bc48527025c5e3425b812e002a109c2130a9909061098550845f084c5e14203855a152a0f1c2ad05b10316062854a83bf0e14479836e831708bc0e04147828e2e62006c00d0315076e56e856883b30bac4ac407580ea13da044c0610111075e11f82cc8377051c16741719432253a0b7c87f12b10346068895882db10644ac40f9920e11fa06cc085083d00461208010814f129c248402d814209140aa802c813b11dc4a440878592077a02fc8450d19014603e870a809700d40288b6b046a025c4a6804b0d02212c06c86890d421a4c06a8c8100be2b8c1568981106a18ec51688f1179e263a02fc84908b61cec58a894d105e10fc02f833f11e21e0438a881480bf020c28a404b81b225640288b6b046a025c34e892912b60354640814d014e2bdc06281d90096238c17384190e8e0914121830f046223cc1ca83a11092017c04e891f0a3207bc1e481d710ee03e41c5834a8097014406c894d0d121a84351895b01aa32044aa857511be1a1c2cc87d50e961d4c0b68171129a255446f8959029a1a7434486a1125208fc3c280870746012c176847112a60da40b783d9129e15d441f864f0b4105be165806b02dd05c647889d680bf212c41a805f0c7505be12d82b082db1ebc20840a781b225640288b6b046a025c005894d0d3a1a2435086a31252256c06a8c8105f62edc5e28653014e03644ac82fb12b607dc0a68051129a1a7434486a11252035464088e305ce090c11881d702de15d446f81e3107e1d5c0b68963053e254c35983d90dd61dac294416f81b224a44ac82fb12b6238c12180d5190205bc06c895912b60b9c1bc80510d121a8406a8c8102da20ac085829314ce254a0b7c96314ce254a053c9550aea237c2aa86870b322b8c3ac82ad03b22f0444082d30c760d044e1816f0f5e212414d8953014e1e9a0b7c95511be15d44ad815904ae254c1ec83a7142505b606c8959029a24a44ad82e7061e0e5417d88e3048608c45c181f703ae076c1d08bb700a22dac06a8c810d461ebc0b681d9178208d404b800b178a194c440863b13860f244b28203124a249c4a686890d420ee425a8bed17ae2f3c208856514561a1a0b6c2ad15c620bc20840ff81ca27aa028c05103ba00ec06c869d0d421a4c494895b01aa32044ac814101fe05b406c895900a21a84351895b0e8e08fc478838f12b229844a884e882db2c9c434839705da0b9c47983cb12aa0f342728567063e04d64b684fa81ff03fc4ad80c512b22bdc5308b2281ff03644ac8b6d00a22dfc13e86a10d261a8c494895b137e14fc4258bc7176e2f04440863b1002017c530842b054e2e345718bed17ae2f3c07f823f096e23c207fc92d164e21a417682e711e61634560895480a3077401d80d91252256c07f89590932256409a81dd02da05c40b781d714d60c3c32b819900a103fe06c86a31252256c06a8c8112b218ac0dd88e3048a090c11880fe83770354640895b01b218ac39d8929026a25641c1803b0d421a4c351895501fe063c0cb819912a2210c191847101260bfc3b189a303da0bec22e88490736214a07fc13503ba075c0f781f712a21cec42481f50952163428088f108b622fc40384a30bfa0214041851281b306ec07f895b0c5a173417e8ae3055a0b6404b89bf178e212c06c88010c750bf60dd80ff12b618b427386a912a2187417e462d831e25641fa8035090903fe2e68ae3055a0b6404b8b6b03b22f1c425894d0d52035464086790c3a189c31286970d362f3c4b5863b0c5a1a1c22380fe8d0f1d7c3ae85988cf3253436b84e70e6106ee2e68ae3055a0b6404b8b7f170e2d2442586870b521bec4ad868712b20fd42d486a9006a19e44a985cd15c60ab416c809716fe2e1c5a48bc7109600ec0ee814109ce2edc3648a83178222040eb8951179e18ec0638bd715ee06ea37dc981106a18ec5168bcf09d11a1e2e68ae3055a0b6404b8b7f170e2d245e3884b176e220431d880100be173457182ad16fe2db429f894d12b60a9c53089588cf303545338c808b9b136c06a8c811082243a294c5750dbe1c1c485888a856f16a446182b68a2b1234556448b8e7e1eac37d440d863610321cec94d0d522e121bdcb8700322c42160c65305810d6e0ee8686858319e412c40d5929e0b0432c80d516da08d404b8bb7178a220406c89bf12b2031457b894d14c2256a160c0d516da08d404b800b0ca62edc5e240d581aa025c16c80c504fa2dfc11a8b6b15ee256c4ac83f5170214541bd81970332))))) (q (q (q (ReplayFast.packedGroup 6 0x5343c583690b6a0bb42d5883f0e9e09d4483883c82d30534044845b0aea1aa438f884108ce1b6403a87ab0e86263447987630efa1f6c49286a10b6a16ac0b483b7107e0f4c13a44678dd615d438481c10b1215820d4c95312161b64311870903521d1455a877d029a05943b141a98e1215d418986eb0b1215820bfc4e70e6e254438f884111ba235c33e814f167e274a0b8c17d09961294293414f8d9a19f40d488b08113116c044814f02e21c7c420810708b6053c3548701029a05fc03a87ab0e8626343b18a1b0d42141c2d5417f8e1215d437581c10b1215820b8c4db0c4a189c5368a8f136a263450d868b09fe1f120a7c5b10e8a119a044c45b02fe136c354808912a61b640e4874514da05c2044c95103fa0bec2ba86a912b615ac1d380891342050c0a78001052e17bc49a85990a062dba044c9510aea1aa438f884112b60c3c47987510eee2e443a3874310722d8c536836701121ebc14b83050d8e07ec08c872f151e240c3ef8487096206ac2fd8969087208ce067859c81131aa45a580890e1205920bfc4db0aea1aa438f8841139e18743148a8f0c9e1df43ba817f136a23b423081690a0a20c4119465188b62d7a168c21b05a114de3bb8a170ef5051629b809c808f011c0a2464f8b62266a321c3010201043e08784408c7f1d1c5ab40f9924a03e231dc955121626e436f86ec80c705c40318a6c8c5b29f44a1461b867e2a040f3416b992a05ac2f84601807e0b1a2fbcc8b193a1a5225cc5170c7d01462fb814680432f940288be2803f008400f84b88bfb01dc03e8a488107020c0428a488bef186c00245f1965a145c1a545ef848629322f6c2f10db2070207cc82d01f117ae25084831619100e10e84d6871f19a420140ef8e3e0e3a00ec01d01dd131e571848112922bf4263441192a2187425386690821127e4da849e8b9b1e743ed439b89da0e6a2e2c67f0ade12f209bc13703cd127e24f81c08b7b18f466842b3970e0aca2d3c951123a1cca242c18f006a12120adc11902b61712197c3a7065d0c865e783208af30d0c1f384c48a530b9c29744599022075a0c1caf7018a24ec14a8875017a147c0c1894d16d608bc29442f988b20be20c5c6eb031515ae17d87b28ad3147c2ac89e88acb1b7c3614555929a17842bc451f9602147a0d4c1a9159d14fe58482ce89c70ae41ec84e28a3f2f3c5eb851f054d0b0e67682c319dd0f0e52d801907850d2e644853e835b2f3c4a88c8114ea0d2c0d68615078632222a8c32903ce0f9c18d88f486432c04190454d96022cca2a5c7f70fc5144e15f8186873b22441b140fb90f62cda057c39d01f502b60568512815702bc055859c8a93087459887b70651148e2918af68a7f0ac40d64529979e2f5c4a889e9054e006428fcbb715f90d964ac82f306c914664ac82e7119d14561768a968a2702ac1924511831e28e2075c95301d6190a27bc2410882320456f8a7b05210a4e36b80de80c7018c032829289e70b9c1798af312a9137656f8a7d0cda12e2269c3290bdd0c865eb83c283b3253446f88d311862a740f3413d8e361302009c32112a1003e4ac8013001e04f40ec44bf92b20e8c4cf42ad99120ab20ebc2e703ad128e4a686a9162912460cc896e8203003c36381008053252403880290c660e2223fc441003208e223bcc8b0a9110fe1d3896e877b1ea41de44378d6e206a18fc3d9139103fe22d80ff01bd0b66101868116d90a165bf831e821f043c57e41ad965a0b6454f8c9c802300440d64217850a085a215c8f311ed107e36b85a90acd07360f486a903990b7e16f8399047e2dc220cc9550aea241c46e8256882317b42f385ea8433042c2ba895507a208621fbc7130fc10f1e45488c9118d080e1018b11156e269c24043c3976e253c52d829f0ab22f3c57e43a187b20f0a07dc91f070a03ec3f0439d901a0e121cbc84101d10e1648f83e311610d463f28566850f0f741f0828686772bdc49d897685672c4449580c482af2bf4495824080ab22bc02a898281531294300408f92a6242c2e4408d90c2218c486808f12b2228c45288a1113e287c176808d1146228402f408d8dd60d440ab895b12b20fd43a380a9011a1ffc4cf85f10bee21744a6851f0c0625442ff818f03360cec4a987a90709055e4ac835112b60fd44228ab5095e25440c7819b0676254c3d4842710360c3c081823f0d62055c4a68699085e0aca1c2c87b0fd10dce4a688df07390d461cc8849148d0bae1e3894f07b215d44ca429389a61abc28841d18e4e2532076c05f0dd502f6149896a8167256c1fa819a811f25644ad83f511462284059895310c2218c047890d1092228410489b508ae1494176819b0dba2542059c84f13ed029635c8b40811f256c45188a110c6227c104879d136a254c0f6808f0462116411e8b90811f02cc4ad895907ea0bb445082090f3a254c0cd8951114a253c50a886307422a3c4da87af1082228c3f18397113e13741ec8459014a1e0404784eb09b224243e381d110b225244a685f7122a03b446140a585da256c4ac83f509ba0f64200819b12a2253c45188a5113e291c22c80a5047e2562052c99f17161ffc175894d014a15ec2fb887108d216f41b989c4816722844318861016608241d087af0f3a26d4547872912a6253c42084590716218443184ef014a227c4518a4712b2) (q (ReplayFast.packedGroup 6 0x2f3c05e837b0389089e2b789c483fb161c4da4195831e0daa0bcc90d120905262818306823305341b2411387a20c144e44017802e14da075c71f10821faa026c66715d1005e06482328023256c4ac83f5002225544ac82e71072005c22c86608087253411388d90551005e4ad8959002e25340898b22802f00444aa895312b2005c1bc82d10086256c1fa895b12a625541738379108a2aa441c814906da1942021c84512b60b9c4a8861d029a1b541fa86a7061e14bc479874704861c7c4ee84c10fa6169c02687b50f61005e4ac895b07ea2c8c4ac8043108a139c4ad801112aa0b9c3548953112a1ebc14c82970a3603ac4d88925124e092400b8747032a190c230820d021620842d4882b077217742f085e30bb2039419988c2809b1ebc4b140438e76198200bc1fd009a0e8c17382490086005c0a481190c8605e42d488b6819724ac1df40c5818a24ac0654227929a11342b78349105507ee6a181fa844b325432f8517055d088616a869084270b546ab42058d5a1a420fdc6ad1aad06a66738cf8833b339433a419384b6194a005c00b0ca505fe6c6854482ef363410241719b1a0fba014c2ed09e5009e013802882db1aa415b416991260e72095c7af025505962e2894e82bf0e3c4a8415b8a222542030c06106e5003604f800c80eb01cc03a414f9246256209bc2df12b10416082821281b301fc06c4105840608ba080c21110b5032e1108b1081131024339402f909e1df2008c959002200bc06580890c56256a021c3a3020a165c02140cb891625fc39d839b05f100be591801109160f34277895b011204e407c89271252116c4bf816f0196211436b802f096626cc25584470e6a04dc176841b02021f6a09bc08912b62c8c017801109160f34277845b108a12cc2558929154e254c22386d701ca04e44bf80cb097e0654397871f07161c4419f41018e921d6c15c402f8022116c4bf8b2309160f34277895b0112040401782ff060211c419781f9154e254a080c01108b625fc1d189291646256c04481390202117c0c9815a819724a4179842107c60654065411387ea1212080c08912b204e41d18031074e2a844a940cb92b224a455080ca81d725641d18139097e0db4244824702be0402044c011129a1aa42ba80890b5220ac2ee894d0d5215d43ab83cd091629b4277873081132564008894d0d5215d43ab88df13e624a44ad860b0b52155401e882b0c0e177407583cd091607040fc83af029a02244ac83a3009a26bc08c8b7d0b2e0bfc4d140eb90820d82044c84514690046008895880d315b4304401180d2256c3158011029a256c1fa894d00d2022448e82fb1066254c16585750d5208fc1d1895b061e16d40b6878905da15ac238841100d603ac45c85a9023d03ae27185a08113256c1d1894d1066254c4a8856b047e0fd420b4011908a004422d811280232544034894d1066254c11f83a312b62e4c0c783f50f0a00d42588b4f05fe0954008406992b601a44a6808907ea256c09c84228113015c034894d12b62544530895b07ea01a41e6808912a6253438f884108b624fc2738383007604e438f88410e8e1d1454780eb12fa0dc45ac87630a2a26d451184ab120e08743c887770d822ca2075c4e7070604e438f88410e8e2a3c5ac87630a2a12ac3bb89d30f321e540a740898db221041e6838d062501a64ad83f512b601a40a6836480db185427b40698e3e210422d80690c4a189c54788f10ee901a609b806d08b61c7c420808900da116c38f884102ca242c1c1813908b615d438f884112b61d1c3a28b6111c61d8c28a83030eee03ac17d81fd00d103ae36c879d12160e0c2ba86a91082139c36d8313044a2e240b886cd0e4a08744be8443132e1e6c075847c82cb23c43ba408992a602244788774826f015c4a8411389ce2952044c383007604e422d871f1082256c3a38b6111c61d8c28a82c712fa15ac3bb87950f221e6410e841909ce053c4e98b8909560894547406d88b61c7c420806d0c4a189c54788f10ee901a63a186a905da11c40fc8a8f0e1215842c5859100d101b6044845b0d521c7c42084e70db601b42d88745085e1d443be81370aea1aa44ad890b0b9a053418785210ed60b9c3de86df022504de4a9813712a21b542578a830dc22494113406d81120bec22d85750d521c7c420895b00da022422d871f108205a40bf895b029a1d1c471874305f61aa438f88410ad6063c36789570e5e1ddc02f8a8f0e1207ec0bb816482ff25441f5824c80db254c48586d90c460c4c37587090ac2162c2bf859103fa01a40368751029a0c3a089c2ed0bad01b631186eb0db21d1c41c81130d9d01a617f84710d8e01ec036853d077601a20bbc305169505a636d84e70d521c7c42087510efa04dc4a883eb0daa12bc3ed88130a621b840ce80cd044d04de17d895b169e0c142b583a7112a0c3c5a5832302860594367411386fa15d4354871f12161e743118313149e26143848561112e196c08f40898112189c3128a8f0e3e210449f40898112210438f81068113116c354871f1082256c47181a9011221041c6408992b6238c22d84e70e6e254404485750d521c7c42081ef031e05a43d68a230c4612ac4e985270d261a3c40c817704ea23cc3bb86c102260bb4397876682271b7c2ba86a90e3e05fc456859b0572044c09b427582ee) (ReplayFast.packedGroup 6 0x253c4a4895309262564330884f0e3e23c422d87470eee084c1fc80e304261ba46408c95176e2b844a4893b15ee03143908bcf100a078c04b888116fe0aa41538a7503261964157894f1646254c2ab8493199611940368953129e242c4ac866104260fe43a3898b05da256c1738177130a013a0bbc95b12b21984109874707f221a44a9894f1216252424988290d8901b64a68b6b0d7215f4290800514de17c4447806d0492022432689cd05c60bbc67f8971044205dc16d8cdd0c8d038e4aa837901c6256433083f90e8e0d5c4c540e3929a1ae44ad82e7163e0cf4414879d01c62aca109c949125e254a0bbc46512b2084c0bb8207059a05c20bcca8f02f10bee1e38314821f2b8457b814708fd020e4a4882905f5007e15b8af9003e020c087406d990201b2124cbcf12a211fc1248372851b2c4c146424799960adc67082468483084c120413992b20e0c09c8762806707e4019432f8ee21da440d418192aa25640a6809b06921e12034c949099e253c4aa890b12b20e0c28a876300d104364ac830105fe0fd40238b5080d32554086894f12922124197880f092601a43a2845712f21de429c853308f618ec20e85730302246448986b509790f8e1f1841790be0e721f6c949164e2c7c4a2428d82d60a3416a4063929e252435c8953071620a42498062871325244a98829099e058c1f68b1f06790c964a484390649013e4a48493105223c435c80e3099e0e241bd84070c7616e419e40419292254c414846f06220104027880712890fc64a484cf06f61ae441486f307e20d2451743bd92a60db41de86be85bf1b4c47882de87df2c7435f400b8016032e065829a85670acc14d43258a6a0c92172c85f0352155c1f742479996091a170c4db090e1eb458640cd903e2382064c55112a502b605687770192033207fc84f01fd072e0cc809f039504ee1708113080a04ec172438d90820e3217dc4d905f501a64a484930db2242c2f68add00d110464aa857512921ae42d0874f0dbe10e404e406d84920064036420d85c20832162c3e30ce20d2c6768cef058a144c19043078a660c1a204c4770b79101e4a484cf11fd0fc64a48829099e170c3cf4201908225443ce820109a60ca41f3815a870f1c7c42689170fbd013e4a4882909aa0e1c027424787e2020412342b7992a0ada1fec82912910fc6665895312e2118c123cc95048d0fb64a4831115890cf623489db04d904b64a4895309260ca419685cb07b20cf45bd812c867b2524249847b03ce0cf4318848e81bf1c7c22d884f01be14b40fa86e30da20fb459f437b92921ae453c437386e6145c1bd43ef999a2be21f5c80f03ce1604331439d94160bbc342817f07ca081a0ceccdd03390cee4a7848d067606441ce43e5952209061668170838f1a8c120400783760ff46458006838b10e40e3408580fe02140e240cb83c6032c0f242b3850a21d415941779ac605da166cd6309290ac664582b082ff35ac0bf419d859a06721f1c40903390f4e4bd867287772c042a742cf8c7a0b3a1bdc63d19a50dce5848cd2831b18740c642639296098a117c9cb045d044e089895a869f0fd41bd433b86e6253a0a8c91d02a10aa619d82d882af0e641a740bd85522562032c0bd12a10136026894e80c3055c2f2401580ca0182006c01500190896169822485832c4c1608224877325342d488311046259c1dc88d703a10ede4ac89550a5e05545544377951e0dda1d7c841151e204a1d6c84110a225441cb81e70e322b741b5439d863e271217dc2fb12910e6e4a9894910521e7426d80b5158d0e3e1ca894c85ef0bdc4a9437b85e60dea1c5c95312161e9455e406d992a01b21bbc3770381092664a823909ba09221bec1530a5d01b60368248844725244a686b90aea0244052822308620a2c4698ad106fa1802088c4550221098e13185c8838f113c0e342fb88661e7a062c0c503c9057e0af82fb03cd0dee11f86f8808f0284023421592922bac48d81b1042a14d41334373891a2582146ca7d14b5090636b86a109c1051e570894915ee24ec1204005800a220c0a341c78a6a0a340e3433189560eb2172c33105c90dc635c85750c71054630e86670b0a1742096c151025a109a1b5c951094e19a43d0418d923a1634369818c86cb23c438f8aab0b060bb43978b4486c313442668856814b02944a64355926625320d4cb2503510d3e4798aaa86930bb41eb433f93de0e9219dcae115ee0be40ab432f8a6a142a189c34f150d064e04b8192860f12941f242fb8c1e2bd215fcb7f057d0b6657082d912910936570894915ee093217ccae10676252217bcac903cd0b7e25b84a90a550b6657b893b0bc9072626d81c885ab32545898a750be22cb452d802112850afe4a68b6b0afa0fc215ccd5f081e22342bd42b78bee3342154c15305ed0a462c18a5684eb116c23487ca84b7133436b84a50a6610b2126c93b0521084e6a28212819b03341924249992a12e414840e39292116c26788491292038c4f1424792e2101c16286410c8d08ee2c688f108b61b741c841e583c60b62087c1e5021d08ce42f818799da33bc16282bf0ff6061c119402f8e2600ba119c1e506a908be17f8301045d03ae3ce80ea845f11d411d422b908a23aa0e2c8450f3a2c12075c91d01d50656241822a8197032c1014011802225640ca8b22817b))) (q (ReplayFast.packedGroup 6 0x25640b188450aae124c020804f12aa34fc48583950a4225445e781910de2353c67f881914de2c4c15780630ab606041f88b7f057e2dac002847f055a11dc16783d3073a337442f4063808225243ce89591052058c027894f09261ae44aa852103220e544a886f1099e0dec39586df1216086438f806305da0c0c36184070ec6046a031c955129220a4267872b0f3a058c5a6872f12ae157c1eb404d92921e744ac882902c6133c4a78493129a0e0c0a0804f12aa01341a7810308be23cc02e82ed043a1dcc5558b310fde0ca423d8449016a1654519404f8a522562026c949129e124c4148959129a05041c1879d02c61d8c026895512160da41b3805d05da1522026c71f1292133c22887c30a6d01064ad80411292253c4a9849312b20fd4027814d00c6254448e804d047e075c1fe858d12aa242c1ca894d049e0d3c28a810d11561aac273861d022d013603189510082013c0fb8959029a0fd44a4894f12a6124c38f806d0d720e544aa837905ce277c414879d108203ac41c877f156601340c887bf103501b64ac804f07ea01044a9894f12922534414879d108201b44e3821f12aa238c3ee84ce80db25641c1814d07ea2524535836d0e8e072408640638082013c0fb8959029a0fd44a9818f00c608fc036895907ea03f2036c94d106621640e580a108e21e12031c18f0082013c0fb8959029a0fd44a985571292253c2498ccb15c2078c5db80970e3e01b435c806316d6080c44088290f3a1efc42080b50fba1e8c67f8273190204644718d4f12aa34fc23283950a422f3c1008a6f100a0b0416a8cdd07c5018e0368959009e0fd40208953129220a43ce84cf10821f743e88b6111c60434031895480db256402783f51292253c4a98493129a20a43ce84cf10821f7447183ef10d1013e4ac806d047e253c027894d07ea254c03c809f121625541bc8b4705ce2c7c19e895907ea253c4a9804f00f2027c1ec890b12aa0b9c5bd879d065211e204fc9530f3a2524414894f009e253435c849312b2171c18885bf065a1b9c3f887ed133215bc25e8677013e0bb417982e70c7604844aa88d711ba0d7a04fcbb715c2013c4a4894f12a6124c4a686b90ade27145e782bf097a1e74414846d12b201b411f83f5013e2b840f18bb7012e07944408193129e013c4a6857d16fe2dac240854d0ad20b4c59d82c912b201b411f895319fe0fd42ab8ccb12920bf40318c8117f20d2c22080890812273450582ef02ee04dc046865d0ae1027e4aa8379168e04dc58f8121118a0424094861f04f60ea44354079929220a44a6849300fa01fc203406d929e2c8c4a4895300da1d1c3e8406d92b201b44aa82e706f225244a789530926013c4a686b9105223c438f8841019a1e741fa8b1f00f20f645bd827480f301b44aa895907ea0de41738949129e254c249804f129a1ae4478879d071101b60c7804103e225244a789530926013c4a686b9105223c438f8841019a2b840f18bb70326025c0f288810afa2dfc5b584810a9a15a41128c950f3a33fc4ac85571996119417e890b119a0e54031854705ee32042df8999179e08045fc858302ca0afc16a83c308820cdc04482b7034e273403c8cdd141618dc12382ef15be0884323817f05b6090410340698fbe28dc026864904d9013e4ac83f5008225244a7895309260504414879d009e08fc0688425027e05bc517825108e225541768199013e242c55586330d7e0e6c1ca8b2f12a1013e4a9879d129220a467f895902820e0c57081e3176e025c0f2888107ea01042ab894f0926332c0c9871f11e22104027884111e2254c3ce8949105225640a083f50926063c26787d10fba1fd428c8b2710d2255417682ff0602242c5558ac715122da435f404f92a22f342ac80eb100a27a4112804f12a6253c4ac8949043e015c1ca82f300ba0c3a027c9551a820b9c28c830f0e8e091412180ef0fba07243bf8231081e13ac5fc863314b62acc0b5808919ba217c1ce8d4f06560c6c11383bc8083256c4ac8041029a254c4a7894907ea20a43ce84cf02c6013c1d181d712aa242c2df862b0f0a16d44a682ed0821013e4a489530f3a2564414816307ea01040a688e3084225540348949129e25641fa89530f3a20a40b1804111c6255417e8c81092611bc232814d0842353c69f8c9515c2078c5db809712762bdc06288810aae332c0c9804f129a2dac1ca80630b260a540828183179e2fe41908225035a223c044801f139a33fc1ce406992a201a41c7404f9292254c4a7890b119a25641fa8041027214544ac804107060fd42a9871f109e25244a789530926063c1b0804f015a046c4a9894908f601b2027c1e90d560a72020c95b12b201044aa8379009e08fc4a7894912a6124c1fa8b4705ce20a43ce84cf145e2c7c4a6833d0d720c94096406d893a038a020c95b12a6155c4a4894f05fa320457081e3176e025c49d8af7018a22040c9865900da25341ca8b7f05f215f428f82af19962dac0dd834b0112124c35c890b0aea12f45e78959009e08fc1fa879d071623e40208063004222ec5fc850f049a102432689cd05c60bbc0bb8855011a1b0a0bbc46512b2353c342817f040e05c41668a911a7e2d1c4398aaa80db256c027895900da0fe40688953129e242c4a4849314d220a43ce83f10d7d038e194826280db254c4978948809f) (q (ReplayFast.packedGroup 6 0x20bc21a84fa807301044a881f112b208fc4a4828104f20a0c5ac80d70a761272014c95f0dbe0e1458b4003976e2f3c57080050c56079440281e3012e22044a8895901a2004c176895502ae252426782f31a9e119469f8193129e0b6442282a7060e0b4c0148ae103c62edc04b80050c5607944408193179e201416c82a705a625640098955129225440c784cf02820e0c1798d4f047e119469f804d199a01044a78003089210ec0fa86d719022fe40e982af053e07a467f834b055a0854220840908ee06a40ce839c805310c436f81e70e2e0c3448b891119fe00a441783cb0ec2235446d8144805301346668041129e25646408039055e06c459d834b01120e7466e885e802725540098057129e25544ac8005047e28bc4a68029008208644a486b9002608f41cc808d04e210943c380bd09220c1419d831f0ac9005e45d81be8027005c420871f002601044a8818f0e5e2564002823f12aa253c4a488f1133a2d142c489b5041200a407d86eb095500a64a486b912b210e41f686030e1d005e0028a2f1299004e020819b12a100164aa8959000a254400982f300ad004e014830f000a25444aa805711e6004c4a4894f000a25444e7891d10821c7c4aa8041011a0cac2c6838d03b622cc2028743027a005c36f40298082253c4ac80130432252435c800512a2273c48e871f12aa050c0a0815502a62514182838d11e2015c2c6833b0b59005e0c8836a802700144a8895512b2004c1798056802725344ac8141070600144a889550082015c0a7830f048a090c1958231080900164ac800510821c7c0834005929e256404189490d72013c1798d4f05fe0bb438f8955009a333457081e3176e064c04b801316d6080c4408005029a050c4b78b7f06aa07e42be88f11556015c4a284811902153428f8431179e00a4112808900c6007c5fc83cd171e116a002c04f12b20c0400980051292133c00b82ff067e0164478401f992a0f0c447801e80c725542328d3f12b206a40314059929e2564027894908b6020c4aa81ef0082086435c818f0e3e14dc02c89490d7210e403c80cf0b5e173a02cc059079a2e3a014c805192a2bf42b48a7502d62cb43168b3a802f23c44a48013000a253c4aa804f05da256417984cf031e020c020821903de005c4ac82f305da210438f8949060e00a436f85e7167e140200bc94f12921ae4420871f002e2b5c29a88dd1046037a002c949099e2b840f18bb7012e2dac1018881129e256404186b9009e0bcc6a7830105fe063c64a895516fe15f405288f100ae12046408bcf0a9a15a453a800503e20cfc1e68b5500b22a3c330406385761a1466e817f19c2081c17183e480b30bb4420871f129e252424380690c4e02bc02c400595c2078c5db8193012e080c440894f16fe12042a68569044a25542328d3f009a33344ac894915ee045449d800517f208e40b58cff00c5020e478808280c73254031408381061d1c420871f0eea116a041c0131299018e15b8afb008f06a4019c19d0739004e4a78955031e013c176895905e605041c1876300c629ac4a484cf06020bfc0208aab00ae020c48f809f02ea05cc29e84b10026210438f845300f214dc1e6833f0d81004e01980470025027e4ac804f05e6255402b814107061d8c1768aab071a253c0c780631292133c18082ff10821c7c020891f013e244448b838d10821c7c4a484c108a602b43cb87430a6e121c3c9876d038220c41e6858912ce0cfc093409f806607c454489ef079a26d403481c1171e2a3c16b86ff08ba0ecc21b88e504d611c4147807b02b5020e4ac82f305da0e34420871f129e229c2c489b500f203ea009c01308e101e6420871f129213040568487151d01a64ac894905c2131425080288067210438f895912920c1c22d86e90052079c3c8858916b200cc5c740639292133c0f486ab0caa074c0fa838d08b6140456080750956111200bc0ab002d013e0208959031e1cbc420871f12aa0e3447886f106ca2d142c489b5041203a454784aa809b256402683f512b501364ad88f112922564027814102860534020894f129a086435c809102aa054c182804d05ce0f445bd879d0e3e2104031889512b1018e0348950809f01344a4804f0e8e1f42026c04d12aa25244ac8063028225341ca895103e2253c24986b90a4206444858041043212f40a180910f3a1c7c42088f10de20d941948479075615e439780e70051018e4a7895500f2018c0418949092601341ca89510d72242c0208959043207c429081910f3a210436c8a6d074a072c0508471169a101412b87bb07cd01e64a487470fa1018e4ac894d0706253c4aa890b009a1e744a4882909260104031813f069e0da41b388f300ba0bb417f830108e22aac10e82a3055627bc1188a59001a1704319832912a212c405a891d0b1a28543df406392b225341c1894f12aa242c026879d129220a4249871f10821d8c1b48367029e017417682ff060208744f78a590f6e0ca406681e90d56073c031406d83d21aac32a406380ae2542026c95b12b201044a7806302aa054c1828b23112a01344ac8063029a050c4a78b2312b201043b986f112aa08644a484cf06f61e74414849306ca23c413a840706061cba031cae103c62edc04b8af7129224ec06288810326253c026850919021964267837b10521cac20786b90f3a) (ReplayFast.packedGroup 6 0x2dac4a9818f080a0f741f0855b047e0204666830f06ce26a41c9837f03e200e407b8af70085001e0038032808719c411c807b0562211a020c95b07ea0b9c44a8297053225bc297400d91e2256c0c783f506f20b9c10d8405123e1c7c006402b84621244015400f92b60fd441280410086003c0ac4043929a0d6c3ce812e8083003c4aa87071216256c1fa801112a2010400781588083253401d8383028225742bb810b008208fc128858d04ae2dd417682ff06020c0c3db81d5049607d40c8815e808325340a0838312a22554383890b07ea1b7422d884900820bb417f8301045e092c122819104a21edc07986e50c3501061298366803b0fd43c7400f81062c8c374823f12b60fd4173818f0f3a0de44128011001e23dc58f894d11e60cf400e88451036010453b809103ea0694368851d030a1cf402183428123253421e86031076016602c894c8113122c1e684ef01f2253400a85a90d52237c4da8a6d00c60744044858f0e62076419c85d3066502264a6801503a21aa453685db0d4900ce4ac853f05ca00ca041c8410e7620943ce881c8103256c17980b280ff21140fc8255014613ea03ec8490c2d01ee4ac8d4f08ca0e72027c84512a203c4088804e80f33334002407190de1572036c1e7101e0652034c5ff0aea020403e86df0b06169427288df0dde18bc31a85630269011e530804680c726d42f584fa80c313940764059887a27c2028c8df03ce230c21e816d00a2025427586dd0455014646f85750992182c2cf81430399013e4a884f103fa0d32018c199032e070c018404d8dba09ba023c4a3012a07c40c783a50e7a050c4624041910e247c397840c807f256c0c782e7112a101414c8297033e202a002c2af000900e615e82c303d5003e0ee81410f82003c0e782e908e900b61428b7f129a2dac2be8b3915dd0046008895a804f2edc402401389ea004a00ec4eb13cd006657b8b3915c6131c30a801908822bdc57e801d00c1004e48686128007256400183f512b5000e4ad8041129e25644a4800306f20f4410d82e716f6009c009823f0b1a10ac517885508be2c7c4a6815502a61ae410c830501221d044b18aa904520dac52282fa8027253c38f895900060b9c02083d116f6086c1bc801311e20e340168747048a090c077823112c610143d78299075a25bc538832b06d900b60138949129e273c020800312b20b9c1e88b7b071a00b44a682190d7223c42c680130e3e086c1bc8b1f0a5e0dbc048815502a60c143a0841306d60cac15a82fa805b0e34478858d0e3e256417383d116f6086c1bc88d10e8e09141218231005a08c409d402d94e2229c0958396804f01044ac895100060b9c1bc801308be05540a98aa8802725640208003031e0b9c1e88b7b04360de438f88f100261d1c00640138082000c4ac82e70a5e05540a98aa8801b0b9c1e88401041a1ebc53883968007000c4ac801305e6015c4aa40058ce20d2c20b40038082001401c8cff12a207c44ac801305fe0c045db8bcf15c2000c5b58203100a078c04b8881129e25344a486b9031e0bcc6a782ed047e25542328d3f009a33340c980a519021964023800d029a050c4b782bf044601ec15382af19ba19c41ce885f06962cec5f18be500422664341871711e200a2006c951007207c44ac801305fe0c044f78041129e000c4a6821912921ae40c782f305da001411f8955067e0f342d4802701360e0449a859b007e178c2ec814b1632284418281f900f6003453f811f038201c438e83b10baa2912013c9550006253c4a480a519022b840f18bb7012e2dac1018881032619645e78805057e0a9c157804112b2001411f894d00260bfc01c895106020cfc2d482230d72011c67f89ef031e0bcc6a782ed0012013c59d8be317ca2bac25a8999036219ec38b8a7f005a0c4c1dc830d060a003448f8027074200fc36182c6809f25542328d3f009a33344ac834b01120e7466e885e808f2d544a28143067d00e657081e3176e025c0018b6b040622040c98bcf100a051c15382d31292133c49d8af70082253c4ac894d04321ae44a88013000a08fc69f8955009a3334052857d19020abc01c814d02860d645bf805106960ab467f8047021e143c5fc8be317ca2bac25a80090cf60b1c1dc803f0702173c04e88dd1515011e232895905e6353c0268ccd129e25240528c81008d00e64aa80391292133c42283070dbe000c4a780a519022f3c5db8b6b028e2b8414a8203008225644a682190d72004c1798d4f05da00142328d3f009e2dfc27c809b0b4224044838cdd19fe01645fc85a90dae00242cd8a8b0f8901665db8bcf100a2b840f1809711020a9c0c982d3055e01346668041129e256414f82c506960ab41ce8233008d013e4a7801312b20bcc001894d007225245db8bcf15c22dac101880503c6025c4408147054e064c1698955014a3204157857d12762bdc6a784651a7e0134666805106960ab467f80470a1e00842188089073a337442f4047881211dc0234039800625242678041129e25644a682190d72004c176800500fa01fc21c843b03e620c441189490a6a253421c86b912b208fc4aa8603038a0e04224870f04ce235c37186d10805000e4a8818f12b2004c18082ff000a2554020894f1292050406884cf000627bc19f806d027e0f34238830503f201ec00680710072)))) (q (q (ReplayFast.packedGroup 6 0x1eec392401d81aa0abc008857d15ee0a1419082ad08ca353c67f8c9511e221244478aab0e3e337401985fd149210c40028ccd0f3a02a200dc3f5087e0cfa009c95b001a0bcc173805712a9003e008800f12b60fd400682ff060211d44a8835b16fe2dac11a894d0afa0efc01482f305ce255469f800719022fe40088b7f16d608d44a6857d077e0a6c4b58ccb01aa2c4c4a984651a9e256c1fa8cff0aae1e740108cdd0009003e4ad800d05e60b9c02b8954801b001c4ad83f5001e004c4a6803b0282021c006895b002625343e7801c801b25440c7800d0036101411f828716b1004e4ad8007001e004c4a883f5031e1014006803715ee156c11f891f19ba02046a78bcf002215f464080d517f233fc5bf8a2f16d608d4340829b12d62c4c157802708ca010c4ad83f506f20b4429781531551010e69f8b3906420ab401984770e3e2d1402f8589151e2edc01fc01116fe2bdc59c80811a9e035467f8019030e2a6403c4037847e063c16583f5012a0e9c0f889310f060e9439e81e1050e050c4b7820f04d609a401e85aa804f256c1fa895506fa0eda006c00f12b60fd40c78405123e02040038027001a2552013c8f10e3e21041c6818f07ea0d945a28589136a0e5c3ef8a8f095500364ad83f506f2003416888950e8e0a5c14c8a84803f00dc14580448027256c00783f51646020401f805712a9003e4ad83f5001e004c517894c8027256c00f8011001e254c3ce8ccb000e32041fa8bf919fe28bc5b582350d0200a4021895b003e25440c783f5001e08fc297815502a63374531839f072623cc3588d4f00220de458f83c9000e085c5fc8b7f145e2dac11a8681053625ac5898bcf12a6155c6658c8101aa33fc13f8279043a0844542847503f21e0c02d8265007a00dc48d80271082063c3ce801111820d4c03b86030af628ec22982b9082a200c2c485790dc606245958012804f009c0fc871f0f3a1b641858b7b168a160c2c481790f95009e6a08005004e296a021c9550aea242c0108d3f12b60fd44aa823f0f3a010c1cc865d011a2e2c2d08571113a226444d88410af60d8a021c4650aae03545fc8b7f12b60fd45178b6b046a1a0414d896b1626353c66e80048043254c485801116d608d434089510afa2dfc1908a5b167212045f18be500422bdc5718683012a07c424988cd0d720dc40f38a21128900a65e78028808324743ce86dd108a02141a8401f8022210400789530f3a007c4aa823f12b60fd402b839917162474478801707e628da00fc0110f9e003c11f8953000e256c1fa83790a5e298c58f815504fe08441188042801f256c1fa8011003e253401d8383028215dc007801f129a256c3e7801c801f25440c7835b14c226a40fa800e803f23c45db801e80532edc402401f80222dfc13e80291a7e25544ad805112a2063c5e78cdd1082254c3ce85571996001c64083f517f233fc38f8465008201ec0fa89a902822dac11a868100ca2014160828d0ce2217c17a8a0b040a05fc0458171059a07ec4b88ce1003e2ce4240852315c61f3419e87770d7225140644041831e050c4d481f503e20102014c8f119fe33744a9855700222dfc0288bb704fa25440348b6b046a01945fc8ccb000e32045e78681100a0a3442f82c10ce20de44ad83f500da020c0fa895b07ea25440c789a902a605541bc806d10821c7c014857b01de13045208589151e040424b40298e3e0e344ad83f512a2063c4d4815306f201b41e4884112a61e7419e832907ce1f9c2bc83c50962014c04c83230f9a298c0d0802880a7256c4a8818f09621c7c1fa89a902a61e0c02981a113fe041a029c95b12a2063c258853d034e014c0918125036a00a40ff80e70365020e4ad807a8053353c38f837912b6063c207839d1a8211f41858029092e1bac0fc832280f7004451d8951031e21044a9879d0e3e09b419483e70fce010425881f1162e2822036cb1f0e8e1982034c95b07ea23442f44051802208ea021c0d90f3a247407588f108f2082440a83f30652192432281f50ade1cf430c404188b621041c6842900ea070448684ab0a4900e60f6865708ba0e442c38376801f116c275814112b60fd41878b2711e60a44005c45b10921d1c08389d70e2a2e22003c73b12b60fd4003894d0282002c17f830104961dca005c0070dd225344ad83f5145d001e0078ccd12a6256c1fa8bf919fe00445bf857d164602046a786e9047e156c02089551a7e237c66e803905da0bfc18083cb08ea0d6c5b580a5046a2b8c34080cb001612041dd8b1304b2001c24583f509ca063c00b81db00a21eb42418620800f2f3c19082c9000e050c4b78091074e2bdc03485410862010a003cbf900222dfc4aa80a515c6002c2be8b6b046a1a04065848107762c4c12c82c908ea237c1e584651a7e256c0c78cff067e073457b8bb70c16131c034843d056215044cc8006807300444a9823f00822554040848b19ba11944ad83f509ca237c69f855b1a9e08642be8bf919fe2dfc5178b6b014a08d457186810196002c24083bb1626096401c895b07ea063c202895511be005c56e819f1352050c0aa81530126024418281c11696137c0364039979e0c841648039028605540a98091060a2edc5a582bf04ae1d643818a730eca079c4cc870d134a110457b82b1000d00e65fc800b04b20b244ad83f5145e) (q (ReplayFast.packedGroup 6 0x3204144893d14ba12c40d881ab167606bc00284bd0542333200ec011000e16a4006895b001e002c4ac823f00322c8c0c783f50e5e10141ee83e104321aa4165845f061e2d341bf83750b561f5442285a9006a1b5c273845b05261c7c07f82790502297427e8133017602fc03082dd054a098200ac1f904aa12c424d89b50689004e01a895907ea0b2c0ee803b145e040c009803b108a08fc0f6865708ba09dc259801516b1004e238806b04aa004c1844015895613ea006c95b001e256410c80070d5216a4591818f001608fc00c83cd006a0fd416583a714c200742388405123e0f841ee800d11e610ac51381df0f720dfc1ba81b90faa000410782970452037402f8a0701710036591800f12b625641fa818f074e002c00e84710022001c2d486d714ee0cf42188a6116d608d43408bb7047e0064202891f002e2f3c4028015190233745bf827d1102006c69f81f1079a11946a784e7009633fc22d80330e3e0c74666805f0c0e2a3c00681b113d2001459d82bf15c6096c4ce818b083d005e00485a90dae29dc354861d02a221b4257818d002e297c332866b0e2e23a4492854b12cd006600c8b228017256400880070dae139c007895b08b6212401a88f10042002c00385a9002223c422d8075000e0d1c42486d709ce19841c6871f151e29b44da877712da08dc069815d0985002e4a681dd007629841c1814100aa1264072860d1606002c0128b590f22239a010c01111e2001c01a845b0dae003c16589510fa60b7c274823b0b1a050c4a685f3115e077401d806f07f5007e4ad823d012a0b2c4ac801f07ea0bcc1a7823f073200ac5cb8271129a10943dc8a4d080a0dfc1ba86a9043206e403587d507be0f6c010402992b625641fa892d129a086435482f30b6e007c04089510c3a065c0e181b704620c141b3830f169a1b2c2d587d5064e052417540279082004436981ed0cae00e422e806700e613b43d684ad0bea127c461813107a9008606e80c0803f256c4ac82f307ea255410d83d106f224e4010852f061e007c14c8ab08043256c1fa815502a6070c089401f92b6256417983f5048a090c4b78231061e0c642024015800e00441e6895b001e29844a6821907ea011c24580f9011213bc34983cd129a1aa42d488df172a0054415868700b200843a587590ea626d400f86df08c21c5c1ff87f90671008600a8062802f16a430e86d3002e00a200ec0490cad006e4ad895907ea0b9c2978895052e25ba00cc95912b625541738026801f256c00d8953000e00444ac83f5001e25345308383028200641798271125a1e7418787470c9623cc010401991e2004400389590036256c007894d14c21b5c2738383007605040ee8161021612644a980191216007417682e705fe0c041818475006e040c3ce884500122aac02e821d04ae175c05b87f30fae02c40e381a3103100de2738114803b1b5c273895907ea28bc593800b08b61832007c8f1003200744ac823f000e00441e689530f3a16a448586d914ce210427786d708b61aec25d800f0f9a002418e8a8f0e6a11f4230844b007a1bd4061403390821e742d4826d14760ca42bc847907820e442fc8911122e0cbc302833480531634038401f83ce230c3aa401d8032001c4a983cd0db20e3423581c08033256c4ac83f50036254c003801112aa0b9c3ce8019129a29844688a690e8e139c36b88490c9623c43508aa48033254c4ac801b000e255400c801112b6063c17383f50f3a0de4478845f037a16a4420801d0fde1fcc20f401d8af22bfa00cc95b12aa23c400385a9003201ec36b401992b6256417383f50036254c00380110da600744a68a6111a229a43a384e70032116c42488f100fa1a84501401d8022001c2d4895311e2010200dc011000e006c4a685a912a21b4c4a988f110de26dc06c818c8037256400d8953003e006c0a0838312b60fd401d81dd000e25444a98011012a0d74308879d003a0bcc1a7814f06da1d1c47988410392118435b80b901ea038405380290d4216cc34f83ae8053280c229832903ce1c1404740218d420d0200fc95105e2242c4ad83f50022001c369861d05be16341e686e5047e29a4517825105da08b40e086fd0f6e007c2d489850acd007e1c1803b03ba00444ae849902160c0c0af401d80ae254200dc951000e006c4a9800712aa283401d81dd12b60b9c1fa88d10e8e1e74517884108c21adc07a81c9017205041c1836d11e600441ae895101c2029c00e86a11406114c2a1401d800e283401d81dd12b60b9c1fa88d10e8e118435b80f502820e0c1b688f3145e254400888130d3e280c22985428037139c3e440198c7e2342003c00712b1004e43380c0801f180c2dd400d81b6007a003c00719020354008895b001a0bfc180800f0026254400d8af7050a2dfc159896b07ea11d41ad894d0afa2dac59c8bcf005a15a41578bf906420ab410c818f05e60b9c4aa84651a9e34fc1768cff003a156c66e803308ee23c422d8019028625bc0c48255096200846668005176e061a00cc95b001a0bfc180800f0026254400d8011000e32041fa847506b625342be8af7050a2fe45bf8b6b16720c8467f82f31a9e0b9c4aa84651a7e0acc4b58bcf005a15a4176801d055a156c06a82af19ba00cc22d8477108a0fa45db8adb007e00641988a8e80431e7420583870fda) (ReplayFast.packedGroup 4 0xd41fa82cb0b521aa410c800d108a004c00082ed05ce002400b829904aa01fc00a84b1123e224425983a10bae177c361821d106e251a00bc8f312b60bfc17382ed108a004400385a90dae29dc00782190d520f341fa84e708e225bc0f68657101226d422e825f02d212cc07285a3095614340f3400992b6256400082e705da0034003800f001608fc00c8b23031e00d400b8011000e16a419e884500121b5c53b895b001e08641e684e703da195c4da845d063a1f1425980e50312181425586df03ce070438b81670dee1f6420c84d702fa0ffa00bc47104aa12c45c94005929a2984009400192b6001c007800b12b208fc00c83cd1646063c006801309ce1b5c2d4884504321aa401a83f50596101439783e107ba0054000842b144e077c1bf83750b5606e43ea81d10bbe1f1452e84fd0171000600880070b521b5c53b833d086225644ad83f50016003c11f8019001a2c8c0c7872f000221142d486d714ee08fc27381ed0cae008c22e8a270966039419e84ab0dbe079c3758a3080030f340098af709ce211400b8bcf005a2dfc5b58b390afa0a1415983bb0a3e10141ee83e119ba08643548465006a353c165804b19fe006c69f801d02a606f40dc896f060a0004107820b04522edc4d58b4b148a017c57e83cf0b22070427284550936))) (q (ReplayFast.packedGroup 3 0x139c22d8849006a0014003801109ce256400780010102254430e8827124e249422d86d70b521c8c424895b05e60fd425784730012004400780070dae2564000808112a218742d4804d08b61c8c2738827124a249c239800b01022544257845b12b60bcc1fa8747048a090c118840516e60c5c1b5866b10ca0974265802f07d5002e01a895b05e60fd40e18029076a009a004c40516e60c5c1b5866b10ca09740bd83f707d500164a681dd007624b40a087f5048a090c187811d0e5a1c4c1ae87c908e611ec063400192b625640078007001608fc00c83cd1646063c002895b1646063c003800f12b2002c11f8019079a) (q (ReplayFast.packedGroup 1 0x1b5c273800f12b625641fa800101020bcc4a8861d000a007c1cc803106ba12bc2028b73009e0c5a002c959001e0004040895112b60bcc1fa80070dae) (ReplayFast.packedGroup 0 0x4a78003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048008808000000080008000000000000000044020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048008808000000080008000000000000000044020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048008808000000080008000000000000000044020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 90, 159, 175, 207, 215, 219, 231, 234, 242] 0x4048008808000000080008000000000000000044020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)

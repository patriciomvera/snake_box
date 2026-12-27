import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21a433849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x102dfe260)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219422825) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e43b869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf5de4258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdc5b124a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b859)) (.fork (leaf 0xe619431843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2582b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd55a3246)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1a433847) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10a139) (leaf 0xc658523e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1bc3384f) (leaf 0x148689288))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe0dba372)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea39471865)) (.fork (leaf 0xe21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd1d9c244)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x105603262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdedb624c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644b889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x110e1a268)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe61ac31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb9d6c236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a864))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133836)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x12620c09803)) (.fork (leaf 0x13623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xffdf825e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61dc39833) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13683c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21d439835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x129822)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x103153) (leaf 0x103e00260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1b43282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1348b8)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 23 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b859)) (.fork (leaf 0xd619c31823) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124818)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc7d8830e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x15226444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfedf625e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3545a895)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114e2226a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xce19431823) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d432855) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a8a4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d21a432849) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x123816)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x5b036)) (.fork (leaf 0x14622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xde1ac3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb836e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63746d85b)) (.fork (leaf 0xea1b434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf3de0258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ce12422)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1308b0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394668c5)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe7dc8250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21c434867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xced96242)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1035ff260)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12d8aa)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde19c27847)) (.fork (leaf 0x111195) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe61ac33863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6d66234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeedd63aa)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4346)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x109e0c264)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758723e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15224444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12f8ae)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11462126a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe619c32863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21a432849) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x4f01e)) (.fork (leaf 0x20220438841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc35867) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b736c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b268)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ca1d432863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbbd702de)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xee1cc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12c828)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10c611266)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x116e2626c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021842e859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d439835) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe95cb252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x1d21a433849) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd0d9a244)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x131832)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0x102a03) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10616d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12681c)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x109159) (leaf 0x110619268)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a899)) (.fork (leaf 0xe619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a2644a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120810)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1922a444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61d439853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11562326a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd619431843) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0xf21d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea394628a5)) (.fork (leaf 0xde1b43584b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd45a1246)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xd219c31847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x102139) (leaf 0x11f80e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfc5f13e0)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xde1ac2782f) (leaf 0x144858))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b9370)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xda1a432825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10d613424)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121892)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x15a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba354668c5)) (leaf 0x17a2844e895))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c738c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202384688a1)) (.fork (leaf 0xe21a433829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1021e43b839) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1942a845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe619431823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6565234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3182b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1a433827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12f82e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xde19c2782f) (leaf 0x148689510))) (.fork (.fork (leaf 0x102145) (leaf 0x12781e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345688d)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd619c32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xeadce252)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfadee25c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023c4688b1)) (.fork (leaf 0xe21bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b724c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1722644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe61ac31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba56d236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf25dd256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe21b435865) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd95ab248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1338b6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xca58d240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c151) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10aa13) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1d439855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1298a2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122894)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc157b2f4)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x144681286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1c61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x112a23)) (.fork (leaf 0xf21dc39867) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfedf63ea)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e22442)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d432835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x123896)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x107607262)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc4d82302)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6704e)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1bc3584f) (leaf 0x146685508))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbd5732e4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf45e1258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10d613266)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219c32849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121812)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x101dfc260)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c63897)) (.fork (leaf 0xfe17c2781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d439855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc838e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1035ff3fc)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda19422825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf75e725a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da1b43584d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x134838)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b899)) (.fork (leaf 0xd619c31843) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11b806)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd65a5348)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x109e0c416)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xce18c23827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758730c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfe5f525e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1021c436851) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe25bd24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114621440)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce19431843) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12a824)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x16224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc3d802fe)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x5702e)) (.fork (leaf 0x12622c41803) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0xde1ac3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdfdb824c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ca19431825) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbc5712e0)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c8a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21b43582d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcb58f240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x19623c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1622bc568ab)) (leaf 0x11219b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021842c821) (leaf 0x138840))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1cc32855) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39471865)) (.fork (leaf 0x1d21a433829) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd159b244)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1318b2)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3345686d)) (.fork (leaf 0xe21bc35867) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12689c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110619430)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xf21dc33837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1ba3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x120890)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11620c05803)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xff5f73ec)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c5d89b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd619431823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0xde1b43582b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108139) (leaf 0x11f88e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfcdf225c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ca1b434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f4768bd)) (.fork (leaf 0x106a0b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239454869)) (.fork (leaf 0x1da1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb035e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcd593242)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce27aecf5d16653ece7ae8b309f633d745974faf9eba2cb27d6cf5d16553d3e7a78b149f573d3c5894fa99e9e2c427d3cf4f161d3e967a78b0c9f473db45824fa19eb62aca7cfcf5b15613e767ad8aae9f373d6c5564f999ece2a427b0cf6115013e5e7b08a7e9ec73d8c5394f579ec629c2750ca631d423d5c52a4f959d4229427c9c9510f113e464a685c29f1f253c0b74f8d9296054a7c5c94f01453e264a580489f0f24342de86da9f0b0c242574f838d1618cc33a4e399c723ca27c0cf330b6a16aa7bfc11512a93df660e8f37183d3dee37786f10de61bd47978f798faa1f644b64f778382255a7bac08700f93dce0d986769ee319d44ef86729ea72a245458f4d8b7e025c4ae4f4f96123cd45854f5d964e2ca47accf590c8605b44ac4f5982d6255a7aacb1713362c627a8cb43168a3d7e0d1866112ad3d9659a8f3d166d3dbe57b8af5159a265c5674f6d9eda2b945794f6d9eda3dbc7ad8ab51ed22a9c7b28a971ec22a1c7af8f511eaa3d647ae8f4f1e9a37746ed8a169e9b3d345124f4f9e9e28ca7aecf5d14793d667ac8a4a9eab3d5452d4f519ea229aa7afcf5f14f13dbe7ad8f691ece3d847b18ac915962adc55c8ab315462a9454c8a93150229cc7b78f571ea6294c52a8a4f14863a8c5204f6f94c6297408389549edb3d6c7b48f6715be2b845668acf1ed62b145598aa515222a244c58a8a9ed72b3c5668ab713262ae2750cea1147e3cc45204ea19ea6290a7adcaa91e762aaa7b4cf671eca2a527b3cf671ed23d6c7ab8f5314ca299c52f8a5314aa293c5218ea114813da67b18a749ecf3d845414f659eca3d8c7af8a769ecb3d845424f6394da3ce45374f6194f63ccc53e4f5f9ea23d6c5344f519eaa3d4452c4f559eb23d545244f599eba3d6451d4f5d9eba3d7c6ed8dd914293d7e7a68a229ebb3d3c5184f5b9ea23d5c52b4f519eaa3d445234f559eb23d5451c4f599eb23d6c6ec8dd714253d6e7a68a209eb33d3c5174f579ea23d4c5224f519eaa3d4451b4f559eaa3d5c6eb8dd514213d5e7a68a1e9eab3d3c5164f539ea228d47a98f551ba637445064f559e9a286a7a9cf4f14513d467a88f531baa374c5074f539e9a28727a8ca2b1e9f253c5134f4d929628627a5c00913ba002a7a4c00913b6002a7a3c00913b2002a7a2c00913ae002a7a1c009139a002a7a0c009137a002a79fc00512fa001a79ec00512f6001a79dc00512f2001a79cc00512ee001a79bc00112ea000a79ac00112e6000a799c00112e2000a798c00112de000a797c951129a25a2796c94f1296259a795c94d12a22592794c94b129e258a793c00b12920022792c00b128e0022791c94300153c8649f800a9e3f24f40054f1d91a6002a78dc8d100153c66441800a9e2f22040054f158f3e001a789c79d000d3c463cd80069e1f1e640034f0d8f2e001a785c795000d3c263c980069e0f1e440034f058f1e001a781c78d000d3c063b580029dff1da40014efd8ece000a77dc76500053be63b180029def1d7c0054ef58eba002a779c657000d3bc632a80069ddf194c0034eed8ca2001a775c64f000d3ba632680069dcf192c0034ee58c92001a771c647000d3b8632280069dbf189c0014edd8c4a000a76dc62300053b6631080029daf187c0014ed58c3a000a769c5e1000d3b462ef80069d9f17740034ecd8bb6001a765c5d9000d3b262eb80069d8f17540034ec58ba6001a761c5d1000d3b062e780069d7f16a40014ebd8b4e000a75dc5a500053ae62d180029d6f167c0034eb58b3a001a759c59b000d3ac62cc80069d5f165c0034ead8b2a001a755c57900053aa62bb80029d4f15d40014ea58ae6000a751c57100053a862b780029d3f001c2b680049d3b001c2b580049d37001c2b480049d33001c2b380049d2f001c2b280049d2b001c2b180049d27000c2b080009d23000c2af80009d1f000c2ae80009d1b000c2ad80009d17000c2ac80009d13000c2ab80009d0f00242aa800a9d0b15440044e838a920022740c547001139fe2a280089cfb150c0044e7b8a82002273cc4e7001139de20780089ceb10340044e7386020012738c2ff000939be17e80049cdb0bec0024e6b85f20012734c2f70009399e17a80049ccb0bcc0024e6385e20012730c2ef0009397e16380009cbb0b140004e5b8586000272cc2c10001395e15f80009cab0af40004e5385760022728c2b90011393e15b80089c9b061c0024e4b830a0012724c1830009391e0c080049c8b05fc0024e4382fa0012720c17b000938fe0bc80049c7b05dc0024e3b82ea001271cc139000138de09b80009c6b04d40004e3381760012718c0b9000938be05b80049c5b02d40024e2b81660012714c0b10009389e05780049c4b02b40024e2381560012710c0a90009387e03d80009c3b01e40004e1b80ee000270cc0750001385e03980009c2b01c40004e1380da0012708c06b0009383e03480049c1b019c0024e0b80ca0012704c0630009381e03080049c0b017c0024e0380620002700c02f000137fe01680009bfb00ac0004dfb805200026fcc027000137de0028025000d37d60028023000d37ce0028021000d37c6002801f000d37be002801d000d37b6002801b000d37ae0008017000537a600080150005379e00080130005379600080110005378e000800f00053786000800d0005) (q (ReplayFast.packedGroup 6 0x454e54c901b1535454657a8af7229f185c30a8f2ea29b022403e514b8f4621ac2c187c2a29323dc4b04e3d92ae070471e81c4a28f107416a845aa28b21ac2c687a10f85450e3be87f6a283161c33b4f0392be3c2478188a4a27f44c446b8500a27b16dc36d513b9aa6124c6aa51399aa612146aa51378fea257289ac8ef12c144ce11f89589f0b135c7c251318a2644be893895ea25b13f44b0512b92b63f247968051204944a602b8348a24f242c28b8960a24b07ac0f68f28a24712d4260896aa243184c4a9511f8486052410e511d9fb63cb402280f8a23707f40d482a304ed446628e82470431445e0f6807ca22b090c0f5813f0439444e4af84bd083a1142888c95f082e443e229910d88f611f4796510b819203347945109886610c47945107896e130c4b5510592b60d3c1a9898512a9440e3e987dd1e5d44064ae877f10c2241c87b50ff863a256a87ecf3f1d063a0418150fb92ba1fcc50387f4a1f338fc726846ea1ef1fbc4ae50f58a1e106c28150f3914e257a878c243047943be11a823b1c7e43b61228f2ca1d7024407750e990ae27bc42c50e78d3625b2872c217130e086a871c14b2065438625689c9094d437e4af847d0296115a86ec05d12b5436e08d8f2f1e7e3f6a86cc6190c3625b286bc5b30c1d435635486a712d9434e4ab895b20fa137482883490382398c868ce3d1e59433e491900912b1433635f86bd21971e8479550c98f42214a863c5e510a5412e6ce8d9f2096243c4ae50c58dfe1be44b650c39056209479750c18a4a0eb26fece0d1bfe37e46fe9024a17f0d344ad50bd96fa2e4a85dcbc704922f2285cc7730fe942de3bc8f2ea15f04644aa4dfd9bfa37fc857896112b642d6212903189ae1292858c7f712b940a620d90289bf7109482bc4d90949426e40989eb102142ae3b78f2f0b92202a857d0af2156426c4ac9057006e00e401a89531c1600ec6fe8dff1bf237ec798895502361d6c85885cb206242cc795895b10d61e843e1877520da257a859c68b0cb618ac33950b192b2248c31f86e30dca405c3638eeb04f21d2481890349e1b190437150af9bfa37fc81889552136256401c803512a600ec79c892312b6102443590af0b923cbc8378f0d1025417e2d690269e1b3c3482f50af92b6248c7068dff1bf2202c1769066a15b125c4b550ab9c1637ec6fc905712ae42a64aa82a50235429e4ac8ee320d21baa852c62f0c51426e6fd8df91c16415c84d50a3894a2744254506d89ae41b2850cd871e8a362284fc9b504f142763178f2aa1372554151811aa133255484bc2ab0235425608d8954a0af38346ff8df920ae4092849cf2f0ef21fda848c75b1efd423e20a895ea11b25544c68114a11723cc50088f6a037406c4aa5089995e3312843cd191e86346a83dcda920f542164aa82a50229420e4e584fea1031bb44ac507f883613ea83ec95b09ba0d32824d0491b6541ee8248db0a0f324d44a25077882a416a83ac501136613e2839cf0f1e261f02838c27b136209da837cf031e0a1f02835c2df20d541b620984a4a0d71e0c4af4ee98ce23ba4337502f9d9a40ba834ceef1dd619b2817d02f1e5d419e4ad84d7069d41967788eed0cd9418e31a8f2ea0c3256c26e834ea0af37f46ff905712c2256c26b8425094940be817905f9e221f0282ec51509f9416e4b08535205141662728172a0af37f401a8dfb12a62554087895b08061024435905504ee26c413d50558bd624e442a502f9d9a40ba829c68b0c5619da828c95709ba3fe2827c68d0d2225b2826cd5308fe3552825cd9d0a4e367a824cdad1e8e36ba771cee11dc619b2823c6cb0d923caa822c959200a248c78386e91dca3cba821c6c50d863caa820c5e50c1d40fe00c80a4a07b080413b503b8396255a81cc9590dda27fc3724ecf9d9e3bac7975037a06a18b43198f2b1e5e1e843b787c2a06b19bc4fb866ca02f405c4ac503388aa270c22b5031919e40444e984a6a05325840f79028a05f3c34797501392a61cdc8095011918e233c808895ea05b1dfc48388a69fc73f8c4ae502b8eea1f0a814c51109fd409e36285e50b5540964ad9023138a0d32811c35112b540863608960a03f3d1c2a5501d82a218ec4af501b813e17344ac5019854a0a0280bc6c1200940563b987c2a027254c43585eb0c1d3e2e4ac85cd1f15404620984aaa01f0c2c1828f28a01b02542e0895ca017257c22884591c8e11ec796500992ae05a426c8f76a00f162c34786769e0f202c783880ea00b256449186e2a0073cd435c862d0c5140060b484689fff24344784ffd8d421a9c7f04ffb851a07d413e4ff9838a255a7fbc92f120a23344a04ff591e625827f9c95301220a340794ff1840e06a413b4fef884a3fb629a84f89fd721ec43e896c9fd314e449489589fc320647f04fe790c621744b64fe586fe0e047944fe39fa61fcc7f0c81d1e5d3f7e4ac8535013a08d27eec5350a6e1ba27edc11d023e3cb27ecc9b90db53f5e48e890d09fd3f564ac823f134208ea7e9c95d0fde3c343f94fd186f20dd47944fcf92a60fd404380ee9f9b0df41bd8f289f97100c20488549f930d5c1ae8f2c9f8f3ccc1d4839900f93f166e78dde9efb3df46144fc39efa309a7e0cf7d18493efe7be8c229f7b3df46104f659eca2d027ddcf65167d3ee67b28b3c9f6f3d9459d4fb59eca) (ReplayFast.packedGroup 6 0x42846c75165a2ca360c8988d78a2cb42846c64f959f2a36048988d769f2b42846c54f579eae457468b4f57a10e348a7cbcf9722ba34527cbd0871a413d4e7a9915d1a213d4e8438d1c9f4f3e9c7a99159188d3d4e8b08c549f4f457c6314faf9f5e3e9c8ac8c449f4f45846294fafa2be31827d8cfb11f5e45646214fafa2c231427d8d15f18bd3ee67dc8fb122b231027d8d161189d3ee68af8c5c9efb3df47dc918b18193ee68b18c1a9f873f0c7dc918b18153ee68b18c189f833f047dc918b18113ee68b18c169f7f3efc7dc918b180d3ee68b18c149f6f3edc7dc8fa9163e3ec27dbcf511695454e8a98fb71f5e3e9c58e51539ea22d227cdcf9b22a63d4c7cb8f571f2a4592942cd7d230235fa941c8890c621ae48f9528192aa10244ad50db92aa406c2e490daa1cf206c40b90e71fc142ae77c90aaa4ff144429488f4a1df43bc4ac4e39895212bc0d58e38a22f3ccc04e9116a4fb3cd40ce8163027549ee145814f04353da60cb8f68a3430f8c8d052799e6616bc2d552779e66021403e51418d1e450293acf33017e027403e527381ba07f415181a90505429679a90a4a1c7257c23e90e2a1e325640ae90f0a4e33cdc1698417059149be79a819b02ca04ea86bc9530bc6435a936c923124a40044ac50279e66409a83ccf4b20f149ae184895aa4d33d6c158526792c2242444388f09fdf3fbc4b050739e1e3c4c7b090729f0317bc35a8f80a4cb25547078e070235498e13c89a704f9423684690aea06740cc4af52619e7602f292fc68312ad49763448956a4b713fc4b0525989f2258292bc50112c149563758958a4a71b9c4ac52518dd22562927c6e512b13d067a08760a49b1a144ab524b8d0e255a924c3ad12b9491e79b876c9e8b3d1446a52459152257a921cf47125949067a4854ea47f03cc4a9523d8c1e254a91dc60d12a548e63088952a46f1fd44ae52358fe225727c7cf591f1d48ce80d894f014148c679b82c8a45f1fcc4ae522d9e721682915cf43110948a6228895ea44f3cd409d522587562572911c3af12b948861d8895ca43f0ed44ae521d9e86104290dc3b312b9486679e8658a42f3ccc03e521581da254a909c0f712a548460778952a41f03c44a9520d81ea254a905cf31006548260e38956a40f3cfc181520588b2257a901c44f12bd480622a895ea3ff114c4af51fd88ae257a8fdcf3d031147e67a284e8a3ef070c4ab51f59e7201ba8f9cf350c5147c611c8958a3df08ec4ac51ed846e25628f5c23d12b147a61a5895aa3cf22ac4af51e5915a257a8f1c8af12bd47867a48940a3bf0d4c4ad51dd8692256a8edc8f312c147667a58944a3af23bc4b051d5914a257a8e9c8f712c1474647a8960a39f23c44b051cd822625528e5c11112a9472627d8960a38f3ccc2d551c59e96154a8e1c481090e25aa8b4c691118619ca7b0ca090f8d3ea67d48f6115fe3dbc580895515ca2ba45699169156e037c55c4f6195ca3d828e0c1e9237f0a8c14151bd99ba430c66f51bb862a0c6c79451b981b6035c79451b792ae06740b18f76a36b21445048854a3672ddc3498b78a05b40b44af51b1883e3ca28d7cf4b0aa546b608b8954a35720b4417896ca35338447965165a2ca29827b0cf6115d9412e8258da2a34f412c6d04f539ea62a328a9d153153946964ae877f10e61fba8a6c0e103e645328d1c219133a08728d0c95d07d6467e3bf87f6a33b0534726821aa33732341af8c8ea29b3ccc1bc914ca3332f1c37b8bc8a32f337440f8cdea32b2f1c37e8bc8a32721ac86488530f463caa8c8c8c70f95463e87f831710a5463634f81e31e5e3cfc796518b98063d6c600518997aa2f5c5e38bc9177626ec5d951878dc625628c2c95301de263c076518385d611ca8c0c4df12b545fe0b48470a2fb10a48bdc4d922e545e60e48956a2ef3d6c3aa895712aa138c02d8f76a2eb059c0b289590eaa255a8b9c4ad138e12928b8c95b060e100c895516f92be0b742928450a2db206c40b896c9fdb3fb44b0516b92a603dc4c080f29d43065c145827e9f4713740c784b09ed716143e14f5b855225527b4c29104f13d9e10482071e5141d683a89609edb065c13c4f9fa03a43927d0c3c1103e25727a7c34f12b53d764af841b097611427b2cf310af53d56646836f191d459e8b38f551eca3d747d58b251e9e3e847cf8f6d1ece3da47ad8b05160e3dac7d18ab9156e2bdc57a8a89151603942fc89529f472a445528fa3156e2bd454c80fb12a93e8e5598aa115622b1c56d8ae515dd3e7e7cf8ac11f463dbc56b4fa19f463dbc7d08adb15e23db45834f559ea22d3a8b3cb6116be459c7aa8b50a2cf3eac5908fb31f763d8e7a88b4c9f573eac7b18f6115e2459c7d08adc9ec72c0c7b08ae515d93d868b38ad915ae3dac8b4cf9d1579459e7ce8f9f15853e767ce916722d23d847b191651d4145a67a98a8ea2cf454c54f516592aa297486e8a5ea2c7303c7a08c10a2c3312479f8c4aa2bf315c87f8c58a2bb343c43f8d0ca26344c44af8d75119235ca898cd73097e35d2825d04b1b3e449c6ce504b92be412c6cf91311b39412e82589609f3336fc7a48dc0a2b7371c7a58dc89f433e7c5638fa122a63da45514f9f9f3e456c7a98f98a2b7454c5504f5395123d4c4a98093151545664ad8c3d05da30ea8abc23512b145565e382591791))) (q (ReplayFast.packedGroup 6 0x42c476690f6a7bb0a7c1539392a7b71e049b553d986320c4c79453d783fa07fc79453d583e207cc79453d3813649829e8ccb519794f3e5bb869916f14f366a1904d259a352c6ae9394a79730ac8358c2ca79334049828d02a78f30ac3c08c2c9da717244078ed324a14e4e23c9392a78b204c763880aa7871dfc45853c185260a244b553bf8c5647ca9dac6ef27694ef64f187c8a01b40342de9210a7772bdc57a813102663cb29dcd1f31e554ede4aa82a523954ed637a896ca767335467453b19d6e3ab492e53af80fe485a9d6cce919f14eae2e58f2aa7530c5c9aa53a7854a4e960d08276a747135c25753a19fc2203a81ec2a320793abe3378eaf0ce94e7e4f88670a73b1a3c338539b9a764e666a58d5ca72f3e847965395a5aa4a6c824929f1f7641ec7d4539388ee25aa970d2e10bed4e463798f2ea71f0a8c4aa538d8cb6197c795538b974a2eea9c4c6ab0cd94e1e3e28a030f8d4e162da91c6a70713649ab53818b761fe29bfc6f30b9249429becf371ecd44864a985890f8a4d2475a89e522414dee2d891c6a6f343cc77691e2a6ef09dc4d1827ca6eb162c3e28eb70ce14dce2bf8f64a6e3256431f86f124a94dbe7798ee724a94db63bf936b8f863ac43e5509392ba3f8c7f085bb21254da67f08f2f0ef248da9b3c19726cb12f4870536392c207d49b0c51523914d7e25e8fa2a6bb25743bf891b21ed4d6e2c688c70f854d664a988710b1a254c2de874324794d5e0d084a4a6ab06849a9c4dd09494d4626884b3095d4d3e4ae8f2f1fc216ec91b534d8e6e4ce2897c529225d4d2e4ae85bb26414d2675a8eb124714d1e4af8639119647929a2c95d123646929a1c0cb019e3ca29a0ceb30cd94cfe8f8899f23dd4cf631b88bf23a94cee39893398cba1caa82bc18f20ad4cde2c18f64a66b19a43338f2aa667064c794533185420a0a997cdfb12ad4cb633286631e554cae2c28f64a653106420b8f28a64f050c992c165244d4c8e4ae85b512364c82852c66321494c864ae877f25f93c3e8f28f0f21e54c7e3ba9246a24f449c28791d0a63b10ac209842512be4c6e48491ce9e9b3d344a953198a2a449c8e751b1883a46c298bc953052e43aa98ac9610a2a07ec896531392ba14540449248a62308141018f28a61f0214908530d885e10b4794530b839e0744796530981224922983c50f0a05449e893852712bd4c161fc887312b94c0e18f83211e514c064f089530b2221b443092110122257297fc88711123caa97ec95d10c243da7fbc4bb08263e127a4c8691e921d147fb52fb92a6484c4c4920ea5f312ec18484aaa5ef023491f4f959aae3e5297acd351a914bce69a8d449ea734a46828f52a5e3338467952ef9972334a976ccb919994bae6498ca6a5d3457c63e52e798d231f28b0cc691905458e8b19160a5132f345f05291979a2f9a7ded287176d3ee65d08bb69f7f2e845de4fa59f4a2e4a7a8cf5116dd462e5aa8b6ea52b3d445b4529996aa2da294bd2972532338a94bd293252e333a949d293252a32ea949d159252632a28acd159231632528acd15f22b231fa8afd15f1f7e3ee47de8c32a2bf457c6354fbfa51e3efc9488bf8a51f4a349478be2a51b4a2c9468bcea5174a1c9458bb8a50f4a1c9448ba2a50f3e949438b949f4b3eb47d28b7e9f5b3d447d68b6a9eeb3ccc6f38fcd1ee93d467da8f5116ad4b966f18de11e62015c8078032a31b1a640f0918ca0bf3ccc2e3905ea5c71d147a4886f119a24644a052e19256171296fc93b0f154b7615a804aa5b7102c1e652d98816029a96bc4e503cd412e27281569f3314fc0aa51318a9a0b8a7cec54d04b93eae7d58f9ca2a73eac574915322622bf27dacfab1f6a3e6457550a1a142412a94ed29d20954a8685092a0a5ab4a7495052d39aa2358a968cd4f1ac54b3e6a88d60a59b353c6b052cb9a5e3502964cd2f1a7d4b1e67e8f56a58b336c67752c399b233ba960ccdb19d94afe66c8ceca57b32bc66352bb9962331295ccc89193d4ade6448ca0a56b322c65052b39f4e31d27becbed1ef94ac65f78f7ca55f2f145ec52ad97862f62955cbc517b54aa65cd8baca2cf459c5c552a7a2ce2e227cecae91f693eae7d58f9d157d3eae55d8ad49f8b36dc7e24fa99b6a3f127d9cdb71b753eee6da8dbaa54b4a945b94f63a54a2dc28b3d2a522ce2dd27dbcfb716b14a969528f631f763ecc7d48fab16454a967db8b5ca5473edc5ad4fc59b723f12824cdab2091412e6cd904aa543366482551a79b2e469a94fcd95234d42866b890a0a53b35bc85051659ada459294dcd6b22c93e566b48f94a2bb359c7ca4f579a163d5a7cbcd091f2d421e683908722ba344a843d0871a3d4a666659297996e4a5665292939922462e63d9159a2be319a7d3cc391f4d3ebe61b8fae9f6330d47d8516198623ee28afcfbd22be45846179159187d45868b08c4ca2bf457c62d4f7d97fe3df27e1cbfd1f853f065fd8fc0a2c72fdc7df4fbda5223ef48b18bf5231630128b1d16318254a465ef928f97964a365da928b973e4a265c8928796f63e965b38fad9ea22d4a7dacafb22a53d468988f511f6a3eb458d8af91f493d467a88b46a2632b9c7cccabb15a13e6e5278f9aa2b729347cd4fc59f8a456c7cc8dc4a2b7456c6e64fc59f8a44c47cc8dc2a263456c6e550a1a14236148988d7aa143) (q (ReplayFast.packedGroup 6 0x4c960ce9324aa7f40748ea553d8d8254ee49188f8a43f257490f8989244554e602d907caa6f21b44295527aa4e257aa40d28129022552a88c9572a2254d64ad895700a6137485f8e1320a154ce028908caa6318cc797552f8f5a43da7a6c0931e9954b6a27952b9e723cb2a94c0511e59549e92289f323c5549602890aeaa470114a3b50b992ba218485c5521828e0852a8fc4d712b554362f585f327ce5432a8ec8872a1d47c64ac91eb131a47c2a8dc05b12a948264ab9209130645e2a8cc1432a2f0a5c10a55158bd6544e4358852aa23016c869550f8f424c7aa86c953008a0fd4906550b8f0e11a2a84c36b12d5541e14d8214aa0b1cec39b9215008a254aa22c95f1e564bfca2255038be217bc86555018f42491aa7fc5eb0be64f9c90954fd9eb64952a7dc05b20c153e61558f76a027254c2c69012a7cf17ac9f38952a9ef4a0478354f582b6064c91354f39efe388c8e554f1818e2552a77c7cb26d63c4479754ed8a7a4742a75d2111c52483aa74c0d12845539e5bb8b7903c2078c7964e45842a391410c54e58242048c4b554e3827e53860ad9226a62b12ec4af8639119619ba83fc9610a1e41fa8b7c95f097645baa6fc96129be10cc98a9108a9bf258428a925b24ae07e47e653159f9a4c52a6ec2ed12b53ed67d58fb528962b8aa6dc5112835536628a9248a9af21b494083cf10b13d4e97f931ea87b2574486943ca72b2574a1c9234a50b4a146a692d3292a4e5294ad3cb16c6456c567929512ae46cc85e53cda50a4f32963d28527294a76942929ca7934f249635463a8c64f247a94f95a50a3e528aed28522b9421e9e49086a5474f2c9515163a78e458a8afd3cb278e456c8af8c829f634f1c7d8528da796456c9468be69f5f4f1c7d752b3a78e4aca7b1d3cb1ec53ede9e58fb69ea3456c9e58f50a54b4f2c9525293a2b64f1c9e5929319994ba68ad93cb278e4ba27ded3cb22b63ef2945d3cb22b64a2a8acd15b27964f1c8ac8ca6a9ab456c9e59294a51f4f2c8ad928ea9a7456c9e5928d17c13e969e5915b1f493eb69e5915b1f593ed69e5915b1f693eae9e5915b1f554a1e9e5915b250e2ef2954d2a725514b5694292d4a1434a1485052a1a50a4a828b2d28522c94a6e942929aa597518c96552c9a8c64b227cbd3c91f2d3d5e9e48cff1ead5346a318d2aa99f518c69654cd8bc6179c79554cb90ee4782835c78120d62572a64c53b09aa101415691c4a98f059c91354c58336067c79454c382d247aaa60c95d1e561dcc87b54bf835206ac79454bda1762f5281dd1410b0e1a3c81d54bba41a25fc91f54b9a46a280c91754b789b205947bb54b59cd63cb2a59c677207727cc33851f7a3ee26a481d54b189ba069425254af92a60f9c01f9210a8772194a1d54ad978e095c5e454ab85da204aa54c95d0122149491254a792c21b0449191d6a94b248ca51c5c9101952861469262a93f407431c821ca93b4bfca338f2aa9370684a4cc2a104fd525e40e8ec3101d52566af8d431a8d524e2c094918e8619baa47cd53289e3552a46c2a3018609f2a45cd531aaa22dc45d8feaa913456c9e58fad217a3e948d98b64a90f13140cb9485894e274c254548386b20d6c4b5548192b60914121912b28ff3f2417491dea8fb024404990f6a8f71e8ca3cc86110a551de4a9920f130e4832a3ac08b048a0872a08c525282151ce63c895b19363274a38d19b190251be6328c6ca8db325c64c919b18ca4b9aa35d049253e41eca2f54698a2207d48725167a49e27ec8c3545d8e6e02444a9546792be241c3bb90f2a54f4f2c953946716c65194a2e9166a8cf3d8c8b35465a8022d42a31cd250856349a9e5cb17203a2c629e3d3c7279625729e4cd031a024f24a30c87912a5517e6de8fc4a8bb3edc9525369a6d22572a2dc0c3032a5102a2cc19728af135c2585455a2064092a29c4d708d151460278dfd2415513e45f88bd1e5d51361f783f712d54cf699e895ea8972bdc0928af4a893257c3bd87cb1e264752a23c3e307ad51163ba90f29d773aec7518f2aa887034c0688852a7b721849ed537fa6fe2562a20c057287d3c167888f05102550fe01e920aa87b25743c0943b8b7a43daa1cc9e7216150de7888f0b246950d60d082a520e150ce464942ea863231c31c9034a85f12fc4af542d85aa509aa15c7c51e161f0aa14c95700b2255c2718169033e3ddaa13c2eb246150967888f0510193ac675a8eb12475508e148819704f550861528954a83f255c345863f24b94ef69de87caa83b0d94796541b8a6a140aa0cc68b0c663e0c4f18676a82f12cc4b553a585424e92a0ac68b1e5d504e8268d5ca82302449f5540f9a8e3562a06cb7703ba2de2a05cbc70e022f228a9d1b316ca4a627b7c51f24813eae7d58f6f22a53e6e2c8858d2421456e8ad85911f3550266368c80a80f2ddc3528b78a80b18cc7c3c7431f0d500e6a988bf1aa9382e91f8e0b242150065bb81d316f13b4e7698958a1cf439c915896ca7ff11b44e28470a7fb18cc3528674a7f734dc6a353f98e0a3cba9fbc08b22194fd6045824d23454fce7dd8fa8a7e32ddc34f8b78a7df2e745d24eef92ae256431f924b1dde42029f6c95712b218fc92a8eef24954fae0a78214a7d3144428153e7823e25529f2c5b525fd4f8e5e3870517914f860a791fc9dcb49447729186a7bf) (ReplayFast.packedGroup 6 0x57aa952cbf32c662fc2965d2cb254a5a345b652a5a54a2e12b46cb7716f22d944d68b62ad17354c23f8d54a7734bfc9dc56898b723f8ab43c28b01ba065c8e056859d663cbab41d12f120e4882729c2151ca6085ab40c36512b559fe0f58429298d59f64d78212aa6f0f8ca9b54eb92a60a34a75567b87ae0fa41ee896aacf33984732921aa00314d480056778f464dcab3ac9611f9a4d829d1c425274551060cc9440a3cb254c1fa8047230949164af9245140a4792814d02912c159ce4ad805b08064772b38c5b3238d59be79690ed011e59b6714966b9c5a3884930566983420a0aaf1cf672bc6489ab33c0d10522427e84f827aaccb0a2c9ea8278acc71dcc923533183d24cc2b30d19719c9597e146910b04f1597634586350ce9437686e8954acb7024410a56598efa4e52b2bc3e512d5595614680d104f1594e3ba935aabf3109c21495f8aca30374a1a564f978e094c5e4564d8a464902b25c279132a09fab24c9072c7d4aae04294bea55f4abc9558bc717922efc5d989bb1761591e3fd8850ab4b09dcaba95a4ac8b257c48490f29d93218442d5239a4723b2491e5643851a59060fa8282ac7f25848e789ff23a558f649c82789f63051c93754cf991a1f6c64755efabde257a9e4d3c9299d3d5e7ab94cea5933d5c9644fc19f823ec27b1cf6317094b2e9528b86a99f533c9654fa7a99e34f2843d08719c233da7d7cfaf278e3e9c63b563b9f5e31caa68cfaf18e1421e84394d09f2f33ec7cb55f981c257e27b9c5911ee558e606f8954ac6f24a429e8958ac6b037c4aa563385361d244a9563181be2552869c95d10c21dcc3d094ef217154d6a9a90d2abfb37a4afe559b887210f4acd55579402555a7a9ce911ea558be14693d504f95276a4e895eac5b0c4c1ba942ca61325742929308a9db14d4a765315898a4c52a7ac13d29e950de49189590a7a530aa20c0c1288152de0ce94b6a873105ca16532f8cba3d7c997534789764d1a993c18b264d45fe29a917e9eeb37847ba5605862a5812abec42d2af9558e6a98d552272558a992c429264952e6a5c895ca3ef47dc4ab4f0b9e1625747889439286d58ae0fb8f5f0e3e09da7c8cf4d1f2158a6835894b05c1462e951918aac4f16cc813c5cb204d4bde97b8952ac4b255404d91acac471ddc3fc55f3abe625628b3d16712b158864aa90af132a4732b0fc58d206a231ca19895f23624382b0ec9392a29586e48691d0ac33248c8e85617884e58562148f28ac271adc8e75611885210ac2138413084a3ca44af89611e62241c82191daac1f241c4b0560da5fe476ab05c5eb2c131d54360934cac0f12ec2535605884e509ab01ccf91f2d580629e91d2abff0a3c142896aabeb190435795f4a41b254c01f920cabfb4c34a1355fb8c8257d2afcc0e31e5157de06880f8abeb18c48f955f385463f52af8c057215d4efe31e93beabdf47fc902901d097e19baaf6c201283557ae0fa95e6abd32434af255e7851a0862af2c6b32a75485690689912429578e21084231e51578620183d6abbf038490b55dd90ca2152aedc0d501b23ca2aecc77f26b5575e9e492c8abab164490955d3a1da47c2ae8d5b32b5e25aaadcd5b9232e2572ae7c955235a261484a4e219c42389410c55cd92a6022c8b555cb99ca5726a688cf5210d4cfe6fa8ded12b243b404d933eab8f22dc6aa55c590c2463aae1cb7703be2de2ae0c12712a942164aa805b210938b67168e33043138a67148e2f043156fe6fa8ded12b20a8c87754158d1e5052adec6bf0d7a3caaaddcef11e5d4f4e6fa8df31bda43b49e955b999ba0f1c66f549595ee2bd40938954a8bf34c469b8d4d25a64b54824945f20f64a7ca4a929aab6f24548f055b599aa4eb69d68f96ab5f3234ad78c8eab67323c646836912b556c61b4836d12d556be1b6895aa5e34bc4a3155adaa2a432e3d190caaab7255c0d0955aab57049430a8952ab5325642e487052b4f49444fa9252ab4b544c4a94fb588fa05849ff54f1a9e217b455c8ae51f5553c64a98acf29e22ae47da55a392aa0a8c8d655a18bca16c43589580a97752ec4a9559f8b1a1d24337559d9cde3cb2acdd10d2b330854715821aab2f25645d891992b2b2eec5e854918b1a5242ac9c5250122087aac8c953159e3ed2ac7d29b2737533c9cd55138bda544aac6c85913da2142a1dc90d2875562e4918958a7a73f6c9e950ed848643b2aa9d4832aa556264a980c31fe5561e1bb85150a0556162348e6708e1560e4af863521e540164ac85cb0d8a4012ac0c5cb238d45de8ba9176aaff2f1c5e491950e0e25b2abec37b05a20c14a13556b83563784188803f2ad555ee090812323863f6aa0bc4b9282d46265eb918917622eeaabcc7c528564ec4797557790c251ec8648f2aaaeb09fc4c88276aae707a488c557192a61d0cab0556fa50246d2ab6c0d9241555ae794910b241555a632f95678b023d92ab2d40b27c63cbaab1c48b12d555864a9886b0b1a48e2856c86510a544ee6a98d55227642b2aafc0bf01823ca2aaed4cf1a75556e26e8f76aab31cd446291e0aaaf432442987a3208d55560489100aaa712d489194e507e20ffc90e5551937e4882aa7c16727fd55362dc8f2ea5f3137497c554b89b211c2aa4c5f10bde3caaaa3c95d05b6487aaa2c0911e9a4bf2aa1d1cb131e4732aa0d01b1015)))) (q (q (ReplayFast.packedGroup 6 0x19744ad895d2d7e3f8c7f08f2f11ae48dcad487ad048219c4385925d249643748c091dd07fe5a22b5ad549236a51e47e5957710fa21ecac091c70ffe48bc91b88fd12061e943d696b52daa19c4397896d222211fc7a256afad5e5b6446f90f7245e3f4c26b93a310362074a0a847328665b2421e847f0cea1eb43da96330e621cbc39c90e92b323fac94091111e895abe4ae88611dd6197449c9549236a51e4abb91c70ffe48bc91b88fd12061eb43d596d50ce53baeaab86c92a915b7e4ad8e5b1cba444492690dd09ae4772888c95b1cae396c72e918123ba01448884ee1a4ba492c86e918123b95aee47e89031fd55a26203896aad7f48a4a1991ff12ae197479c858b0ce25afc385808b24ba492c79690dd230239c47a756dd92b644044ae88612dba5a2446d88eb12aa255c7e9895d245e2074a0a895b12be030cb5d895f203a3b8491491ff26d250ccb6f56bbad76135c9d183ff08e612e49ee828d04f95a264ab895b2dba2574430968912aa030c77596af2a5242cc4ab895b2dba5a244aa8eeb2d5e54a40618ea30186256c880895d10c2255c8ce895b12ba218441f96bd2d8e1a2c315952f277d5b1e4ad910112be2574430909d26d250542c596c725f9467642c9281233a256c4ab868b0c7a135c8ee90dd051a5a8492e519da33a3a547f1890d11ae237cb6c96a52b523e7a8ced09d12b6257c9b494150b165b1cb644ea3a8a64e8c7ac8ea2a1673f2cb5dc95b28a6135c9d18f5923ba50cc86e86752d764972751d4330ce619d475196331e56523413e8f5b200954a64ae88610d164da47f196bd11fa240cb6a55bf8cee278c33a56af92ae1a3c2c5867328664e8a775d10112be2574430901d245247fca198eeb2202257c4ae88611d363a547f1890d11ae0a34b574eeb9dc242749b494152dbf162c9cf96de9dc3030c7708eeb2d4a3fec4ac8f5b12464952b64c67328664e8ab63d01d0c5a48a4b6f91fead7b257474d8e95103a3f8c46b880f2d4a5af2a97d2fd11be54ba97ec6732db21eac46f92fcad132574430895711c248bc7e9881d282a255406196a512b2410ca3d8ea71ff63d6cb5b925cadbb3d7c26b84a4ada75b3cb58895709de13b427b8deb1bca3f941bd8e571cb6397472f8f3712a6256cb6996dd20263cdc72f8e5d1cb6395c6f58de51fca0dec27b84ed09de5ac44ab96cf12a6256cb6996dd2d125b3c1bd8deb1bca3f9479b8e5f1cba396c72b84f709da13bcb58895712a6256cb6996dd220216344ae8861121a235c46f88db11fa240c47089552d8e1794b1396712bba55bc91e901b10fa21ecb6a96330e825b24adf896d2c96230c7af8f71203a48a48ff849f2d4e47747389528ad8f44044af89530b1a256c4ae8861271a5b1c9df96d9203a48a48ff94332dbe5abcb19867124765b54a4b568992a616344ae88612d123d7c9c685e5216648f2b44c95d10c2254c7e99689245e206c40b90f70b1a467480e91691ee219dc79087ab0e823fac4b689352b1946768808953245247fc8ce8954a1672554b19964aa33b25744308fd32d121634a1986710e8658cc10d910112be4674acc84b3097248bc40e895b2dbe592c859849f2d4e39c4796805106ce0dbc8ee9387080e1e8cb5694c12c4e2562b57cf3b12b6592c10d919d093e56a4b5382a31ce209f4796963500a25abab6fd09d28664da4a0a8f390ce258ccb259599233a127c7968e712d4d427674c8e9d26d15b762c6895d10c23d342d985bd0b724e34b6e938d12ba21844839659118e1dfcb448f7122964272b6ed6dd11ae237c46d88fd120623843f396c72db2407491496bf28665b54b6d9414adbb25742de8f4d0b1a2184b6e895d0b7a3d342c6886110362064b4496bf203a3dc48b486771e421d042fd8feb22da24d4aee56dda1621de4b4496bf203a3dc4a1993a2adb741bc40956d9ad6e47cab63cf2b0bd255dab5fd229042a50ccb5f56d392b639740cb90b4adaf1cbc39c896cad9f256c72e8e5f2d725b3c7af90b4ad9f0decb5889572d9e254c4ae88652dae241cb2c96892da6256c27784ed09ee396c72e8e5f2d8e4e8c26b84c71ee218d480e954d207658ccacc8fc92d4e2552aa6d54d12b95a26345895d0d1e5a24a0a56d792b63fdc4af56d58d1a1a447f556d19e7e3cbab69c95b2da60dec4ae8e5f09de13dc7eb96cf12a621942de922f103a3f4c4ad96b112ae39749d190b5098e13147af96d0ada73fdc4af56d1a82a18e47b856cf92b6397c72d84ef1cba4e8c26b96c72d9e2552a96c48d2a595b3e146895b2d4e030c1ab8fc906560ca47ed96cd811603e2b65c49f23bd5b264ac82a323de38fc8ab56c7a8a6135c720ce4108e55b160618954ad87086c10b96331e9a48f2b60ce4724095afeb198670ad7b17244ac554daa9a3f8ab5dd6332d414f4e04593d2acb3257440c9658ad7313140cb90e0ad6f3d64a2953b99d163a3c32d862f0c824ee2b5ac95909de13dc4aa96b3813656fab58ce5d1cbe4d544ad56afaade4772b56c247048225aab55c09b2b9d5a9606196a4ad532564121816123e15a9e4ad91df130a3d3ab52c2a31ff55a8e35c86bb1e555a867ad827cad3f32348818c8ead3b18cc378868b24315a6e4ad84e300b64772b4cc0c312a55a5e7ad87551ff55a564a9828d2d27254c08e95cca71f4e3c9bb569189c64002b47c2450116) (q (ReplayFast.packedGroup 6 0x5c0cb9992e89f7b5c0cb998fbca5175c0cb99928aa9ab5c0ca6a528fae065ccc94754d3ae065ccca694fa5ae065ccc7d24fadae063eb27d5d7031f5542f6b9990bca50f5cccb819286a5535ccc95452a7ae664a9c5cd8baea0935ce4824507bae7241eabb1cca319555d86b998b98aebf5ccc5cb575d994632b2badc87126b9495e902845f24ad5d66026920aaeaf258492b89b723914e463789390aeab010497251cd81364732ba9c145244d5d460a7851124514566b998ca32e0631e48ac546bae724a84a354edfa1762ec275ed6b71e76513a76bc95d12be1dfc76b8f2b1d7a4c8276bced71dbe43caba7cbd3173a3ee2ba6c90701222572ba5c6312c895d26127896aae8f46ec8365291a5223f02ba2ce6d2449584e4b089092c2556760a396b49c6338c4708959cae87162c79757419c920872b79c77f2de55cfe0ad813d244d5cf6b0d8960ae77053cb5a57399b4a58dc6d3518997824622b9bcf592c6e4ffaa9cd53912b55cd612b82531e5948be4ae8865245d5cce5c681f7171d52f64ac8bb3177e52f2b98c96106ee41fab97cc8d0fa6323a900d205133a4802b96d0ed23455cae7078f2cad4335646688d4719ca5a82b94c8352161563e674958eae4f55746a557259fce42c2b91c2a32bb609f2b8dc3f52e353d764af82dd1eb94cce0cc9332ae434b9cb8fd28922c55c764af82dd0a1e4812b8dc045067d5c6697692f0ae2f43fc99b5715854603749bb57138a22086ab88c2a3032e0a440618282ae1f106c28893e0ae1b5c0c4aa8ae528963eb2b85d2471e555c264ad84dd0612477293ec14724f95c1e87f935512b55c168769132adef5bdcb81cab71572037c4aa539d974e2eec9ce5701a9a23212b7fc50f083641fc4db9256ab1f580cac753e192be12f49f056fd8e462f72b7dcfc9049a520ab7cc14d042d5bde5728faaadeb106c9b356f392ba218485856f19e663caab77c4c509515bb60d093309d473a8c4ac56eba61a49bab74c28b03ea3db2b2bc3db2cad5b9e86e90aeadcb257c79682db20155b8e4a9811f1e895b862f49336a70f3f045e88be49e43392479656a1ab9234da97ec95328ee484c436947ca87750ec4ae53bf92ba16f4b5e4fc1a54a3f028b1d2a522c53f0e9528fc2a5634a949584f7da54a3df2974d2a525d145669529158a407257c292814f2406273c914552f92be143c20a9204ad8f248c35991d6ad7b257448690f6a33b44bc8e94ea3854209da859c1f5051a592aa94c50b24813d164a9804325f54a0e3209282a223109425550cd8f464332b44c413249712f4255525d85164cc2ad1d4331e971634a1550e792a621c42c6923ca7370c5c26e90a2a57731b46439497256a32b495d8cc1257e3354aeb8ce9259a580c9cd92c6a92f321ca394fff9ffe2582b5fc95500b64edab47c9611272475ab5dc95f029a11f48fe53ef97aa46248cc93eea9fb09ec84f94fcadbf3b343f287e129dd5ad629282149d7744bc4848214ad6f12342478f2cad4b21b41f38852adb313140cb84a6a7db526c4c893a49ddf256477789eb27d95b3e5bb86ab16f14e7685d8bd09d0334c469b552d891e54b2addceaf2b7619d2b58c50d24815b4e3f387e523a95b76b6e837b12ba5b4c2da8e5f09de13dc7eb895b10c25ac44ab84ed1cae396c72e8f37271a3a0431c86d3203a18b4319922922263cac84994330b0a4e72b64c81d1d82203a740c95712ba16d49c68fd710c25abc740868f0b165b22740c95d0b6a4e342dd90930d165064367945309ae3d642399219289e11fc4af56d389da5b7427b96d31d025b3cb5884ef1bd637947f2837b12ba396c72e8e5f1e6e3d341468215203a579c4ad93a309ae42d4b5794331ebe5b64476902d087a11cab6cd43309ae40744ab96d92d4a23a4816843d08e55a964aa886101865a947fd89591eb6248cad496b72aee3cac75d87a30ce650aca0a56b7ad6e4012740c95b2dba3d34b69837b12ba37ac6f28fe510c25ac44ab84f709de13b472d8e5d1cbe3cdc49c895509ae5a9c7408e5d12b63cdc72f8deb1bca3f941bd84f709da13bcb5889572da65b74b5a8e5b2746135ca19865d12ba21847758f4d2db25b7c7eb862d0e623abc7c19092adbf0a3410a4e81aa9255dc7e585b523ba014414682191d02135c8768e7108e53a064ac875528a63d6480256d9a03a5b642398889087a257a76acc8d191e3d54a0e56b59cba5abe9d189a521695b761bd84ed1cae44044af96dd029e444ab6ec37b1bd637947f2910112be5b4c4ae88612d62255c27784ed09ee395c72d8e5d1cbe3cdc4ad96dd0cba255477596af09da0dec6f58de51fca440472b8e5f203a48a4a1991ff1e6e397472d84f709de5ac4b6996dd127225544ab865d12b6257c4ae88612d6a397c2768e5706f637ac6f28fe5220240748ff8f371cba396c27b84ef2d625b4cb6e895512ae19744af895d10c218b43158ed51d024a04b6f895d0d1a1a3c34896bb1fc55b7e77087552dbe256479c968f22195b7e1bd895d10c2427488096b109da3cbc79d96de9d03440480e91ff0c5a3e7c740895d10c218ac84e8ed512be48a425984b9127225544ad895710aa2164b1a96bf0d1a1a3c34894151fc63f8446b88fd120648dc40795a9292e1e9480d824121ce3d2ca0b94e507fe568ab5fd1ff1d02393484e895f245212cc25c943312ae) (ReplayFast.packedGroup 6 0x3214c20cc9b2ec160fe66492ec9fdb3f947f6505d86ee4172c1bcd391a8e357c94d90a11f7660dc7d45499831a5262beecc8519365d7495f97dcb07b14540488218b0771424a7257918a565e42beecc812ec25f4466a97dcb07334e46a38d5f253642848248fc5306f4bac8ae8d591ab6413469892f2b06b3194c1658338b6656b2c18cdfd1e514d16909920f25f63d349a252838bde552499a9282a3eb01448fa57df973a2e947df97deb05f335c674582da2c25d8c63c92e6a34f35648d3582b973a4a2cb8f8edf29a53f7e1028fdeb05327a491b582782ce47c2b7dd6fb0496520a877cdf5013643ba7efc95905563f7ac12ce9b1d2a5532b38c5e32ce15d265e38bc922aa5d22a35cfc9204946368c68b76afa70644be952d39aa654b46aa4fcfaafa3f3c794545f9f4e517c6a5904d1aba4b4ca3557c99f9a5f2295ed5db12a9578e6f58de72bc55bae1038de72dd5598e3d096629f5f07d4b2a53b99d261b0c9dc4fb1883207c47d8556b9bca378cab552b1a5623eba7becf7d1f5d4ace95892b29f673df49595049a0923eca7ddd0491f755d76bae92bcb0475d746615761aeba33027b1cf632ec14b2e96597609f872fac7e1575f97065d7aaa9c4c12aa557bebf895eeae2f17a4b8b57d383d65f4abb6d76d12b95e8ebd1895c9d033a044a95777ac6a5ddab88c2012e215bfeb7f8960a13b3a7c84e551b92b64a04a8d90beab4712ecad15821885612b2afecde52bf95926b248960aadf100cab74f539d1a3d4ac0fd6330e955e6e060979aaeb75d6c4ae56e18f465b82b87d70f12bd3dce80e8f72ac5b105cb16516382062552a7ac42929e952dea5b89569f1b40747c64f93a9ba3e4abfad7f52e9d4e769ce974eaeab0654baa5289a512458aac7ccd52b1d5ce65f48be51f865ce2a99c955023e54cac0ec1fb010a08529b9c59326e5606e66495b4b03344bc28891a512bd605e14b93eab02b0214a83514f92a648ec84e914eb02701440958f7eb02314448e4580f99d2332466a580dac665662c05c2e5246160267ed8f7ea22f022488b53858b964e12c03c0d72f5b0264bd651cd90ea56da92ec18d24b9534ea699162af4f5e9c6a957c999925f22ae0c9552b824732c02c7550d5a1caac01cbd125214eb666b93acafeb5fd49ce4fc199923342946d28d1f8160062f285e91e555ffe14581f504fd5c560f49714a7d714449f55399a59a4e62bfec81d246d5fee85e8fbeaff3219c1fa90faafef0a8c1009376a5133ef485d9288a7e74a6c8ae93f2aec73264bb15765aaba5d92bfad7eb17a15fce5728faaa0f72bdc0958af4a34f42848ae9049234e3ecc83d8fc4afe3257c902899923fd5d5606c9754afdf0a9414157ab95ea04b4bd557ed9e7a3b52bf5d19917655f8ebf19162afd3454497457e79f4e352abf2c28705055f8ebe09288afc33204be857dfae9e42ec5e857dd99d232f4b018cd11eae572c94257db97d23f0abecc1f52c955f5e6a996b71aa95c4e0a79712ae075c0c94c57d597025d7a9f8d3f12ac95f4e0a194c6a31b46345bc57d1992e5d8ab73d01b2dcd49e62e39278af9f4a6485e57cd83f207ec7945739a9a23f04b9c57cb8b22011c3e157c999665ce28f6c9af23d95e9ebd38d54af8f1bc490c57c5a17a2e9abe1c1e924f55f0685e8fb8af7f323464794cf0fae25b2975d1a720f55c86b9092eaaf7b31bc64057bb99a25ee664b976319795ede6468365191d51b6a369762aedb241cbb65769a2b63cfcab254e796ee2de4a738f3b2ed15d3e5d3974eaf6b3cfc8a8574f9762565c5dd974eaf673344ae557b197ca3f02bd7d0bd174e2eeabd6c081242d51ae94d946aaf5704bc4b557a98a4225aa947d28f22c54b1e966955d27334e6496357a78932126c79657a58b121f129fbd47712a6010c9fb94baaf471dfc48393deaf43354c75e8d54af3f1a2c31a8672a133539484c579da9ca573abcdc03f25c95e6601f920aad630a641fd96b0af2f5e3497651c181860a348e056778b2659da974d2e922b24bacbcad19b18c95d46ba8895eaf270fa492057918a12496abc7d5d12f1b4b9c975578b8d5e1ac47955789903a52e2aa1d54312a95e1e7ed908c9c9f09dc7278278af0b27d492f578381363cb2bc0c147244d5dfe15180dd04ed47ce32091f2a40348044af577d8d1618cc33b54a3903a528ab38c6bf2ce15dee06e903caef31a3c2c38670aeaf0e5c1d29756aeef17ac81e8954aedf2d8cbb78956aeeb07dc360828b04f159c62e59670aedf5354bb757739fc216e487d575b8b7a5d6a9f9d0a1234e4fcabb8c1f9278d5dbe8d990bca8db31e44ad8c6f190251b2bb6c77f21ed5daeb2c954caed31a6434f8f2ea52f050cb3f53cb8a7a14d48e9515b978e5cd45e453c78286489aa31c5931e5d4d864b0837726c14a9679d8f2eaeb305848fd4dfd9bfa5d62740c5e90b0648f29e6c6f30de24da295dc29f12d54fce824907b27e54a7e94f907aab232584282852d24b55c0eb819590ae73328cb9c92baa50b5ce47d39285279a3a02b99cca32e065ccc9529463278e456c9e5929719e5517eb9c945eaecf5ce49425295ae065ccc94a5489ae665c0ca445765ae724f32963d739258d4bae65192eaa2bf5cccb8192a522bd4a36b81973325194af665192bca113328c8444f51ae063d42949cca32e065ccc9529292a5d3))) (q (ReplayFast.packedGroup 6 0x635eb3e95069de318d48ea8ef10cf149b6b14906b09ba49b44a9873710e2163486b98d7085664144b0893910e2241cc7686c9239d6416209895eb1af068425251e19262240c8f0526db20249b420998d6a4db58a426e926d12be12bc21d84b309721374252819d12aa016cc8281691caa552cc65955f0a5e14ec04e9098b1af58a44b089390856529c72c89550556016c430906b09ba257c48388c7239e560c9e58169085207dc36486cb21e2455caaf98ed2196635c08087c331821644a3b526da0d621849af8f6b12c224e44838169094a49b436486cb208e432c97f931f2796542a7b5c7a31ed549b64b08907239e474497f926d1e663954c63590992d65ab414a8218ae734accb9c59079c8e084ac82c16908dd640e80d8f5b2b9d6406b14896112b2248c360968f085613749ab58ff81d63912804c2ab2011492e0c7924aa81f350c826940eb193254c2de9012adb7432ca77535fa86612bac14d0931fc260a2c63c1a5318d58a6b14841b20d613749af90ff06122184b6d858d0f8650cc0d084acadb72554c618952b1df05348fe58f79eb21a047bb58dd84aa0944796535fac52106c26e935f138212ba9afd62908364d7c28898dd20d6137443098f70e6e1634c778e5707325ff485198cb095e3d7c0fd94331dd219c492d87c11d6e3fa48818fe11e5e546cb6d58ef8b1a1cdc430962908364d7c288895500b6637483584dd239207ec25794332146632c3e08f5f1caa0b5477498ef1e9d63de4aa98c312a563bebfe9102ac53257c4aa906b2c522184c7798c312a558a6b1498f6a26318bc3375629866e4e8abc8c4252f2163dec7b83991cae257c4aa805b20d658a44639131070e632439b858d10e21f04bfe98ff20fa440c31a96af265e19bac7fc95f118e163439b928108060e142f591451e66637c996862f2d5e19bac64c9553186254a993c1f9264d63f68a994652fa963e6091921ca0c3359494d51b98fb625b27d1c15f2a9563c60af81d923ed63de212895f20d663dcc78886131dd63c626e98f70e6e63744aa805b31e23e8c43285eb237212942578f5f064e546c42a8933126e1374a8d886520ea3fa44af98d520d64184c7c94dd03f6204cc718fa91036205cc7e98c8b1e313744af98d531ee1cdc83588710b1a63c486b914531da4cb4252862f031e19bac7ec58721ab435433851b980b6137420184a5095e0674193833106aa39548dc58fba49e494c4fe8958ab8f571c6a958f9a0c23954c6558f792aa630c4a94f898b223e22c7ac5310a56448ac79c08b242563c6c618954b193257cb2c98c92a9963be87f830926b563b6865935aacdb022cb3658eb8f823adc33958e99dce3bcc92756ef831e5bbac73c1f903f646eac72d6330e6e4842c71c3a707324722c70c9590a6a05a48ab54c392b214d4a6158df90c2432c42b5595974a5654bd84fa3898a3e8ab58c4c12d61454e8c597d522a65d7ac6ec425127263744aa580992aa38f4c0458ddb186254c2f584dd2b8a4d5ac61c0c331855e1e4af814d21ca39348fe58d792aa635cbc358db833a07e40b29780b1b3537440558d79cc239a41aa56ab92aa0474b5558d5919612bac69ce611cd247a2c68c15f08fa4ffaa9dc6c125fe54eac62c2433189633e7308e692d4d63367af84a4b1971374a5898c7094963264af8e9b1d3e18d4add91d4b18f067479458c5829a4392c61c1a1054a590ac60d06b07460cccc3d58bf92aa0474b1258bd97a23f0ac5dc7012da25cd2c5cc6f3227962de2228d32b16b566479658abadee62aab34d3d52cd162ce4a98acf2e1962c664d975cb15f5c7c8cc982ab15b60ac7de91992e3d5d463bf9750b157462cbea4f9d9f3a096ac54d433098a629e3bf87c2b14b5bd44ad58a38efe1f32bf9d7f32531628620d9364b13f030ca11589d841203549bb518da7c652b48c6589ba6fe3cbac4ccf3f2721625e76a8f3b2d3d624ec49954cafc3256c63c919b2fc162567f0869d22d9476643e89270eb24762c49c7792729624626b895ab11f10ac8ed588d863e1074253588ba7aa597ac44c28b27aa592ac43c4bd029e149422d5885a5fe58fa7e2d5651e72456a9dfc871277d5e4e2909792a09341247e2581bb0365572c41cf67308d62064ac87550d5a614aac3c1ef2b0d5eaebd58af6b0ff53949a257eba5225fac946587d90c2424abc4c5bb2f1161ee9ef94ef216161e640e85af297161de6728f96b08f030cc23540ba8164542c3ac0c52bc1599e0cb9666b0e758ec642587199ce3e5ac21cce929a2610c66a57edafda5a7ac37cf391fc149d61029274aa530a74a94585392b218fc3789852b0db0c941919184a70320749c0586b832e3ebac1dc50d307542064f59080b0d3064c9e351b9a3725782c33d6771e55619631f92549ddb50cc26284bd23c643cc77694eeaffb16e4bfe50d995ee436457a58638b7220743fc529783264a5ac30d1030f81617e63c895b18de60b46408c6523365f42c2ec4d712b55ffe0cb96e9132a5ffac2dd6352d262552c2cc6ad27221b6ac2bc28b30ad3ea6897890723913eee7dd8fa8b0af576c8df57efabb65fbac2ac5b321ed54ee49c89072a755f2ea5d93052f95614e84089eb26e16146acb97b0b09f1a5434b896cb09b3194bc6505da6c2275482e584b93aa4722c24c3072bc1611e148818d2fdd61167d59298b087) (q (ReplayFast.packedGroup 6 0x643e6f08fcd0112485aa06cb7716f246cc4ab940d321d47ae4ac8f29224a059c8f555838d82475a76fc95500b60a94ab78f7e9edf13247b7548d851a07a4a4651e592a6024414b91e4a51b2b3c4a9895515ca512cc15545f9a86517aadbc8632b6d42f6b7b92a316da5f5494c90bd2fbe2e74945928d1dbe4a429dbc4c528b158a625e9458a1e337b46f78df122e1549ea5f91c0b2d3162ca5953a19dca4e82c8ed3b50fa23deac8dd91b323a65a4ae2531f918e629acb4c5ef0be265a4c8d8317323a1094209931eb2d365a4c8d831732524a042f5895309ba43fc184952721e22564360895500b617c42f79631323a58a4a9d892324fe65749db98c312a94ede89a93b732ce42129dbd63110c24ef43b99549276e3b6c80d8719202d549e940895500b617c42f7886112be6444483877f118e4bfc9b695492a4e560c9de951d1e263cbca6e8f3b23d250740af848f08dd65a64aa85eb12a6630c4b05967823a3f6ca0e996585d247a2cb1d10d32c30ba4239595f92a621c42c6923ab2bb053423e91feb237646c2099354b29f2584483994eb2b7021490959598b66439a8dcc7d72371655ec62966caf2712e414c9792aa2f053ca8b4f018b1a19c2caac8710b1a65543b98f00b2ab178c39b932d299a3b643374f019e021f0aca9d74906c25422ca8d10d05d211baca7d2ff239d60ce3319832a86f25547bf94371fb550761b7941cb29b3ba479756c1ad8248a2ca5d94b1e5150dea1b9538b2975f34aaf97aca7fb3e0c9fe8ff8a26742fca1bce6323b965261748474ae13566c237583392a660cc8095945a036203278ed4dd23b963de7ad98f6acd7022cb35520b8182482ac8dc95f323a646c78e8961328a255402d886521320a94a9c970906ba0d5c4b089072c3225640b482eb21da6524443943703ee411c8998f31013a026c79498c708565852a1bd61912b225848e881e9286d65264b091cf23a607dca1b5947adf6527a95ed047239d65164af8f1d12c2241cc8e961912b2254cca28429084e0a3495e96ecb28b13749ab4ef7a1124afa78ec42526a93c663818f2eb28725640f7852d32854736940840310a1650e12391eea1af0f9c7f29874adf70d5c1ae96fab1835f34b3a591bb236254c438873712be1dfcc8e895500b663044af88c70efe254c438858d0f82647426e90d7084a254c438895f118e1dfc2c6873709ba100ca9c98cd328661840c784a4a1af254c43887370b1a435c4af88c7239a1dfcad690130bd65584331862f0b72577478c867910fa546c78e8ef7220625b44888ef0b183258448390992c3263044ac8f5f0cba4022ca1c9530bd648e2ca0d0ed06ce5ab2985c18f26160732c9fd4411e5154265e38bc922aa456c12783672a113d56779908126dd646e4af88c70efe64744308f6b32363d544b08907327e10ac8e786cb263d64fec8e895f118e21843bf8f6b09ba255402d931f1e6617bcc658fcb05d6477298fc961322221844af877f21964c7c42c4f55b1862552c8dc95f118e21843bf8f6b323a13749d4842b323610949d4591b92c2241c8e790472a3a646c4aa593d8c5e432a8f0c73923c1647649c8961084a6472898d32d226164d639886390ce9605639b981512a55beec6e96fab0b316ecc2c593ba9ba4412c8ec4dd323a50cc0d084acb23b1c9c38a991d12722584c9d9935327a64a44aa8833061243fc4f798c3322d5ede7b58f2ab0bf5f44c2f97b71eaa456cb8f593d831e4d92c9dc4dd26ad64e6488881b2de546de15591b6b26f14cc20391c4b26b64d418490ff12be57644a989551272630c4b0593589ba4d5ac99d4032ee6523ac98d7791fc164bea0a8670b25b0cec19e9184b2570ca41959184b25343fc43090e8b24f5de4b2e8f2eb1af58ccc6b59258d1e19cac91c7df0fc64ef2c8ed91d12722582c90c90d2125647e3bf8907314e53bc2c292ff2b05647621293a8b2375374b395919adae19dac8bc95321ce1634ab085b91dd219c4b42d42b2d09435640d90d4abb321c4aec5915a86612bac89c35f217d5856a71933f85d23cb2c86d4931e5558a6b148961321a0c5c87f886121d224e4a3c85ef0be241ac98f841320d658a4c8690ff062e258449c886121d251e42f885ef263e54544a992812c6243c44ac86c12c32243499f895321e22564491927f09ba255402d98d3010a58541528954ac2b550c7bf8e171fb60a34722533f9f6246ea878c95500b60aac93e9543013a46ea98fc96112be644448392ff2e1620148e94e59918e18e48164fff92c21adc49c8ffeacdb43b4b368f2cb0c33ba4c30527d83d649f2c42c961120e6212c88c95f118e18bc444902ca5f3248c86782ab12b158664b086c12c3149b6116822b21c96436c86841324da64340d092f8b2030684258590ba6be19c2c86d90d321649b4c80962912c213744af890702d22554155991108563964a5391d3239e4f2c0fb931f21e250dc8ab933f21da02747e49615318e37f40849538b223254c26e93a90bd6219442a951b064e12bac87c1d91e594c7e736931eb21b58a449c8960b2176404c858e5908520a3488596ecb21713749ab56159cb258528f0c86f23c1435640b8fe10b16435298fce6108d563062c6887112be241c46398630f823bc4a2a5099a502100c82a4ef19de2257ab0dc9610d6e586a72ac1d512d56416ae497bb19c9) (ReplayFast.packedGroup 6 0x692616d8fa12449691e18b96aea46b48d49ca8f4d242169164a9828d247d690e29a84151f6951fea3f8f2cb483431490c5a3f818a51dad1ec0dd2bc1455e19a9184a3db47b48ab5a3783ee68dab22d64512bd68ee06193a70cbe255ad1cd5c9307f60fc6735a3789ea475ad1ac317345568ce332932aa25b58d43908280b0972584c25912cafe3257c796910d2fe168c67ac8169230d628e438858d118e628ad17d32d0cdd59061459640a9630c6ca585a2d89b210942565751a0d65d4285bc42909494ca699497809d8f25748588ec7216d68ae1bb997eb4530aac02d81cc9e4314d47905a2792be12f487154bb92a63f6ca5d8f2cb3bf677c3e5501f848e125480f5411852e5042d12c1e9051a51d2d11c9532abe5a4ad10c95f2d762704cae5811b02225829f1d0bb27c6256293dc51103ea49ea93fc51124fe2582d0fc635117e22c27b1cf6316ee4b2c7db8b5113562de2d0ec95d103e0f2ad0dc9570d260792d0cd43309955fd64aa80df0be965ee1f3997aae4b5c944ae599fb33e256acb3d96712b564be3d587790f5a64ba790cf2112c159a60689668afd75fac85e50d7860e435ac49c95d10e2624ac14d82912b9615e0f49856a9b707bca6d5587884a561a9a1d34312a53e967d297f4a3e325640b091f11c9a4ffacd3cfa5334d617ec2f895ab26764cc4ae52f9a5f2255ac7ec93928f140268048956b21f07ecc87545d8e6251727aacee71ea96576cae895eb2530c5cc945791af222582c6dc42f31b554a61fb9528a0bb41744b0585b8bd6616abfed7fd12b961e6c3c895caf135e244ae53bfa77e2572c12ce9d3049606628a9818ade75bcc4ae55e39bc6578a841c96121064962ad3d5a712b1422e8458960a4eb0df493a5271860a49c29d7c0bf275d3dbe14e8f6ea10325648409254a3c323348f05939b272257293ec41f24f93c769408f1cb1771c14c5d544186365102b75cde32dd54e5e9cb8cdcb37766ecc7e5a179be237b4a065a159bee37cca06576592be34ccbb25a138b224842d08d1df1c124772d07c4a5134a12ba89fc1f7225e23848e44fe99fd244fad06c4bb095d3e5e7cb8ce519ce682e8cb8cb525d9682639b99d0b40f42d44ad5a05a39e10ac81859e7b3ce2572d01d06b28f96806c638dfaab07560c4b059ffacc23e5acfecf3d237967ee31a8f709e4314f4a768a0b23ad4af695e8960a2f345e4cec8f20b3f352fc25259f7a03a050c81a59bfa1fe66fab36c95d012249249108e451cd659b2cfad6330e6e09f2cf9c95f0a4a257c16a9112b3e311cc4d0846eb3df130cb26573b8d5619c2bf8c2db2fe159f60a785252cfa5ceac43c4131e5a443416d9886ab0f14d4ac3539799be56e49cb55bbb39e56eacf6d4150ce567ae4ae82dd261167a6716911cb3cf0b44924567392b60c5c26e9672b3cb18b4a4859e392aa100c02d94f2a99b3cd4a5b8f2b299a4cde86e9336b3c3257c209939320654bde08e92f6ac53104c18b9628a1a3149486859df93c21f1aceec2a327ae09dab34c28d2cd1676e16a91feaf4b3cbc88197a4b3b345e47038f76b3af672c4b059d592c25a3c5059618a23f07dc36086b7223e25629a1d343295e3ca2ce9c7370cba40eace8c65d2cb9673e4af863912123c3ab82d70512b167364b089393397586450594a6b3934bfc4b059c79212476acc2c907330967167b395db274d49d60439274a98b3ca4a6280590399517e6c8945ea4e30bac93859c385d25a42ce0ce951d2e440aa17c8cb285d66fea1984a6b37b4a04201958cb37746ccbea57cf96c6255c5a891b32f9d66e68dd90b49c83390423451f7899e1354a72599bb336084c7248e3f23ed596e146851503ea596acdbc1f50a2a3912c9dd93b101966d6410882912d9553e29a954eaefb1d0cbbe540bb15a502cb8f59b392b266b46f9966cae67256c26b82eb23b94a4e94992f12e6666c68cb8cb4b35f135ccb1d9631e5966b64ac90ed1e5a439471d91f0b357257c79682d920153e569798f94b353254c022811f241d669ebfa97b0b23f2574430895f120e231cb7997a3323d6696a56940cb3473d3404890129f473cb48868fa2aa83550484a59a199ce5722a2ed63328ba0852ccfd6a7217e014402b8f2d05ca3ca2cced2392829666e71d8e4323ed6666b54912aa1a30b54914524baa2a43fc925895a9c27384c868599792b65aa4ccacf2d1f920ba4b5356ad86c25ab2cc9cf4d1c89663e0489519327d591631c96449c5738accc754bb811a52eac9fd1bb327d6586cb08f2cb32319ac25553af81324eba7bdc90925fe23e2925c4dd24955c968b69724a227257c0a79112a36f255c26e805b236d3dbe1fb8f6eb23b64743e78f7aaaa32574aa89222b31f25747199551331563f6951895716ca2db4c7e598d974a52f45e093eeb31738cc7159222b3131a4c0ec8956b30f4434baccf2d21da5d62bfad6f725462db4bea8ba7250e5fd485e598592c224e48e759838cba5062cc0c58d118e19e2cbfc3e330e965f64b08511082a4722763cec11d8e52e2cbdc87307c661eabf5d28b2fd565e67e191c12e9d534e5d994d2b2ef10ac20d91daaa2f0214a8b597592aa2b94a2594d4b2e7257c209910d27c165c62098fb126064e0acb7c4d9202165b620984d90959408e4ad91e91392408ac8cc65d209e6462cb5d0ff2746256aa30c3eb28c1))))) (q (q (q (ReplayFast.packedGroup 6 0x43fc8c39aab10d63d644b08853244e1c9c38a901d2ee26a32cefc77b33bd452e87f8e8d22965c5ca66877b28c55a664ab91b72e556a9ed53895b350e257c49c969933956ad626b9ab4a78f0c5c85a5699927209d4b1890b5231e25544359698b54f09cc9309aacb56b0c5c2525ab7a1c25cac26e9227236e68a480e8737035e587a9b0d361356e2572d5ed01d028619bad5bc95b0d82258439182752c626aceae290b4a6c31b0435e86bf0e464984139936112aa030cad68952b547256cd519261350e257c13a827304da58c41339ab312aa037406c80d5356d47a602891e8b57f255cd58c05b35616ade4a9895910d66adcd5c9abf12b26adcd5c90e128666aec42987270e2a24e4d5e849d23766ad402d9ab102ca49bcce881af03996ad64ab98810c7e6744840870135696afe4ae9abf12a66a9c3bf886b21c250cc4ac87270e2a24cc49b9abd21fe46ecc94991733be21ec9e38f59210243140b28f1b1ddd6afed5d8852b57b12949aa91811ddd6aee87f84d709496ae638d875510a6255c87f9354b56f1c8c8668852b56b2584b3a85150286086ad59c0c312a96ac64ab81651eef138c7bb5aa3b546254c0618954b55f163433653d1a32e4f42d56c9610a6a420ad54c2eb2d4d3fb67f68960b547256c93082752c626a8cd5484d709496a8ed51926104e6258429a9082b54f4384a199173098a1374d535aab89ae1294d54c86b1272463ad51c95d12b64984d43895f04ea135c252917335456a9ed048956b54b258449c95c520616a8e87f95d8b54333741de8cdea4c3255406c80d52c2d38ae4ae8e2d011e38ac93059e792ba024428a99e6b53f256c63c8ed525716a7621395dab52f31b4d4b5a9b8c7219e2d4cc96112724c72948cfbd21764a42d4bd7e119796a56cda8cdeb50f6a1c06a8954b50f6a1c4aa80d923613ba621a843704296a1ed438ee9062e256a80ac871202960ce463863929213ba64aa9a8704ea09ccb188267018603544ad90ff061246ec4a9886b21c24d9ca1995a3265a1cdc2c6901324721f147a6814726925ad4797895d1dd21c9cc195a938976515aa70c14129c15ed6a4a94072f6a5032d48c1db12d56a3e7199224ad0b257428c83c32449653633199e4a65b21ac2c687312ac2404c91c85b1265a1e84864942b22421c9cca6532d90d616343989a2f265a18cc316867121965a12917c81b245d6a362c6866eb0170b3cc055a8bac6e248c92d5a89ac5a256ad43c27520da256ac66c3090cba255c26e98ccb50b051ca635a83918e4752d40c731286169fe1749104aaf755ec241848929c969f67af84a4b4f728143e25a79854e5392d3bceb51e5d69d69c691f2b4e718e4d175a7182c211c2d37c9f90cd940264ab81a500aa4022d36ccbd2fda5f42cf7c3f733dd52ee6fa94bab4d7051c6f597cd0a225662d34cdf51bee256c1848fc905d2699e26b96a69d8b49547629186b4cb06849cd5a61a03a053c81a581b92be10549c991fcb31f43fc25584d712b54c1e1bb9306af970f8c7cd4f6fa7aa5952a80c585263d4f9e2c69430b47b3f441ef9a3cb4673a248659a32a49b255c3478593249965e674c8e95282a162c33857c99f865344bd897c8ae5746ec9aa57c78c665f1aa88d51112b5392e725972aa52b4b2cb7b92a2a7df46ec25252a5a80e4a94a064f459ece140abe4d7c91fca33c2920c293248167568de8f39272d45e68bc815f1e59438e7ad875504f5698ed31896121c6256449187210e525a3ccea842b12be4d9c4ad50e3a1c6256ad2dda5b12c157ee97f9612a1c717ac4a9829112aa510426b9631032e46fc0fe81ff27ae46ec2139a0eb4c7698c2f589532e222552d31c5f10bde17ac4ad87250e4249744ab9a6312b2438c4a995fb084a065c7a2895312aa065cb7b925d16c64a8c5b699bb12b22ec47b18bab177e4fbca258ae5252a65e463294d1084a438ca7a87290e3258c4390895734c64f9c212819726c94f9e95392af2562510414893e72a92432c79b87752a024f543c2828318f2321495a8f6f12a6021c7ba80ff2f964bea7b7d93f1ede0c5c184831521fe25544a9963123763cd4aa487752a021e1463c8c85256a663a7b7da2b331d3d162628f44abf747ccafd901d2cb553d6a1990e0b31f663ca7a9397084a2564cf08cf11a62254c6a19881312e326cbae8d6521c250cc7b7936b260a2184a5d8cb51bea5d84beb92c12bae3dec6c9981b27313dbe4ac8f2f272217249bf8fdd1edd663e28a998eb3c358dc7b7c9232105438e21293e72c62065c4af9a27097a143c8718df50bd6254c1488f6f12b6515c18a831b12aa3d9ca5d828307de0a9c14f93dd33c254bc0a28395275e64fad31da630bd6254ad31c95505221094b18819712b617aca2085ef0be2698c97f90b521c20c5425b84c31ece0a0c84182a7053e14acd30910707de3fcad31c425032e4d944af5a61a9ca141c29585f125fe496a7a2c30928ad66de04899b6a7cf17acb18895305224f9c7a25a5f92c20ddcd2ec9611ece41fad2dd2ff1212473a92ec19724ba12f4cb65a598106026490b50e3a1c65fc2d2bd12f0a1e5862d2ad59932e564061879900b4a725847b3984aac8b231cb225a518f8a693e50287c8a4bb49742f589553186254a92ec95f24ba256439499d6b49b12f4cb6525dac624972ba9cf2923625d4ad25c861314d) (q (ReplayFast.packedGroup 6 0x40064ab917f2002399ccec5a95b52a3372942c2e908f667c2989c95d06fa4c4a993c42f264d6a26288841524b54ad695a8c7919095c3e26e93eea5335bdc94c5191898a12aaa7cc95702d253e2d3dda7b23215f3e5b697d4b40f100c4ad57c9861a48c28cec091043260f48ce58c58a4a6312b8ec41929c14ce63aa9338a46b25748588867246939a648494ec9c6338c47ed8e69244955567a69554b4ef1054af6561f832e0374bba968712b153c60cc9688a4df40749375a9386126a4a701c7850ee25c2acddcbbf17a9387645a88b912d9439e83d9768b48318d43459a40ad3b18fcb4e5153a2a62584873826f035610940d49674a2a72584212915322e6135c4ad515392c2439c8a9837b1c3a58d4cdd842512b653d485a99b921fe380c10394f112aa592cb19988912a621acb0f935b0b1a558431a877b247269dc3e254f1818625528a9c961084a4d8c87359bb92c21094873895f3376454c103908329e2257c21284bb2e3a117c8b954f198ca53c28a9d0e712be454ccdd97c8a2a737846f48e1d34b953c687394f122a6257ccdd8961084a07d4841907f340e38746f1895f31b64ca4be784632e1d454e4b0895f21ce53c48a999bb0a1e1094d448cdd26c638741c781f52106681c6f19284b5132584873895f19926a24678904d1a661094be98d651a864a546c98bdd2e9e439c4b0895f0a1e10940fa98112106638c70e837b340e52fc6f19284b37725840d481ab04de3f3483f5153a2a666ec0cb8b50b3774a8c8a999bb16a22db425e9a2d16c55d3e65a92a717562e9cba792af23125ce2d44c0e33512697abe4d74712b54a16994814708c647fad03ce1d06f652fc7e68e03340d5f4e4b082013559439e4b084251aca350c94a92a71b262f744ae90e7032e06840d481ab16a22d8c8d98fb716da465cbea8bab255e53c4be78ba723125f6c95897d3250a257c699904d2f926a8c63257c9af925f7c82d9596b5473fdc4ad5285a50a34c4be990e71c3a52fc72d8e5d12c24a549538197236606845b18b511f6e2db4bea8bab255e6a8ca7897cf174e46245ee97db25622574212826f19e2465c66481ad196635946a18d9312b631e426b93a331aa4e745d8853533e2496c897949731c2534464292b522f21a3cce08c8f2fba31b4bd897df0c723dc4d4b8952a2f334c45d3918912ba4abc8cb8cb310c21dfc8bc895d10c21dfc99e9828a2f34f7cbef9178a73b256c26b8c791f6e2db4bea895d232e32cc6a1939d2f6258ec64292b528e64224bb092bf19aa575c67496032aba4e646a98d552806123cc4b97dd18da319419696a712a96a5e0618954a2f3523cb9c58e1865a3192a4bc95b09ae5a9c4aa5285afa6439c70e94bf1cb639744b09295254e065c8d981a116c62d447db8b6d2faa2eac9579aa329e25f3c5d3918917ba5f6c958895d084a33c48cb8cc9035a32cc6b28d9312b631e426b8ff72746319421f88610efe5344cf88c8512b22ec4ba792b52f6242246369473257e5f74bb08c8d191e5cbc66a99c119d25594b018f57250a57246728cd1197a51b4b8f8fb9173a60a49ae86d528315f4e873826f32fa439c0cb91b303422d8c5a88fb716da5f54d5194f12f9e2e9c1378fef1762612c897974f12b24a545d59189254e4abc66481ad1b262f74be980c312a95f4e4af97db2f6258ec958895d1aca254c4329659304a5054be9895f12ba254cb2c8acd1a6233c48cb91b316c62d44659863522a22b94c568c6f190e525c95a975d2ec24afc66a95d719d2580c94295c919ca3344a368cbcafa7231c7b85aa381ba2552873d0e709ae256a873c961084a439c1038e1b27de256a873c961084a45cc25284ad28662574430963521fe256c18a89552bb6592c06189951e6a58cc4a98ea1322e439c2c6865f0b664054795553faa7e257ad5bd10926a94a96b6792a4a9872ecc9b0cb9d21764a3aa65c73d1262532a8f3d12f2e9a4922b77c4dd06125bbab26c3f32c9954fe80e953f1416479a930c27504e649849b089592986255406180d901aa254c4ad9ab709ba058c9f754c3a986254c0618954a987530c4ab936112b26a8c9309a8712be09d4139895501aa2584d56853512ba496c432912f2ed6674cbe999b912b540c62d990caa98724e4a61895324c209d4b18886b12b6463c81854c381862552cecc95902d26764a6198e11c4a45e2962cc792c76321495a947321125d8466a92c52bae4b3467496032aba352c6ae929b21423eec975915d1ab2351c69b95c919ca6a5c66856b3ad6625629b0d36112b66a9c4ae89550186254c432967135464984d43895f04ea58c4d5c90e12866452c4ad926104ea4384d53895d12aa030c4a98865350e257c5039aa535564384a199abb26d56a96d53895d350e257c48d827324c244bcb18895b12aa030c4a9886504ea6a9406a9aa304ce3f8487d8f4d042a5dc43939ab2aee340748709433216a46ec39b81433519452ebb59aab26da5c1c865877f0b12255c3e086410cce4ec2b4dc95b05d65a6ad55c4c53236674c4ab536184ea4984d5a895a9eef3ddc4ab5aa792b6255406a926104ea135cd53917727dd6a9e26b89550186254c06a80dd354e09cc93099e126c26a8cd43895f04ea09b4b1890e1094a4fbcd5585cb0b92135c8709173094a4fbca1990ff1e6a21ac42987272296594c7955aaba866) (ReplayFast.packedGroup 6 0x42be438976c9c97392c70390aeb6df354c45d8d54b6db0c5c26b84ae9dab3b544ad5b6bb6c25d72db4d1b3308a5f02b7cc2432df16d9e95297c0b6cb33a466a9b63aec26d8663c8c80b6bf25542019532b6bb32cc3f48cb4a12f255404e805b1fb602fc84b5857832e615ac2ad85512b96d6e945978cb6b358cc3988278a02b432c80a8f2aa8a306aca285a0d8826135c1849a0cb1f7098c109595b92a60a34cad58f7a4a263dcc7d4f5da03a18e44af850f1eb95a364639a8caba70ba423384652ba55ea628d97a8aebf257c2099200b67b39ccd9e56f7adee5f54baf968d25316d5e107821124216d562479b4cb6a75f04c0157cb81225f2ab9dc58b2e7554464aa840312aa256c4ab99e32a216d46bfd93872f626d3e85d9b32b69b5724cea8ce49c7b255c02d82a51c794c261f19308b6975f54a328faab6935f04a328fb8b68f109c1759452b68b135ccf853c3918e4f0aaadc957054a556ac4ad0cb35f9613e40d984f312969ce4639a72b6873f34d9d56adad5a0dac8765941afb6525ab56d6ad328146ae8d59414b6833f844065b3fb59252f2d9ed1c31ce263e2894c95b237644a47945243a486209c4118f2eb67714d40f79ac6b6731d0c9f35b37a5325f02d39c58534e56cd63bf88610f956cce5d897c0b66325643aa9186b65f163443587c4a61713649855b2d92b22ecc85d9b2b977662f27d5cfab2faa5d7cb469844b6532d44c225b27b6126a8ac55cb51236662aad67d18b2f8a46ccd678b50b4bf4aa4d2f5b0d9f7e6b249579b0536194ad67df9ac9255e52f4d864f51b6123d42bb0cc9d2ec1608e64e9822aebb3274bae563bac764ad2d92d63b190d5346a6892b4b64753446434fc397a63f0abd8cbd32f613d8e7b18ba8b6433d8c5d552a79ec64a9a965d2cb17516b269658baa9f7f4b2c9535489a9123efa7dcd4891f71462ea448ba6adef5bdc8c552a3adee4a8a7d5cfab23154a46a199181095d5b0618496c09c07380c795532da65a254a7d2cfa5252168f61839a3ca8ff51fc4ad514ba2962582bc5d78b35916926d24895ca653379c99457eb9f4a5faab05c9392c156c7e32e87510e5e1caa800d00112b1400e32d9002b5576aac4ab5ac3860e6b0aa70c41f03525382ba7cdf32e9d6a26d448960b30b66144b051e7920e479ad42c1eb35094bde97b8952a03f146c80f5559922e5562b22d64512bd6c76748994eb3df0a64cf7512d83ee44b2d19ce8b3465536e20a94dab02b1cc4c0a511781ae445a90ad21512a56c6e06c8311035637f2d1bc42b346d69ae6f19a6a9eab3d544ac53858d624e12d8cc8190f0a426ad8bc95515ca512c9435b158cba5054d4d5b139fae424ad88c42b270569ce3989a72b61f17244075a5fa55e697a82dc29120b56c36bed8f7cb4bf697c7be5b0b92b22ecc85d92acb6133eac9515b0792b22ecc85d99bab60b25645d8919933756c0e08e808d01f16c062099284b5ff135c9af58af86be477a945d28b315d5d9669992c12bae56d4bb25afd90d617ac429511786f2445ad7dc953260a48fad7cd43333c9643e6f3990eb5ef69647965af5ad9248dad79d6dd2c09534e3d687bd21d1546604885152a3155067bf92812a8154660fc9518b15f62bca6958ff9fb6039cc7f5af1ac9e6752d77cde91bc25f34a8b4fe79fce3fac8744ecb9c9a4392760cec11d964942ccfd41d333d59869779660aea74cccba959dbb3b6257a7cacf9525d539b67369228b5db07bc9f45aeba03a3d343699506b5d3646c4ae5ae79bea37b414690ed011607a48d15ae592aa030c15196aab5c725847e69362b5c325540619532a003255c150820103424002d6fc671203a50cc9145add8b22011c3375179a2f22582d6dc9532abe3f6c046920ca49f25644ab9473283e18fc86e924f203642bad6cd43309761f2aac9c14d21da564ac1fccb525de60fad6bc7212aad6b560619434b5a710ac8b95ad192a6163491c5a3fb47e254ad67d40112ad6b369bc987aad6b0244b5a4e099c1238448465acbac6a17ac13b5ac99e5618b4d3a5ac78a2a4b9e2128502aec75d8c63c92e6b58b02447225ac387ce61d28e2c40709c24712d60d71f1ddf685cb679768b3d725741fa99eab39706ac85a54f992ae016c27194f89e1f3cbc31c890925fe3c3aa31d0a11f75533617594bea6a706849a9571785d65a42d59d91b12ad6ac64ab82a5356241c2860c95d01124302bb8d01d23fd69bed378672b577254c2db9012b557016c8285aa5a3624d9288cc0912231452e491904323ad6ae6ac59134b45f3a3474488c70b0a68ba800c95712b213648005671ac661cc413e5aa781aa445a9ccc40301ba0ddc1eb571b861e521ab60c95f05ba12ec20996c120163f24b8d50038c82400aa39c70104922562aadc95700b6556a8d7c2a309ae101c29d91aeb52f25840f78feeafbb0c24b575179884a6ab2a4bcc7912b64ad495c979529a14e761c68cdcab2f0d8cb56507da7aa49da82bc42b20ad59a61529668ad9b0474b664e6392b659cc18b840300b6398c83e505b832e427abefc1af34516a8e4ab8b6323665f3ad2fd98d2fb56676cce8670ae7325642129000afcb0a7cbf258e3899e13544b550c790d6431aba7cded1bea59babb7d76f1f714a561ce839b04296ac64ab9ab12bb56766d088f2cae975d2c4af59fdb3fa4e5a733c5812965))) (q (ReplayFast.packedGroup 6 0x3eacbda515d8e8645729bdc5e526f55366a6c895ca15f42bc4ae5a739d1269caacbd5972d593c9e7938f250fae1bec86291029d1f3a3c7499a74b527104cd4953299bc64ca2943d18b250d514618d9450a3db47b44ac5489a3165222d69cf5f35a56a1620c9a84b63b3a34d8e5a338be268caddadbb512b5462eb7b918ab107620c2385717851a5f2ace1d6cf334d640620984d932016ede2719bb6b2fb07d4cbe57d5b7ea67527a8cf512fa94c2e84492c0b7d76fc4be85bcfae6e6f3ab77d46107ce5402dd4d1bd0d426ea2b48c9391e41387e04e8e1f1fa9620eb1b98d933e148ae092922ab0b33a74c2c5bcf92b21ab4de75ba1b742256cc41969131062554155895b00b66e84b77816909b2258435b8909239e6fac93388892616552404d956f2a855a4626c8169031e2554d1481cf0556016ca2084252d22670cb8b930b212e4c4404d993f2a865f7c1a29110addf13640c7893912c25bbcd268dfb37ba6f9421290ff12ba45fc48d877f10c24cf4c3d588392b62554dd08959339a5104c419847062a6ada9a3c531055e4712dedc31532955c16c608960b7431cc431c9a2f3742256cb8294310cba162cadf86930cf61a4433f867d37b6646c4ae9347265e25529a3d55912b21ab48ec81a1210210949da991d272245ecb839346b7b72584ded86b70bde4ceab82c95b2e0a67344ac81a120114cbe212971702d2137493a98c734514026a7c8954ae0b256cc8d895d2e0a40244aa5705ae0a6e840d3895b12b2255402d84253236257426e932f0e2e1c941529b891eed5c16398895924c2231c31c8eaf12b6255402d84253236257426e970512b625644aa8731118e18e4337859138161ab49308eaf2b7e016c212991b12ba13747ad98f1296e3f340d0972b20a24ff410481dd21b66784d7b989931ed5c160d0955b054a5c14d5f93fd33723d6486d820922cd702e02d81a50636482adedc9610d6e696a9a3c77b10be4ef2df2c961084a45e4a589be4a01340249a353898b164e22dd0c727127225844aa873137426f6a9a3d1b724ea4c327bbd4b71eee550c9f78f592036385c8b3d9e122cd4d062c593409fbf25640b48fdea61b4c34b8b8f28b7d3172c40555c9b7e267f2d95c95917624664d9557679a66364c65f8cd719d2580caae97671a6e5724df48ce4ab7756ec9a35c098966134c2565c078d4a6aba920c4b90a3e0fdc9205c05a86612f4a485c03a0d647fae00d0ff095d640625d9900b7ff2b94c5998450bd64ce45b25b0ba54e6c2adfed36f23a96feebe693251e516fe65679974b6cf6d9cb8f5badb75a6142aacc9332ab154a62619528ada32b3cc565719996a5c62b67d4072d9e5b42db0db6130456f9e57b861715e95cbe5d8895928da5f44b9798ad1d366f9adfbc95f0a225aeadfacbc928e62f1adf9cdf71bea3b52df8ce951d2e5a7adf7ce9d1d3e5a7adf6cded1bde3b52df5c96123a24c74b1b9584a5b34b6415956d1ada25032df4ccc919a14586632983522c2608ad5bc209356d55664349558b7cf5254bf652c7ac06364c9635be5ae2e4c42df1cfe10efa48d2df0c9590d5a172437998f6aa835394aa05bdf8e5a1d3c3778f40b7bb50ccd165bdbb186254adecc31732fd6efe20a9bbeb7af24343fc5bd5aff66e52de9cf5f031e6e82d7bce3d35ed6f46bb18cbcb6972db4da55bcfa76a4202de6c8c30ce15f7e0b197df244d6f2e35b8960b72f2eccdcb8958a27b4e4489e5bc9854249841415bc7b78a4664c5e5bc5af8a6cb27f6c961084a3fb2de1d9d525e15d96b0d8cb521125d92ddfc377377d5d966c8961b2eca6f0665a9840b77f143caf6513da27a3cbadded7d130456eee87f9afcb7730c54a1c5ba3a8664382b97d7d128da5cbcdd1551192b60c5ca885bb7b1a2658add4dba923796ed6c399b98b76733741e28cdeb763501c8a85bafa9ba6d02db1cc6d36c55ed6be297b523156eb695297c4b523337466f99fd078a0ef4d485b97af8a6e5add5d7c52ff56ea63519a94b74f3cf476a5ba5a92a3b52dd1d15131596d8ed929b62b6cb31b4b019b2536c945ee212917ab74318e4b46515d8c726602975d2eb1aca4572dcfd26117b9383e43683e310b143be4ac8ded21dd381e7038e0f2119588e4839622b73b257c886975eafc725645d990bb2fc56d36da68d36b7371444cab5b99b08251c4bb05595a1765652dcbcbbb372b42ec9c35b93973a6d42b30d6612b916e46298852b12d55e5e63c9796b71f53b47da5b8dafc260d2cb4c8c72cba5054cb48f2eb603135cd8058f392a60474c7958fbad765b92b65c95b06120cb4b6554d981225362d52cde71bc6064cd525921b2422572c6bc73131ad63162928091318a053412198faabf757ec4b05b8ba2d6484cd7d8591314d6e2687f928107aa2142dc3d0ff10da0f444295b85b60a2e74cc65b83a4c24212d91cc6d36456e06118823323956dfea0a8f2f0b1669ba761c85321fe5abc4ad5a83b506257a91dd23b1d86569adbec9532b5616dc91d554b887a552a984d30912b9660e3989982b2db50cccb65b7b8b92569adbcd5a72036643adbbc209297d6dd66379160b07f3d6c13e5661acc260fadb9c46b13aa11badb8c16902ca25647e699ccad933a54b648fe2b20f14ac28492e69c9b3934c83570589c638f298dd31b12c15eb606a81f32f595e0e4ac97832e09) (q (ReplayFast.packedGroup 6 0x602683d928aa817502c74c9808b833196c80a5c1786f60df4a5f5c15a86619c2e09c95f0826149494c94d516a2525483d84bd31f56e0e9d996031eae4bb49788cd12b9660e669c9be51a864d1cc1c54f79a726f94d48533dab964cf2d78daf12b954cf68bf97e71a62413499e50db9a726f928bfcd3737ca4d1cda6917ea20f441cc7184acb8230a2c0f482a3252e576c13e5bc3a90e065c188830d31114b3e83d9be733f97026b018f572b965f9ce0492d1209a4b546988fbb369a4b3adeadb91358d46368c691b337a960de6a192c325da580c7ab99a138125f9c6a98d55280660dc2479bc2a68f350c9685a919a8660da8b3d1511f713d169dc8f44a14358cc81a4f6d85163db2e06cd33196a350ce06529b9a66257c69b9be528264a6c94f90a11f7559be0f495b337da57fcb3750c192ba0de48605765a58632d4a5b9ab7197a4eccbe89bed33f93d1682f8f2ab81b3324e065847a582611aaa5c5cb2b4d5baedfa9af0b0132e74b8f90e72515611e9649877308d52de66492c319a24444d5b518d97622eec4ac9387231a6d42d95d2a335457026b018f571f4e5f9c96a8d5d259e3eeab63d6c712c15cee4b0892323a140266a195632011678e4aa82a533c5611e6a1895f1a664134c234edfa53e3eea854c95515ca512ca445abf854a6afa887d1bd1e723374adc838f221d563eaeb8cbd259a5f4496a9bed37e24124cfe958eb7d3248cdf4546399a260bcc3b92c9308d703e96a9c0eb06f4b44c1b51a7ae4e357494d92c12b96575c69b8fa71a8e469a7cad1651f2a518a80cc0c320313fe63528ff8a8cb5194b7b5bd99eb26dcad36ccdd2b7269b2df0c59124296bde6a18cc9376a4eccb018f57197a3344d7b4ff1854a3fc40d093a7041266e2aa0c1a122f563de2878fcd30956ede9d98cbd2c063344ddb5af7b5ee572c69897e7209a63dac4cd0972b966262ddbd5cb27f9620e7928fbab5ef33246a18cd12222580cb9392d1369a6bdac86d5a1321949961dc83bf12d54f0666e8cdf077a0f149e056aba5da421ac7bd2cd31ed6266bf39898b69b350c6ae8d5f1aa63554a018d47091e6d329fecd3327f96e86dd0991b12b56d7e4aa80c536bd52ee6f994bab45342049bf847d2e6d5c162158415294d6e864aa895b09ba6e844af841312ba5c14150816924c2068492091af34525aaca9981db24ca4a041ff901b2726620ab55d6ab250a255402d9bb7221a3cb4b1b852f33e2075ca6e9540ae0b25544ad805b09ba5c1435b89390e626e844af895912460684d4382a537c26f6408e94f321523b7c940901b0e4a497438c9a31208a0734cb6973ab7b35c144ae9ba112be24e44ac9a5712b65b04632895500b6248c26e81a137c25b3cbf69241054a6a1c8cc8ae536122ec47df86b708261cc4b83996d37b233246b294b126ce69948709c0916a233c4d7e8fab31662b3cd6497c5360a6cac95994d1296e1974c40875530123f3427796eb02ca552ac04d8091e7237bc08f8f44b0132554152805b30125d9463c9700a96f35944aa805b296e459cd485bd983426e844af970508265c1c4ae893912b2695c4ad96c118ca255402d892309ba6f84b6797ed24820a94d43919915ca6c245d88fbf289650b4dec8cf135fa2b3c7a89ac9360a4acc6b294b126ce70245a8918b19926caca68934735226204e088f391bde047c79790db29ee6e0ae08c95912ba5c1449c895b1762466449181a13742257cd438955054a490402d84dd37c25fb4b679a572d823194dec8cf108265c1cd7e8acf32da3594e04936716a233245729b0928963d44d649b0523166cac7df92b329a250b4a5893473522197439898092eca31e4b804f45a1b66e0c9409044b0134e5ccfe815f2e760732d48c95528962b948c58bbb00b61374dd08b6520a23ef4c018c6d364a5d9466e8cdf35220f042039808a68f255415293471ece3d14141852b278253941ff9b82b7133324dc45009a59a4022e07d2cf2091703696192ed259261c4c23570592b66e844af8961083613740d090a3062a52c44b0841b12ba636cb825465a8ca5f3a72acf2520916a46d488f391ca96bde84b9af6a85b0c54a16516786f60df4c6399b89ea33eaca328f50b4db6d8c63692c31902575c96690971f763c9494d8d5d2e4e580c9d992ad19be33444159a6ca7fb34dc9fe52c7a57e4eccaeb92c6b1ef425cc4ccd5d35ef6bdc7dd533da5a24cf2d26cd371f4e6934a09917fa5aa45fad7bd29b1e49563eac7929ea7fb34cc4af9a4d28264a6c7928fbb21434284c78d04d2ab9702e69b9a4cb75b6104dcc9bef37593ddeca598fa9cab337466f9397078a0ef472a5b89a5863344aeb92ad259a580c804d2d52e4e41246ae92cea65f4eccd5bd5d72c06611e9669727267b4b546ae917f9f764b3e94d929ea10f339484352f3a5e6356a7d3cfa7259d6f967d38d4caabb55749675a4daaba3532888ccd719d54b0e66a92c2a55b33546754fbf9f7e4ab2953d2a725594aa695492aca55f3efc95757dfa54e4aba988d2a9255d4b566c892d4a5433644950529f9b224a7a84bcd9325a969d66c992a09e4b364c94f4f1790a23c5c42956ad9e9a471a715c93912c16b6e6f29adaad933a6cb6455d3aba62562ac9cdef2b256c563989b14b0b33a54c2c58c1b1822582c27c817309d38a67108e291c55387e70f8958af6b) (ReplayFast.packedGroup 6 0x6b7cadf57e198de6c94db58e1f2fc260d2c09c1e9222e52fcbbf5625ac4a604c7964e1fb6c24f42c50c96108366284d52819931814f469619ab7296e4f449d9598792be661c4b0841b19662574699895b173a6cac5d292a3259666349578b6312ae255457291b309ae41dc4ac8bb117763f0c9588e1f18ca5344844997d1992465c95f8d6526ce2d44d9b908719e2575cddb895b330e25844af841b09ae65f48438cf1173a41dc5d89367366e35944ac895d232e332465992a325966caccc692af15ca25547e192b11c3e3194a68908912a616344388ba51776413469989570cba1cdc2f590131e9a707487f95c53252645c499893710f6230cabf980336c670f2e0ec1f509ae106c288935f20da69841328214b76f2f74a0597b118de60d4db19bb6a10f0c5c1c0837f33f1387e4af8ff712b547f69999364b30f2574cc3895f209a255c8d98cb31a66256c5ce9b2b174a4a8c965998d16c6254c4aa8ae5232e47f4b058bdd2ffe697cbed8b5125326d44b1d90891c3e31946369b632582421c67895d71aca70744a9895712ba661c4ad895f23fa2554b0597ff1c3e421c6b28d3319662b349518b9d25966caccc68bdd2fb6697c5d291b316c62d4494c9b512c7642248cb8c6536c64b0467895d718da07d45728511209a536cd4296dd1992576c9d9903d2c0652fcaae8e152df231e46409ba5197a3344ae58d3737ca3574a0793f2b83b2ec4a059835197a60bcb01955d19923344ae58d3737ca35749f98d5925ea4bc49768c7938696e96dd29834a10f32cc56692a3173a4b2cd95998d12a6255c4ad998723fa582c5ee97db34be2e948d98b6312aa5ffc5a8929936a258ec844895d12be465c70f8c6536c64b046368ae5209a34cc66493b3259231e4640908701ba7074bbd508797625cbca058cbd386a33446b292ed30ee421caae8d3737ca3574a0793f29c3f256c7fb895ea3fb254c4af89550a22104c26b895903de536c29a96dd2d6646bc1519a852bb647f418b838133f147f68fe90ff063646ec70f809d0482573cb0e827d051e082cc0d84a133b947f64ac8955054607bca6d96dd350a576c8d785352d66104cb5484d733f212bc70f809d097212cc12082472b9e25ac0949962b037257cc0d91fd02524432dd3d2a3173a4b2cd95998d255e2d8c94c8ba52ff66d3c95894d121124afcaeb92cd18f25c044ad9b513732502cdd39c35276632f497792ed2c06572c97897271a6e4bd49798d5d1f29661e56692a3173a4b2cd95998d12a6661c4ab9c412c162f74bed9a5f12b6257c4ae8cf1082641348d98cb3174a2d8c4aa8ae5365a3194a6890891aca4d9c5a8929936a231b4db18c79190256acd26529ba81670d2ad5ccbd306a5f44ad5928ab65b256c7fb895eb88332cc56692a3173a4b2cd95998d255e255c8d98b6312a6256c4af998738822d4494c8ba52ff66d3c9589b2d18ca5344844895d1a6625545728d652c162f74da88c6d36c6465c9608c79190233249d992c9253625748cb8b9d25464b2cd95998d12ae46cc5b1895312b6257ccc39c4116a24a645d297fb369e32ccd968c652c162f74da89b63255e4ac4a6890891aca33249d99715197a3344c23529b97625cbca059c35197a4bbc94d5b2d92b63fdc4af598792b2256c4af895d330e33c49518b9d25966caccc692af174a6cb49588bb3177642ec209904d196634cc7fb8c6529a242246b29367366e600cdb191972582350ce15598792ba25644af895b232e3324d808317159a4a8c5ce92cb365666349578ba5365a4ac45d98bbb2176104c26b8957236632cc5b1895312aa2b94b1481e901ba0a8c5a89b3733ea600cb1d90890b1a4d7ccac9a611fee3194e0c9b6318da19c49d986931aca611c6688cbd306a661c9475c3192b242ec5d9895b173a5c7c4aa9857366d6e96be89ba5251558964aa81272c495c565ee8c7918ca2b944aa8acd12a65a1cb8a8b5136a231b4a368c8138624a2ae1acb9d159a254cbc69c3537de3cf4b2797e8b74f31b4dd35c198b1a197ce0c595992a61794cac5ba798f23204dd35c439e7a6fbc8a85bcda09e6f344b65c418826135c18b9a0eb0af6a949b3841d30ad70fe0f482a31d4170f66a192c6b877085c8d1963334c170e62d99368b86f0a3ca415077a0ee2582917c8fd245d70d65ce978d37e66fb476a915b38696e66c209b9937e66fb48ad9386b66f2d8cd9b8956b30f525483d9986ae2b4a644aa971516a16e9e5ce8acd12a65f44c2f9bef2ede4544a4a9ba6b86b52548ac5c3392b20a8c0f48df31bea5acc4d09782af77572cc4b97bab8635f44e17caf715ea525430a97ecb6a761049975b5ba81a5fb4dad546fb1626dac8cd946ea9cf2e74df99bed37de456ca739b52a8172e7456692992f82502c4a955ab95ee2bd4a4a95ab2fd95dcebb98f2eb09f613c8584fc3973a2b34d958ba517764a8c965998d12a662f47e190e72edd70b6b549c2cb69f62f4da78fc2a4070e8c9015c2dad663b52a2fd1972b96517ad9bcb5123666cdae15d80f356d70a643897a332d1709e2f589392699709697f88f8b84706a485b5c218356038c8385a8583526a12e0fd5ff053e09f294dd8772535439edf390e6a5375aac94d58479a66611ae0ed11b29b606ac7f258939fc2624ad26cd3312be33248cb92bf27663344aeb96032b966932e0dc29f04f9)))) (q (q (ReplayFast.packedGroup 6 0x394ae1dc95310d6231c2c69969333a17a47a2542d92a6636c4ab93b92062707c0d581a91f9a43d429a895331b6255c9dc9c1f035606a44ad90311f9a43d4b1b841b10d6231c2c68f5f0a2250b4a5f8f330112432cc769c3b2ca650ac4518f2b0ce63a2ca0a88eb2b513b3eaec9627219540c64ae910120625762e0fd8db12ae256c4aa89532c1621ac463858d2c9658cc81a88a30f8643fc8365a93973a5f44dc69bf337de6a4ada9cd3312be4134b4f9b52b38b576ca1a4ffd9ffa45b29cdc7e3248d6ae60fb81e903ea6ae2baccfd107be0f5ac18dbed31ba5742dd8cacd296e52545ce8b512dee2e94da89bb11d3a5b3add8cb9d159a2d44b7b8ba512a652dcdd89b50a9134a8c5ce92cb16a25bdccc68ba52e1e62f4b6794952911439e94c8b9d2dee2e945dd90e6b86f0a14e1b598792b23cacade86412101636ec6d895b330e646c0d0895f330e3ec44ad9bbb12a93d3e4ad82eb060a3d3a807d00f306166266fb99892eb16f560fa837737a970364af84bb37396656cca895ab1b7636ce0689611272256c4a9998712be06849cd569b92b60354aed91bb2d35636e4af99871f6225544ad81a13775652688699491e597036cc3895512ba70344af895b12a6636c20a94b11f9a50b4ce281a1273570364af8955330e10544ad98db381a52c420a98c11f9a50b2e06c93903426eead49d2a52fc552de5ce8b512dee2e94a448fad270e52b45ce9b51270e5d969f196ceab936fb4ae45beb9c3e6facbb25b5b98ca31e44ad8cdd19be56e41e0882b36b55baebe89b8d37e66fbc952982aa81b319463c895b173a4bc466e8cdf2b720f04415940d2fda5bac949585f98f25ec4a04985ea3531f44ab25195978e2f248ca95650e0e3de2873d7c121cd459e5ce8ae51f562e945dd8955159a459c9c397b11e7e456c83d8fb8ae1f2e74bfd9b4ea2cf3eac5d28acd12a62eec9c397b137ea459adddc4dd286a428c18a95daa7371374851939b377549f6a1a81a1083649f406a970eaa37546c89991a8b863106c9d397072a25611e4298fcb21fe6662873cae512aa2b344a9980321ce42f2c2bc959176642ecd9b9802b8275374b8559dda5964abacbecf4d226d613676a984cb4ab257c0a79a549d13135cb445c4388d6273c23454e7b76a539cc205ba5b05a5f44dd29c4330554a6e572929b12a96e966328c6d19026e92704c95500a2382485f4e8b9d163a242f49192b30f257c4ad998712aa65f4d4281e920ee254c43599dd382658b488b94beb827256c4af998712aa65f44a9907719922e7456692a325966caccc68b6315ca704c5d2895723665fecda792af256242ecc8b963b341a31946369b2536d6615c5a8923d235e104c2928cf11a866c04c239c3115ee2bd4a4a907b025e04b4c7d8f2d282e14bc7da5c31a176255c8d98b9d16c62b344a99c31383a4a3aceec2a30826135c9f79acb20da37846f480d5231e24e4cee523db50a536cda1837d035666e2cbec95b330e254c2c6895f0a4a21accbe8acd25462e749659b2b331a4abc4ac8ae512aa2ec47e192b116c6661ce09895f209a256c5d2895712a646ccb058bdd36a258ec91e94b7032e06a40d58b51281631bcd929b6b35260c5c06e8fd12bc20f7cc1a916118ca33246b29c0d18f270d2d49c95915ca25545d88fc3159a4a8c5ce92cb3656663495792b1174a255c8d98b63330e704c4a9960b17ba6d44b1d94b7032e2d44a058c6f364a6dac4ad8cc91a8648f46789846b2fb2584cbe81f506fa0decd4494bf12be6a4c209906d21c25d1c87f9433028e5e043e184633805703665f8cd122227032c23c95f209a34cc6b29a0d306a387aa5bcd43247a52dae06dc0d232e611aa5bc95915ca25545d88fc3159a4a8c5ce92cb3656663495792b1174a255c8d98b63330e704c4a9960b17ba6d44b1d895f12b66a4c6328c6d364a6dac209904d1a6635949b39ab516a233c4a05983522c252dc65f8c79386948f64ac8ae512aa2ec47e18acd25462e749659b2b331a4abc9588ba512ae46cc5b199873826254cb058bdd36a258ec4ad97ff16a2502c6379b2536d648f40fa8955035606a47e6895f082650b4aed9ac71a862f744ac8bb115ca5ffc5a8940b199241346998d65341a3194c1a91612586707c18b8cf12bae4b34d058c793869707e4af9a0d1aca14c42958d4317ba25645d88ae512aa5ffc5a8940b199207d4209904d09ae34cc25784b90966707c6328bb118f270d2e0fccbf19a2444496492cd341633c49cc83d9383e6e4291ed98719922564572895517623f0c56692a3173a4b2cd95998d255e4ac45d2895723662d8ce0989532c162f74da8963b2ffe2d44a058c6f364a6dac4af895b3526458496181f52c960a3cb19983518ca350c209852535161634435904d1a663594d5a906d21c233c487f94332bae568cd9787c334c240d4966906b23fe48f4d6593dd35424eccb0197271aba4fcca078d372b96334465f8c79386948f687f8cf112a625644ab960b12aa5ffc5a88bdd0b1a46cc4358bb115ca256c8c788572ac248f49a488eb1d9e1fb4ad38cb50ffe337cdd35a0b9a8634cc4af8cbf19a24444b0197271aba4fcca078d372b96682ccd057c3a97e46ec8515c3197ba07a45b18acd386260ac5a897c3044a3a82c8bd1b32ff66d44c018bdd2f827076b058bb2b76f19747af9070b5bf) (q (ReplayFast.packedGroup 6 0x6a84bb358a192aa6014d599bbf12a65ffcd9c5805b77e255c4a993e710d6601487f8955274e58e4429580592ae068485a5bbf92b26acc4a993e70bd61cccddf98050cce5684c4a5bbf92a64f9c4ab81a135fa43fc6fd5c2f9f82580a9f3c95d27ce70bcddf895eb57b134425984aeb85f6acce178953348e6ce2e17c957062e068485a53e7862e6acc9f39c2f12a62564359886b1246691cd9c895f0836135cdbd523b92b2254c2db86f32475693e2c491212692693adbdc58d0e862564ad09a7d26be3e0ccf29779219650ac9c89b7b1e5d70be4ab81a112ae255406e82a52a214f9e4ae973112be0c5cd598953348e60cc3a18f5f27ce37ec4ab504192a616c48205b8d959a254cbe89b8d385e4a22bd2d04d1a6168e69779a38b3bf440ccef97a49f833f04888505d99924b0ad59dab320ba691c4ad5ba598ca31b46408b9d159a6e944a956eda4c25bb29fcd47327f16ace4a998db3566257482e895b2d5e43fcaec5ab3a0ba6acc4a9886b0bd66af4bc884251aca2b944aa8cf118ca2b349518b9d33ba4b2c28a91792106612c6648959176214c41bd837d12b631e4c509333337234c4870932730d25cfc0a184b70986255c5b19b2b1f86118cbd58ba5331a4ac4a688d431aa65354bb78bbb29ce32d41459294a9cf3194b80908929ce69b496397d530056af649c8ec2b7f769b4cd892c6b4db3194db19a6d258d680634586350cba6602d56c955051649848df5ab3a0ba5ffc4aa58eda16a256a898c73710d6231c2c6913131d9414602d86a520a1707e8de87d935295d96a569764a0bb254c82e8737383e636c463858d10d617ac8099ad13566257428a8425355a612c841895906f60df4b1b895b340221ac39b88c70b1a6824ce99035205e3cbc317942b20de432c75c880cb403255cd0094b1318e43fc8dd918f37f66cbca159177357a4d24797871d214d6ace4a987372bb264f4d59895aa0bb707cc6d88c712a6163482e895d2bb21dfc43890ff12b61f0490c842509ae4e0c8439a7d12ae612c7d4895521fe2574438877f118e163406e95e130325ff478585b3282a432c3178672a43333c44a998db20ba257443888c70b1a1dfc3e0895b2bb243fce0f89552432255c5b191b3327a58cca168f5f03525e7cdd897232ffa440cd4b8e5b34cd6ec64a998db20ba257463c8c6517ba2b945a88acd25326ec46368c8112b632cc9518b9d25965bdccc697db2e022e94bfd9b9933ba4acca6890891aca707cb978cc9232e4b0cd7b5899ac064b047ab92cd313164f646389530b1a6564c9e9034a0bb256ce0f905d36a16686632985f36c16d464a9886b0a2a707cc6d88c70b1a255490c895736a266841bd837d297e5ddc81e987101b210cca6f9227285a67da913d2272d856d464aa8515383e254cda8942d035606a47e6984ab6a331949518b9d33ba4b2c5a896f7331a4acc5ee97db29a22e944aa921916c64a644ab91b336a231b4d929b6b199225645728bb1281645849619b8d12a633c428a8d65383e636c463858d206a18d463c84253096135c1bd837d33f252fc87f91bb2bb2538c65a99d535ed489e1139226b34314548e49aa7086210cccd05c1fb1b6231c4a9858d383e1cdc91e895d0efe21c448397a312b61f04785991b12ae1974cb4523da47a561ce0f923d12b2256c4a9895508060c5c930960b12ae556c731953903420a94cf18e1335554ba65a88c6525d25e34d0a9407312d6b065ce8b5117623ee44ac9ac13055707ee0f98db12a63fe491e958731b6255491e965112ae25649dc895b062e4e641ec83e10806254c9e393a31ebe6f5473c96e189ae477c85f94dd05d64374a8e94bf2dc25bc2deac3770a2a4b9c298852b01ba6f54e0dd5ff383548f6e0f98db12a63fe491e9a9112b6254c2f587372ac2668c49c851512aa55bcd7e90ff2b8224e44a985eb12aa55bc435873735a25584c6d88c70b1a6824ce990a124c20a8c79782431e7e5892ae0c9570556016c0d095c12a696a464a989592c16255c49c81a135fa43fc6fd523d92b648f44a998db383e3fe4463858d12aa48644ab9b3b2dba0df4a5f99b9285a67dcb3f530786fa67e2850d6c30432407485059a1a97e61c6aed903ca47b256c6b2895912a6636ce0f8d3112aa48644ab923d18ca2b349518b9d33ba4b2c5a896f7331a4acc5ee97db29a22ec48b38c6d364a6dac572895512b233c4c6d895312ae2d8c8d993b9281660d48b08cc91d9e4b0c63c8cb52bae4a6c65e92ef25da4444c3899a11a6e6f949839a90a47b4ee48184ff992ba6444818521992a621acc6d88c70b1a068426e805b054a50d4a169acb01b20354d6891092e0e6cbca1593491e5e18d48328ee320d2486481a8ff8a60f4bc4967940cacdf56bcdf9966eb83f707c4aa98db260e254c435841b118e16340d082a52e0e48f4a169acb0f8a50ac451934935a26abc79786a53556256a983c9550836707cc6d88c712a61634435970703424d6ca1688a3206948f643597070f85707ee0f895912b6255cc6d8953247a255cc6d895b260e255291ec8c70b1a3d7cbcf886b247a2574818877f120e624c31798eaa60f254c43588c70b1a50b481a88a30f8643fc26b90a2a85b58cc39b964ab83f254cc6d895712b6707c4aa942d062e4ee4818939907b2106c98383170a2258b49d1852b0a6252fc22594170112) (ReplayFast.packedGroup 6 0x17a44219acb274e3d6c4ab937f24aa5e2c81a9415202a3cbc7ac8ef9203a1f647588eb520da204caf18f4d1e820c6ccda8fcd244548e691c8eb2a87b254c2c68743083650f42889ade9d67448479759cf9d6e5bd44ad4eb792aa25649f3995911d223ac46d9ab312a6257c75b97ff0e8616344638639339e19b489e88491d6655c275bc95f12b24f9ccac88e911d6236cd5989531d6e5ffc4aa4eb78e8616344638639339e19b489e8eb7365d3e1e4a9874312ba16f4caf8f8729723ac47689530b7f716f47f09bfab2b36acc4a999590e861634a17886b208270c420d914f20fe0df41bd94bf2eee6b444ad90e128662554c388f35236e432c81a91212b4654c28a7dc3112a621aca178bdd18ca2b34951995916a25bdcd6492af1f661634d59874327ce2574659975b0b7a4d646998d652c725ddc427895515ca4e947af8cf10546255c5b1941923664a6466497c5232e42748a7918922a25f6ccd394d118da6d8c84492c12766575cb0193fd2b96334465e895b305a573c9448bb3046640a2e18dab312a66564a17895f30663d7cbbb935922f22572a17cbdd18ca2b34951995916a25bdcd6492af1f66254c2c69ab30e8625645d89b052fb65344a17841b10d641045729c312e6241fc2878cf119920df41bd94bf1aca6174d599959285e106ce18907f06fa0deca5f895512a621ac2c68743208216f49ac8e812c724e9c4ab9015286643844ad585d996a4224c2e9ab332b22564a17841b386241fc1be837b297e25544a9886b0b1a1d0cb8393a7054a58e4d68895b21c250ccad191211e5e4194771969d20a25f1ac2ec95716c66ce48d992992f6a61446369b6330ba50cc81a901d0c6618b486595a322a262b4c1a8cbd1f823344826910f31316176870895ab133350cc4c50aba1563caae18d95912b250bc57289553566254c435858d0e86410420d8bdd18ca2b349518b512dee6b249578fb3360a5f6ca688bb127ce25746599c310b7a4d648448d331d023594b1c884f274e33c44ab8b63199246cc80a9299232e427495f97c52866575cc288c6d36c64eccb0193fd2b96334465e895b305a4384c568f5f28324542a17d9593566254c2c6874312be6ce4c1988c70c72255c7af866d10d625549d382a52c72036406a9ad12ae244249a0970728563cbc3529aab12b570c6d59975b12a56566bff8954b627257420a85353625544edf891bca7cf4f9c4ad596d834265b2c4ec9590b921bccad357f78a0e14ac97350c9813a46b29bbd5db054a4dda9f3dab327ce6324864895327ce21c4d5985bd2fee1d0c9ac995f2c722554151989d2a2665647409c3112ae4054a17895534866c04cb599bd2c49544e4a99ab327ce4324bfb8955313a1d0c43885bd08360c5ccac8e8109ae66fac4ec95f367260cc7af94f8afef4324d23895312aa0a8cbfb989d01b2544c88490ff30ba683a864d3e7356663244ac9ab321921acc9f3895310e216f4c02874326b24b8cb1c89552bd2248c2158ff12bd210acad29b392752255a7f8d6271d023fc426b8957337e43fc18b83152b1a21ec43e922f202a50bc46190e1276a6de4a5f522f92a621c42de87431d02257c2c6890d287a48bca6096d50a22196cd6f50158b1a4054e0c99e4b00b2564d5990c912a66014b7a895eb7f71de4deb5805b48e5692864dab312a64f9c2de901327ce6acc9ac8bb1159a4a8cd59895923323efc6328bdd1f66254cb1c8955274e6cacd649b852fb653445b190c916a24a644ab91b32f8a61446369b2536d64f9c2f485e51aca60144af8ae5083634cc26b904d337e0c5c6788c7919923204b979b611a866feacdfc58d34fa4d7ccf29014a1936014b7a895eb00b6acc9f3895312aa4d64b1c85eb274e255cbff9b38a7cf6acc4a9895d27ce601486499bf300a254c9f39ab32e726ce40cb9777377d43264af850f21925ddc0d481ab1f9a69da864c953083621ac8648853231e4d4cd7f8956b77f21ac8c790b4ae73255c26e895305420684ad29738b37f60148bc895cb00b254c4359ab3300a66fc4af841b377e43fc3d09afeb77f254cd5993e710d66014ddf8e7b032e16343a1895931421acccdf895f12ba06ac0d48fcd21ea58dc91d8d6517ba06845b18ae512aa34cc6788cb517624a8c8cc8fbf18ca3eccc559ac9370a5f6ca68908923662d4494c97c530a26d8c82e95d71ebe5064b4f8c6d209a332463c8c812fa232f47e08cd12c065574d055affb14a1d0c2c6904121964e34d7f99e4b41734cc56689531a86682c8d3978d259e62b273dd9bf27ce6acc4ac98051cf6254cc50895f08361d0cbb39acb1eb617a42c690c70d6621ac491937f21c250ccd979035206e1b5c758576792a61634863886b21924e3487094332b46667273dd9bf2dea257acdfc95335664f9c4ac95a53141693ed278952ab4b2424ad095e51d164bfac50d80512b22574d5989533142257c83f841b06f60df4a5f95a12b4a6294cdf90cb0cb66792ad2ccb517622b349519ab312b246647df8c65377e2f747d9895327ce62844af895512ba41fce189b2b35926e14bed94d121120dec1be94bf2c9658cc5b1841b2106143c6998ae5300a21ac67895132b4a393c1538c791aca5bd48708b51286612e4ad1858d23664a6481a87c32f8a4074319906b30a245448ff8c6d36c662b473d983520ba5744a0b95d72f1a))) (q (ReplayFast.packedGroup 6 0x5cf6d5993d112a617a42f2938f1aca2f7463292a331566b249578fb3367234cc8d9874316a23b744aa82a32c7252646a19b01209a104c26b8cc935f266f4b9e9b3f2fb6534488d93a712a9446e5b19299372e31b4d929b6b223633c463c958f0b7a4054caf94332c4a12bca70847d23766d1404e83472395446e26b841312a616343a18955054621ac18b911b32164d7ccdf868f12ba40dcb169b7d21925f0ab9ec9530bca104c26b9af9209a58e4b9e84d736022554151805b02d206840e69b81337a43fc3d090cb20224e34cf2573d96c6258449186b32e7a32d45ee8c65159a4a8cc559ac9255e3ecc4a98ae516a24a64bda91892fb6534484491d111fe33242f285e91a863594d9c8d3323663d242c6874310d6381c26b858d0e8617942f4886b108e0c5cc859a7d26be1a2c34790aa9c0f33c4ac68c7910fa563ccd38af715ea6f9c86c8615118640dad7cd0ff0f42432c257938d35f142ae3e199e521556e062099b8129e6381c7d1538fa71e3b729e8cedd12ae0684a7c89549dbb3b744ad54c18826135ca604edd9dba4f444ac996f12a621ac3a1858d35662584a4c895512461acc6a1904d0826135ca608cf136f643fc42b928132da2d8cc28596d88264e9ccb6969b24de40d29e8d4992e5f104c9b34edd92b265bc76e895335662584b1c89230d6652644aa8d43209a104c26b94c119e24e9c5b1985197ba2b945a88acd12a64a64bda9851254662acd649b052fb631946369b25176225648cc8fbf1f665344db59b391a6646cc6b28c7919025cbcdb08cc927a15306435831736f53b76a4c84bd032e104c870596fa93225544ab84dd03420a94d5f841304ee03549f756c7ab4221acb63918f232665bc76e99e4b0132b944aa9a1730113a064a9886b0e86163482086b312ba50ec2de890d0ef21dcc74094c1271a5e2c76c9419228244f2dfddbfb1e5d642e18b9ab509ae3d7cc85558f996a31b4db18c8120ba563cdc45bebae0232d46369b6337d56adeb80984120ba4f44d5b97d127663204adc99c318d952664a9895f29326ce48539c3f12a9429ed59896112a6257ca4c9b3912122564ad086b312463fd421592ff12b64486798819709ae129418a988912a94e3eb1c938ea933256c4a9895f12ae60cca4c94f912a952664a9895f10d66acca4c87430b1a4104463863912c2255cc19890912b21acc4918ff508564bfcb8385e9224250ac4aa90a722795266d59895312be255ca4c896112ae60cc48486b312463fd482b831512aa6afc9bb549992b20a2ca4c517fac0645fac19c1a3031a60ca9d2d5f927496566698895f197e3f04668960322fe66c6ae599b134716fae6409beab5676acccac8eb72eb64f9ccc196f512b54f9ed5993e732b23adcbad89390836254c39989573192257483f908306fa0dec4ad98cb23fa631c8dd90e10b1a18ccb1b9c0512aa1c748db90a6aeb73adc4a99ab332b24f9c4af975b12726f4c8bc9880b7a7254cd5993e732b23adc4af84252eb624e4399895737a618dcd168dfb37ba2554b98837d36e2256c6f191bab6e3255c26c8fcd36e24c9490481af380d5cc628a91c89d6f256cd5999591d6e4f9c4f79731349e24e483f837b06fa106c8fe932d297e6e8ad27d35912b95cc64ad9ab312be254cbad93e732b224e421290832c6e45e44ac86ad2e626274d9c89ef10d61cccb5790ff349e3cbc3bd935aae63257c4a99ab32eb64f9ccac8939084a420cb1b917913de21ac399895737a637ecdee90ff22425cc44ad89570e666f4c6fd90ff37ba256435684252eb621aca588fcd22ee4dfc7a58f2eae636acccac93e71272257c4a9975b0a2a612a75bd95927ce24e4d598eb72e6225749ac99590bd6254a75bc95b3566257c4a99a47278e3d7cc195959a7ce6acc4a9995911b623a475b99cf248a70fc4aa52458e861634319924520a2106c31989530b1a1d0c4ad90e1286640d44ab927d12a9673e4ad9ab3339e65649f38935125e55c420d8eb711b65ddc7af81a1035206ac4ab93bf0a1e3f34a0d577792a621ac2c687432082106cbbb90e12866255481e80d52d3240d431690cb24714efe4a9983310d625749df943d0b7a1de4348868d235652e291cd5a3247155c6d598953339e1d0c75b93e732b223a44af96453672231c31c877b12ae4e94b1c886b2ae26b449a08f2eb39f3adce1f89549d6f4f9ccac9ab312a63adc4ad88e311d223ac46d99cf0e86163431992450836255485390519ebe0684bbe8956a14f4384a1990a7206a19b47ad905112ad49164af9245118e4192ce7d7ff12a93ade4ad89531d6e673c87f93e708366acc4ac995911d24d544ab90032b42432ace7c95b17ba3194d59895923324a8c5d88fbf1f66673c5a896f735926c14bed94d112a61d0c75b841b12aa4f9ccac88e311d621ac7c38f5f034206a40d5983312ae2d8cc4e91b325325f14c288c6d364a6dac6649be51e721a3c9ba9007287a50cc80e850f1f9a48a481982d5297e576cd2c910cb7cb5a7c699886b083646f4797904d257e6fec65a984127664b2463c8c812fa232f466898772aba21acad18d6536da33c46998c7919025f4465e8cd12b9634dcdf29413281e4fca7c3d95927ce24d44979ab312a62564ad0886b339e16343a18eb70836255447188e911d6236c87094332b466cbc3e1991d20d63e1c28792392c72) (q (ReplayFast.packedGroup 6 0x66743bd906f22621f043658eb90f9e709c3ab904f123e203278cc95712a64f442f59ab312c224e478c86b703426a644ad895529f22564ce6895f24966acc4b093d112ae3c644ad86b735324ea2925d24b2d8d3c66c6d93d1356667344ad895712b205a4aad8954b3fb67f49d950c589ae104cd0754cb92022314a654f27991a323ca678f27218a3c644b6595998f23324b8f985f197a6562949c5b11fb3406c7ec8fd4ae7b537489453d19992254cd5993d131b65cf48a2929335262564d5891b3173a2d44b7b8ba5286a2d8c94c97fb18ca2f745d89b3730be25849dc8ecf196a32f44639b9318da4a8c965998d2fb631e4b8099a11246256ccee8fb329a251bc4aa8cf109ae21ac2c69b2f21fe1e8c86590431e8a3ccc8138eb9285a3d7ca5f979f05d65a9c88187c10ef650547b88893113a3fd2a16c96112b2248cad38d6512b6135c5ee942d214641a46989beab65f254cd5993d131b65cf48a28d6512c240c47e0895b17ba31949518b9d33ba3ecc9658b512dee6634bed94d118f25c048d98ba525326e4ca37905d19e2580c7ab93b91d9e32d4491886b118e1634d97935b285670ec572929b0e821d1ca169a3925da517c7af94f7126a5e7ce0f92f0b52725541518c7918ca4f445ee973d356246cc5ce8acd16a25bdc5d2943516c64a64dc98c6d1902256c95199dd1f664b2ccc697db29a25c04a37895335662584c6d9031252633c426b914510d6231c2c68cc935264ee47678cb5254a6b2c87f87a321963d146b29a9d1e6617948138f5f297e5e7c175969f2d4e5f44c308cbd0c063f046688ae515ee6d6ad65cc6517ba4f44b9e8b9d159a2d44b7b8ba525464b2ccc697db18f25c04a1a8b632532254cd4998db35662584d5893b91d9e32d49528cc912aa0a8c4ad99dd1f6653448d99b9328de40c49498cf110d6231c2c69b2f28566b2c5728f5f374a5e7c65e91511f8233446b29b5aa8bf3f04b018f57159a254c668945f196a6e0cd1c92ed259e5034c1c5a93999225549e890bb18f231945ee973d356246cc5ce8b512dee2e94a1a8b6325326e4c6368c8112b64a8ccee8fb325966634bed94d12e0251bc4a99ab312c2636c818929319e22eccbf19a9322c2417483190ff1aca2b94e1a96eb197e4b3c7e08cd11a867022d4edc2304ee6a74252506392b62f746328acd25464f445ce99dd1f664b2cb9e8b512dee6634bed94d118f25c048d98ba525326e4ca37895335662584c6d903118da5f8c8b0905d19026a4c5d982a319e221ac463858d2bb26cbca158cb515ca32f4e1a8fc134724bb4b018f5735963d7cbcf9151281a3594a7b5acb92a621ac463858d285a6b2c81a9ad12692418aa1adab112aa50d44ad5ab192aa255c0d0895b35620c542139354a28b231c3ba9144a86b06849e898db2e7a231c4a9858d286a50b406a80d9206a585c80e93252e555bae4ad8c65159a4a8c5ce99dd1f664b2c5a896f7331a5f6ca688c792e0252dca378c6d19025bacdb0905d236660ac6b298db118e254c2c69159197e3f0466896031eae65648368f5f2f3e703a949c95b062e135cd59896127a2636cb9e88c712a64a4c4ab9c2320622554c0989591246594c3d1884b0f423b72b29dab312c24f44c6d973d12a6231cc0989592772256c20180dd062e21ac2c69b2f26b6594ca15906b306e70ecb19942d33ea06ac7af96e1297e0a9c14f8fd106de5a04c0380892bc23cb41f08e450a3a56c2e1dc8c712a616344b090353876224c44e938d0d8a3fd2c09c95b0806037418b84d7054646bcc09827d376e0bac1ba9605051e567c8ef95e107420e7c80e9597042d40c643588c70b1a257481897a3233e18bc32d881933d952664918edda296410c9acca0b23a160de1ba9604a52759444aa5861918e254c2c69ad130c21deccb45c0fb81e25846328acd12a621c48cb89070efe618cae5969f252653dae07ccb534724bb4a0694f6b2b33344698995922fe5e34ae495cab69b3344da652a5b6c66104dc99bf337de4a92da6d05d1f82575cb01972725a26d34e07519f92ba241c8cf5b5ba0ba350ce049b5b306d5cf60cb828b2c9625529c7ce8b31094cf62099366a2ff3f04668917eb0636fccc185beb996a5ec4db1905d2bae350c63c985f37d632f46a98d551f82334424799d52c064cf29e8c95b27a24e3cb9e89530e8635945ee8c65159a4a8cc559ac9255e3ecc9ac8cb510d616348209b391a666b448d99ab316a23b74a4c8d433602413420984d719926be44aa8ae5321633c442b8c79250265b45b192992f6a4624bed94d12e024224df599a7292a4b3c83d8f2d257e3cf4da9590b88261634c859b6ca74f135c209858d10d6463c42984af3217642cad19414ae7b5cbca4c538f97ba319456692a327a24e3cc559ac9255e3ecc4a98ae516a22554b1c9ab32e7a4e9c5b192992f6a4624bed94d11dba0a8c13b8f5f0352213c6788843109217a42f28d65367234cc8d994991a8641342098cc936d63324d59896109ae319456692a331566b249578fb315ca2d444a992992f6a4624bed94d10e8650646b29b391a6616344aa886b12463a04855943326be46ec04e95cf18f26df4b80969f31626adc4a987430b7a657c7e3812702566e72d5bccb530826adc82e92cf36a542ae3a194190b1a5de48555b6b97666e5c6369b2536d631e46409b8d1c3d) (ReplayFast.packedGroup 6 0x5cbc9c7895912aa0c24baa538faa1e2584b979a0d12be254cc809627271d64064ad950f12c26404c6d89072e5e254c183971b09ae708cd88895712aa037420195f901ba5cbc1838953080621944ab84d738465c6c4b098db120e5cecb1f81f70d8a10acd6998851f0a231c7988581096a1304bac979f2cb26094aa6941520763dc4b1999f5203a224c14f82a7272a43dc40f8f4d043a0854b7d8e7f204a25acb2b8103243957e64ac81e905467084ddb99f52eb25964e145b11860e25849d481a1362257e4b1f9ab91d456406b97990112be68344ad577f92c22434359973ab203256c4b0950f274a25644aa82a312a6219448685bd32025dfcb8d972eaeff1d0c31c81e92efe55b47af943b1fa660943bb94151cce5262c80d72f3202255aa87d72f2a1e68344ad555b92ae05a4aad550faa1e44846788cb517ba350cb9792a3315e256c63c919b12aa0a8ce088b9d03d242ec9658d650612135cbaa98ab331a697c5d297db25724224da6972f12aa256c18484d712be44844b0892326b21b14cde8952b69b2ecc5dd9387376a6d3465e946d2e3e6cdc0d09a9cb82362bc4af9c113672254ae08c95b2e5e0c24a435997ad66665ada6cd3112be3324da6575589ae5d540cb9c11232237a4b0b549992c2526448487430c725a8cd2d81e925264deac57d50f12ae05a44ad955b12a95266a4c8960aa1f5cbca879a0d12b5543e4a9896122422564491895f26b21b144ad84d712aa5cbc18499bd9d164bfc4a9896112464d6436186c512b65cbc74588c70b1a432c435914b337a543c3ba94dd315e1f32890c95501ba2574b9783df061e256c201984909ae60dc1bc9c23297e3ca4a42805725ca0cac812556dae5e5c6c4a98743061e03741ef9849306e0de4ab653a592c2248c3599358b06f0b44c1b5901861e2584c8093833622257c48491cf03ee1acc9d289589ea33d44d955bbb884e4e0ab0ec63934fa6354a49949ca76f0c249db556d89ae708cab64e378612521a8f7c95903d247bc106827caadb38e4a5f8f292866015cab6858f20696dee98e9190b38b1a3c2c39a9aa2fb06848be99c4ae5f5cbc4ad526792c224e49335bfb90e26fea7fac96112124bfc7fa501189ae4042c19d89d26d1562e0cb99b8a02717a49b9572fae5e07d48095aadaa1e5e2ab97d72f03d2404aa2cc4bd08265162b97d72f12b26ab44a989612b16404c0fb8923306621ac26b841336f60c6c18a93d4ab17562cc19895312ae06844aa90132ab638dc4b084132e0e5874ddd5aadb066065c80984d72d120c6c18a93d4b067254cac5972f2026257cc199b3912aa6ab489081fd03fe46ec0cb84d7290a4fbc21396172bb6015c84f81b72ad9448680981f72e5e25844a99b3912122564ad089231fea10ac89092feb067255c4a9972f2b16257cc1989611212404c0fb895529f20a944ac9aab355e255c4af9aad30660a94d55805b357e13744b0890903ee4be47fa842b30425cac0d88e1b04f56abe2c688c70c721d0cd5793890d4a44f43bd90733505562e80981e912c2254cac5895f2e5e404c0fb895912466994a60958b2c52257ad32da6512ad562e26b895312c25cbc4848317202607dcac59b39341e10ac7fa892303d22562ac5c96103ee255c9d4842b084e3fd4ac589b528524f5a818db93280252dab97d01303ea5cbcc6d9013339a07a44ac572f92b6254c80981f731b607cc0fa896103d22564b97892303e246ec4aa903118f233c49ac8935125e35944358bb125462e74cee8c6517ba3ecc9659af109ae2d8cd958ba5331a2eecbed94d12e023b3c6328953202607dcc6d81f303ea25840f489592e5e248c0f891bb12aa40c463c8bdd25462e749659af136566634bed970133ba3ecca688bb1174a2eec26b8cf126b224d44978d6510d6241c47d8cb521126e6482e92a5032e3d7ca5f9b371e6e0bac2c688c72772617cb539801197a61847e087412c0646e47ab87c1113e6562952cc7936562e945dd92a325966634bed9701196a6e64cee8fb329a2422482e84d7237635948369485094a34c4b0b95d700ae55b4cac81b9366d3b3e7fa842b110e2224d079a7d27de64546a1980116a26cdca5f858d1d9e4a64bd8985f19920bacbcf8cb5254a51bc65e92c337d65a9c7e08cd11a626184e0488970e8245a4d4a535992c24d648eb503192aa404cc6d89532e5e07dc0fa81f303d225644b0892303e246ec43584d7206207d44b081f103e6100c0fb84d72e7a03748dd886b03d225644d88907120223ec505895d23ae24d4422884b1e3252fc9ea912921c63cc402b858d29ba6fa476990bf34f63cac88191b90c821be4a7e5031a3a23fd4425842b356a683ca5f90311e3360dc835935aae5f256c809895703e607c44aa972b084e6712d78d72b084e6712caccd3130be32f4664995922fe3344dfa9af0a027256c809895f2e5e254c78c93d13566258443585eb1272463c80998db0d6e6a64996943309ae12ba78cd3d13566258449c901331b61adc78c895f3532256c18b89530e6617ac435962909ae1634d5d935f20824e9cca690caa0276acc9e899cd20256ab64b089090d6e24e44358e8b2bf641548e8880926f5404e9e8901312b2065cd56573d9e6e5cf4a8e5463a57e518a809c953356625849e894cb1e3217ac43599d30b1a1cdc80988c7340219748a2902f2966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c5ce98db25966774dc998db12b65cbc18484d720ba10944ae895320ea691cc8d8f8534fa255ca19908703ea21947d49bc2b72733c44328ff72fba3e148b99a7d1a622d44a1996f7174a66340d0895716c646cc94c970f2562525c84492bf372646cc9518b9d25962d44b7b998d174a4a64b87895d12a62194c6d9197199232cc82e8d433786674c0fa912f3266496c9638535376a2ec48735b9397ba6e4cdda9af7258e51b4c999be715ca4a2a83ac1f52f22037421284d71f0a421c25a9075309214c41ed9c1b2cad6f0e39b903b33a25daabb9d77312b95b6621293b6a9f353e4c6d895920ba5b6410082a30a6a2574b978953378610948009bb72db24174212900112b22574100972f29f26f0c29a96b32d52636c4a9890712b6596418484d7118e708cd3e8865304a50547b886352ed63ce481d8f2d2c660ba4b9196dd059648c2ddbd15324b667d4ddb912f20762194bb588c72cb93f7e8a9925b041e09f2a7cc95920ba080429a895d2e5e254c4ad94f9084a0c2426b8fd7276e3e14d3e943328531d0c432955aa9f32564151895729f250a47ef819b26195b664ad895d32365b644ab895312ba219482e89590a6a5cbc7fb842512be674c4639a092ed607bc897890724b55b6682e97dd2e5d417682e896112725b644aa51d392c223ec48f91d2adb3254c82e85eb2e5e49acb6c98db339a25644ad9a69333241748be89530bd6258436486cb232566667909c3303d255bcccc517da2fa257482e9c2912ae646c4ad5c29adb22584c6d917d12ba241c82e89532cb270a4b8d972eb8531cdc32e9c28a2fb256c82e917d12aa256488b94c90806135cb979837061e49840f482a3386652fc141900f332e14bce1b9614b32f25640f484d7332e5cbab0ad1df204a574c02b96151e51403ea5f84d7061e708c807517dadb2636cceb905c9c5f25544ac809b2b9e38bc7ea56d992c24174b97895324d61adcd4c93832db2255c32e917d12be3fdc4ad517d8bd6258435b893926763d6cb05895924ce18e4a4c88c729256a764b088872115501635986f12809417682e895ab38b1d0cce2505dae5e4174d06895eaab725742de8f832ef23f8a82ed05d12aa70cc5ee92a32e5e2584184948716a25bdcd9f97db12b2556c8d982a309ae07a4d4e81a116c64a64dcb917d173a5f8c95a963b2bc2254c8bf8865120e68346b28d432fc24b4c3bf9862afc333246788d312fc170ce6f69c32a2fb4174b978309290e25644aa955b3672254a8bfd72f12aa33245ee905d25460c24a438b512dee6cfcbed92b512b2556c8d982a309ae07a4d4e81a116c64a64dcb963b2bc233c4d068d311aca350c8bf972f12aa4174184948712b2556cd9c8952a2ff2e74bf1917eabc34174b9789610612521c4ac89552ab60a8c26b81e9353a06ac7af9c2312a6037420199f52eb22574483965938514176b97905d341a257a82ed72f12c20c2426b905d236657844aa917d16c6254c572946327726834b13877f2196628ca87835f3825543e6648bdd25465cbc4b0950f290e2d44b7b9ac9271e2e74cc697db34be2e9494c9b932c7633c46988d65126a24bc4a98865120e248c6a1885730565254df3907b332a5e8479e97e122a2502cc518bb10fa23c4ca1290d90dbe490ac15cd3117ba2b3495196f735922e74cc697db174a4a64dc99a5f2c76543c4b08d65125e254c4328d4330565f84a45874131466b449a4948eb1bf432cc6f87fb25025474812938d266e3caae09c5e92d4e4bfce095463ae5e2584a878309290e41748d98bdd159a4a8c5a896f73592135c9c78b9d331a5f6cd2f8ba512a65784d068d311aca24d449789071096213c4aa8ae52ca22d8c94c9b932c76518c20180dd0612135ce1198372eb237840d5805725ca38e41959024a8c732ccb2c908918f269a4dda8cc928c660aca4a91511e7a45c2a31d19712a621944b08907304a32cc6a1946d197a518cdb795c7291e1dfcc5197250e824d2282ed72f12ae45f44aa55e1ae5e5784d06895eabc332d45ee8d432e5e2b3495189532bc233c46b29a0d0612135c698948716a25bdcd6492af12aa45f44ab8b6323664a64be291892fb64ac49c78b9d372658ec8448cc922fe31e4dda905d15ca6024c159495259e5f5c997538f92c2248cb9789530c72671c9c7842b320145f61849355084e45f29c7c96112461accad08ff4b38f258435999c6abc32574b97830707be255406e84032bc20dd41bc94bf290a6ad4b0b805725ca0cac812517f996a422463c9bb52586575ca3697e1197a354c6aa940319a26d548bf5901b5a66454a49550f92b6254ca87990112aa21944b0972f341a0c2426b895f271e2564151955b279610ac4438889095e600426295dd215a3f2c0f494812be664f41969633204a041c13e53cb92a6543cc8089552e5e69a463c938f12b246bcaad82a317662584d06895f120e34c426b83091aca466c572886519e2465c5ee8acd2546473c9e581f72eaa2d44c5591b3367e4ad4bed92b922ce543cb979a0d12be258448391cf03ee4e3c4ac93cb32026c6a8b3cb9d22ce5aa4877999730e644acc23907b31620ffcb1c8fad199209f4bf192bf050a0a3c637946d2bae4024db095b4b637254c4aa972f34d2256415184d706122194b5490ef332e611c7e49b1b00a258e47a7827d23de083404e91eaaeab) (q (ReplayFast.packedGroup 6 0x255c8d997cf35926e149598cb51a6633c45ee97db29a240049c39b6321122554b2593c12766350c8435bb992c206ac0d48fcd3772697299ec95b267a238c4af841b12ba143c6329ba116c625648cc8bb1254e24e45ee8fb30d6632d46998cf112ae5bd45a891b31f6e5f3cd649b852fb653446a1904d19926274aba8f5f12aa512c0618ae5376e4e1cdb190892bae4b34bbe8fc119a2580cb938f89253a3eec9758d5927f6572cd509bb32d7555d699e88e33742255c4ac86b312be257449c989d199241346a18c6516c646645d892a717ba3eccb7a8b511f6e46ccbe79ac9370a5f6ca68841b196a34cc678906d21c20c6c18a84b320023d9c9c3957536c63d6c84498532bae5a7c96689552c960a9c9e093b32c065c9c7c4929d1f764bac6ac93fb2b963344bdc8c7928115aee7fd8f5b053e0a9cc2994172d766752bbec95923322ec4ddb938712ae46cc5a88c6516c66364c568acf0b1a5df4b4f97b918f2502299ec95b19923194dd08b6312b246645d892a712722f747d98cb51a66257c67889571a864cf48268b5123663edcbe79ac9370a5f6ca688ae5376e4e1c63c99fcb76f6c9c5b1895716a246ccc2297aea0033edcbe797af308a0a349ea964b15c5595ec209c1ba57e4eccdf3d60328db575c95055dd99a24ab2dd0dba135aa2552956d2ad2bb96bde4ae99112196647a8c9c0c312a93b7ee05904d1dbd431ec0090c723255e3e3df87b310b1671e4b08923338d637ec6c8fc119a2580c7ab98df2b9666c4dd9978eb3fb5c04dda9409211270bcaeb9bed37e267f495050e7b08231e4b8052c788fa11fcb4e99d4b2674e343395bc385d664faaeed8772bb970be8af95d72f7270bc95050759dee6d8c9625b93a2be421ac41cfa7310553e684b94f91f75556e14581972c95577696492a1ae4e55749505b67b7e66fbcaff9b66a91757fcb8f4edf9f4e4a867c492a11dbd637ebf392d125aa637c8245b6f9f124a7a89ed7e725a24b547dd98dfa53e42be7c490612f4a4fea888ccd12222580c7ab95cb1f4e5f9c72a4eefa70e3bbcdca58e1ab7a49e479557ef83425fba962d3b3210d571eb938f88b04b5ee4b50d6a125d55f7e7b197deb0936c84bef5917a8ca6c82c9ddb4b36416e56dd59b94b6671d4cb925b95b72a6cccbd855ffb7e66fb48ad5aa7a7663f048cb9aa6b86f5f447e08cd11f2d3c3e5d9895921763efac5cc3a719696366dba9bd0a583465c9605307af723f5e63c9408a11f246c8478fd6b6ab5c9c968909720923c947c490611aaa500cdaa93faab77257c2579a7d31aa56ea72acf8934ea395282ed05d12a967169309152b54f32d4bdc59fba82a67ec7975087ac0652de7ab92cd212e52dc7dd58839f1269d4c4154f99e4a608e9fd9060a2cb35648b2515f99925d72ce1dbab369d462e9518f5135924abc8c592b32fb6534477b908919ba337cadc9b631056670aa5bd7271f123c92d67cb9d359e52dab0eda0f2c3a257a945d7eb251631bc8af551ba502546a793dbf137de3c9acc4cdef1be66622d6dcdf31bc66b6aa32d2a328ca6caada5db2736126d2a830cd5f20c145966af9164a54335749505a759aba69d27c4cd5d20c14b7696e8f88a58734e46a352f59a6e4bd2d92cc6f3649425e6b29096a5ab359496a529d9aca4a72c58d8b125855d76bae92c2a113422496152bfb1624afa8c4d75d257d4b06bae92c0a317462c8c457c5af8a4622bb1d763304569cebb18cbeafa35f4465f58db8856129ae01d12f113e700a8c6d36712b56b7ea599adeb59f6b3c8c65031b59e40c2704ce0912b563dec7b8960ad935b244ae55939bee564ad00c737340152ee6f694bab6936d24bb74e4b9be237b47255b17b62e2554572944b23155e1ebc398da9d1b3a34d395acf9ea26b3a82ed05d2e5e53e48438959084a256cabe830909ae6a9ccfc5087ae5e256c84399c52e5e4174a7c930712b65b6426b8309084a254cc6a98d90d661d0c7ae95a1121240d47fb9a7d3172161c2c08f831e1d63664ad972f06124174b6c842509ae6354ce2930729f2248cabe851503ea3e1485a99f934fa12d4b87837d0112406c04c9ac72fee14c4d3498d92e5e254c79e8e452c6670dcaff977932760fb41de9916b1b33f2489598d92d4d421e7fb895eb1b34a04c6c59179fc24882ce2d9c512ad5c3e0d494bf2bb6643ace2d05d2e5e06848bd57dd91f6247c47c5307a9f24174212972f12b64d8cabe830909ae4c1aceec103204967f6cfe9602b54f0df4d5355678bd2559aa7cd05d2e5e254c4ae94f912b6109426b830933ba3fdc7c2917334fa257ca1981a1120e255cb2c97dd0d661d0c31c940533895f76951895b20ba5cbccee97dd16a25bdcd64895d09ae10948b981a112ae46cc5b192992f8a46249579a6912a653e47fb895f120e59647e293b91f0a50cc698830934fa35948cb8cc91966350c5ce970f2562645c4ad905d2e5e135c2128f85210e037419d9848b22f33c44329627322e6094a0a8f710c6a5dac81d87410e8e571c96298e1215e467c2fd98deb38b671489e55c792ba21944838d552b8e6dbca4588992e4a43dc49a85fb2bb967764ad972f0612135c82e842512ba254ccee88651fee5f747c2917334fa257ca1981a112361d0caad8956b3bb256cb97830909ae41742128d6512ba465c6648c7929f232cc6a18acd2546) (ReplayFast.packedGroup 6 0x21ec9da593390c23f84c9997b6adb7257499196f310c21dfcb6d593390c216d43fc5829a67a231c31c9ba112ae2584c148961374225644ab9933084a2554b3899e1313a1ab4dd9593392c26e8499e88c712ae255406199331d32162c3479b1503ea6d62c99cc6537422d8c4ac919917622b94c9d9b27370a255406199331a62258499e88c70c7233c44ab8f2f291e46f43bd8d43084a33249b288c70c72246c4308fe11e06512441e909aa6cb32d4dd48933126e4d94cf09723106620f443d944926b650ac9de89130b221f448278feb051a6f7c0929344ae473324797877b237a523c57288c712ae46ccb918cc918ca2d8c95392b315ca6c9c4aa80c3289633c44368a0910d63c1456787c732ea1644bd798bd20ea600c7de931716a15c8e4ad91bd291e31945b192a725665a7c4b08cf12e466edcb5790ff21d15c8ec5e94d11dee421c9d9984118f25c02c14c95d2646246c430877f305261ecb91895b0b161a3c87f938d28335abc339567183ea2582cdcc207041266e4da39b76a6cb2584104820704e266e44ad5b59918e18e47b494310ce63d7cdac558b89ae1094104820727de562c7af8672ab470824103827127dd6ea65b192a72566350c4b0895717ba454cbed90752dfb4e1c0fa8f69376d64ce4b0933d118e18e4dd08957083664cc4b0841b12b26e844ab850f2dfa2554dd48723313a6a2c104820704e25d1c4ad5ba992c2106cdd956fd9a864cf4664896108364134dd08b6312b246645d892a7118e18e44ab91b318ca33c4b4f918d16a26ce47db8acf3546645c94c9b852f5e4accc5e94d112aa2b94a258fbd30066c8cd298cb52dfa6d8c38a89330e4e24dcc9a98b1200e6ea49d996031eae4b3484b8fbb1e4a3e24bf395cb29c23342c99c95d2646246cc995381923621843bf9380a9c35ee463c9408b4a72584287841b118e21844ad84d73772428c25690ff06360c549b69a531f9a3d9c797839d072e538479f8fdb2b455bf64b0841b376564ce430877f30525c8c2c5868f231a64ca99ec95f267a6e844ab96fd26ca660ca468954b837350c4ad8c7935ca502476a8cc9377a706a81edba112ae660c06182a3040240f4b388f5f28315016c22948d15c54d960cb841326ca256a99ed33d2dfa21844af9405350e24e4209895b12c20804d7295912a576c04d21952b362556464aa89610402564492096ff2eae420c93a837b072614cca5f90e1237e12cc14494e512d60ffcc7c908d06860d048515405adfa52344aa572390c21e843b9987ab59352344aa56fd92be5bf44ad841326cd5bf663c8cc918ca5bf449c8bdd12b24664dd08bb112ae4cf45729bb7270e50244af904d1a8634cc6788b63254e2d447db91b32f9e6b24dc292b32fb653448cb972319666d8c98595d7259a6c8c4aa944b121a5e249d994052c065c9c8598f891ebe4a747dd977d2d415bf6b919ba1267a34cc4af904d1a86465c4b0841b196631945b1895923322ec49538b511f6e255c8d997cf35926e149598cf112b631e4d2e8bdd2dfa24cc38d8937299e2d8c5a88fb712ae46ccbe792992f5d533ec5e94d12e02533cc20930b210e33249d954cfb102323464794cf312e5a7c3eb847d379e627283ad4d120e969764ad8c79209a350c8cb8c6516c625648cc8bb1254e2d447db895723665f3cd649b85256633c4bed94d1375a4c2c8438cc927656eb66328b511f6e2d8c4ab91b32f9e6b24dc297db2e026104df9929937595c8e4af904d1a864cf48cb8cc92e46258420d850f24822d447db9ba116c6255c8d997cf35926e144ac9199176221846998c6519e2256c63c99c5377243848369433096643fc18d83151ece697492d99e136b20e741cb85310a564004c40865d0e3625549ba94e52b461c8cc4d55a3a866568cdf0942aa00325847b392a725662f748008e4f2fb64e1cae894d12e0250249625bb3b7662582962d189377a4b12b91d33d12725c8c471895512b62d447db9ba116c6255c8d997cf35926e145ee97db18ca25648cc8bb115ca6edc9c39b230186512c359989d232e33244af850f084a4a9c95994d11a6633c46a1904d09ae31e4a0491892bae4b347fd90b31eb63d7c0d581a930a63f34b4f9bbd2766580cb938f89253a3eec9758d5927f6572c66897d12f1a62b4567874337f65de479c943326be6f6cc7d572396a23edcdd08b6312ae46ccbe79ac9370a24e45ee97db12b21acc8cc8bb1267a34cc4af8c6519e2350c8268cc9232e248cc4e895515ca512cddb93873646501463c9408b21f3f34c87970f23760b54afe540592b246645d892a71f6e5f3cd649b8525665f6ca68918928da580c9d99bbd2ec65a7cc569405159d5ace378828d29f94cf699e895d12be5acc4b0841b2fa55ace49c933d291a25529e0c22b0452514ad3bc50f1f9a69da99ed33d12b5705ee0b8278a67b3194dd08b6312b246645d892a7267a25844af96f516a23edc4ab91b32f9e6b24dc292b319e233244ae850f196a34cc8269bb920da0c6c18a9a531ece3f34a7093c13102625ccea8d4315ca6edcc229bc729a23bdc84393b3308231e4b8056bb9f6e5f3cd649b85308a6f1c65a8c65308231e4b805bb3a16607d40d581a92ce955d62c892faa78325844ae895f08366ee4836831b062a3d9c84190e1096614c48268c6537422d8c4ac919917624a9cb7a8b511f6e))) (q (ReplayFast.packedGroup 6 0x6c84dc297db18ca25648cc8bb115ca6edc9c39b2312aa512c9538fb329a26c5c3598923313a60a448496d12bca6dd4bb1939122be6e844ab9b1730522424af2888d2d3a221c8cc8ae5376e4e1c6329b75277241346a18cf118f25e346649a73386e3344d538f5733624b34bf38f89253a41249758d59258607d4d8a8e99237a64ccb8c554b92b26c5c3599829263a257c9d289550186552c0cb8f69040e0824849895aaa976e84c14895912be4e945d89b1712aa030c8cc8ae52dfa31945ee8b6332766c9cdc297db36464a9c7d994d11a62255c678962b36ea5d8c8af95d72a963d7c859554b92b2231c31c86b3124662746a19925291e4b346648cf112b22424af2939136ea231c31c86b312466274c92948f18f2627a9c8c88712b21acc491989d37e26fbcb4f93912a96416ac4fdaa72f1a580cd39972719a23e24cd8989eb62f3fd44b09b1728326c5c6649ba112ae705cc4089590d5a1d544b08425345241346a18b6323322ec4953982918ca33c45a891b30e624cec7db97cf37fe17acd909b8512aa2b94bd78acf2566512c7de98bd30065344d919b9312b24664dd0895723662d8c5a88fb72f9e2ec4e0b98290e621ab4dff97af0eaa4cec2f58acf12aa512c5728fbd30063194d909b85317a6c8c95392b329a26c5c664988112c21094d14904d1a8633c4d40858b237a3f7495f9a53196a5aeca709110b72734ccdc98c7928116e4edde9aa737256c5edd08957382e25643aa86ad30526c5cd31933ab1db43fcc765b1792be25846a19ba116c625648cc8bb1254e255ce0b988118ca2d44d9c9a8123663edc567858b2f9e645cdc2895515ca6c5c959944b317a3ef4c018fdd19923194d9194d1237a34c44af8cf1291e5a7cc8e92c49fbb10944ac87550d5a1724379937f21023f74cf08f593372256ac8ecc79281168a64ad895937e26fbcc4b969f272268a2809db2b16c6255ca6a983eac57255c8d9895515ca512cb6858e9999241d2e0bdba112ae454c4b0842512c20a349b181f5382d676673899d89feb258421297d2a6fb2b94d938b6312ae65d4c1f54fd92be34cc826946cb07f46ccbd7589fa7f64a74c4f5371b742255c9b8828d307d627e6ac92eb2091562e4b0971112a93f7e4b0851503ea612aa0cc41b23195d2e4ae877f10c2246cc3d90ff2d5e256ab6dc95d10c25e8c3bf891b2db62224ba5533d83ee1c8c7b456b392b26e844ab863f2d8a5aca9c2dba112ae62048a99384adfb2f74b7e56d1976225645b1895716a26ce4b685785918e257448d88610efe61eac99c8c70efe64ca926c9570d1e49342c99784b05360a449c933d291a255282dc8c725fe4e342c2979eb43f231ca8e877529ba687cda25829a67a60a44b0903d12a945e64b0820122f225748cb8cb3084a14d46a19ba112ae2f748a9905b199250647ef895b045e4ffa81ed71120794cf6c14933d118e6e844ab89590de218fcac589390d660a34491985324a63d6c4aa85cb313e030ca7e827d1ebe06acbcf858525fe5e2c9be8ff4ab176e844ab9829267a25646a1969d16c66fd45d892a72806231c8d98c6519e22584c408bdd22a63ecc9c28b511f6e6a8cc8b9299370a5ebcde393872b166e84c14896112ae62042129bb312a9562e4ae8cb32646246c430877f232e42c47b593212b16256431f86f110062004c7492531eb61b34b15558bb55a22346988cc920e958aeb15965ca70b07d47b4509389ae4fbac14d829212624e4a468954b2ef4c8cd7b5093b0524cf44b0820121264e048bc895ca83331945b19b0b1f66255c8d98b511f6e6a8cc8b9299297a6f14dcb9074a127258499e88c70c726e844ab9093305225841009178a127257448d88610efe5b6c849987b12b6196c2c5868f21fe5062c92c58b32493c0e4309092b62b231cdd089571e5e50542c59b1536b2030c4aa5829b742255c4ac98290d663c0c491989c9e076e844ac98291272255c99e93b90d6624d449789231e0665dc6989385267a60a478188c73742255c347858b127218e44aa80c336b2562c4ad5385b38e221c4ad933d118e25649c28cb518ca6e845b1919917624a9c5ee8fb315ca64ecd939b852fb653444aa99c70856255c347858b0c7246cc26b90132b42172c56795a732ea5ebc9c38cc9323a43fcd079a7d0ce56476c8e8d4318ca33c43e3888b1aaa31e4cfe501381866e844ab868f0b16231c31c90cb1e564e348099373051a19e433988370e7e065cc4f87c51ef243841538f47098612dc0dc987ea70b21849b68849270a432acbbdba112ae1a3c2c5895912461acc4848935125e231c31c9977231a19cc32f8f613742255c463868f0c72162c4ac89230d662424cbb918d0ce650c4b198f5f3742255c347858b127225544ad958b2c953d86ce38ff5112a172cad3991d1ec21f02781c95930524cf446389093742255c9dc89230d6624d449786391e5e1dec781933d1e5e1dec4ac9829118e2424dd089572772248cb4f8c6516c646645d892a712722f747d986b30c7246cc6789977231a2d44d9c8fb7159e6a8cc8b9299370a5ebcbed938729a26c8cd1c8f2f0ef6248c9dc88c711d222c48398f091e2a1614a8e93ab101968e6ce38d43110e2554572944b315a6dd4dde915f326632d4c6c8fc12c063d5c89e9a3918f25e32781cf0323aa41cc4598f150b0a51142e595a7102a) (q (ReplayFast.packedGroup 6 0x25744ac8f4912461acc8cc8bb1121a5e2463c895b17ba2184632944310b22554572887b10fa5bf4a0492e31e4e5a7cbf695a730a60474c8152e3996625748cb8b6312b246645d892a71f662d447db9aa336426e14bed94d1261633c4aeb92cd2f7260bcb0197271f124a7482492eb1ab24fecae58cc919a14e7e2c5868f273e6492cbbd97712bd5d2eba592e303ee6ea429a9a8922f16ea69719829385e25745ee9ba116c62d447db895723665f3cd908861196625645d89b850d621abc865885937526974865895d10c2246cb7995012f0a1fecb4e888d355969766999a5cb75370bc4ae8ae5219646648cb8cb318ca33c4dd0895f1a625e14a018cc937515d2ee17895b084a065cc52895f29ea5d2cac59384b1d36114dca52e397ba4b8c83b9178a5c760a4e17895d12b6135c2129ba116c6255c9718d43196663a4d998d3334b963a65a88fb723665f3cd909b852fb625648cc8bb118ca61247d9895d232e21846598cf112be34c448d877f0c72231c87991d525325ebc9c38e1d30f6500cc74578bb0f640f44aa5179b85e25741008535211e5e246789ba112ae257c698877f0c72231cb7991d51032454ca0a9b590b16523ca279178b66725644ae92e310c2246c3bf9939118e3dacd99895d0efe218448d90b11032231c31c932321fe1e84d3e978b324a2234b4e934eb66761ec42c98532d3a22d443e9b329c3b25743bf8861123642c440b8819118e18e499093812646256487f90cb34fa3b6ccb499250e7e1b3c9a790810eb23872e17dc2f05225c14d8b954b12aa1adc930982934c66a640cb895b09ae457425e998f35fa54dcb7194bb274a2564d809c1b1e5a5a44d13515db0526c5ce17954b34c646d44ad82912e0a6e844aa926112ae257cceb8959235e1adc9ac891f33ae256448494ed2ab2256cd4c865d0e62231c04896d522ba6a6c2c8858534264becafd83f72af63cccda293ff02ce6f0a9d2d3a534ae689cbf85c2f92b66e844ab9829362e552cb829c2f12be1adc209937f1e921cc432e895509ae6b94943886b0bd6709c2c6909920aa6c7c3ab9ae110f66f34e0d88ff29d94a1e5678c6537422d8cd8b954b15ca6c9cc248b51308a64ec4ab91b32f8a4acc4aa944b250e6f1ca68937f30525c14e17895f19926b948268d333306350c35b8cf118f267f4b808fa517660a340f4977f2b2632d476a99d52cad70be7a487310cba1adc933961326b218e4444891f2b7e5524b6a91b4a6ff3194dd08b63362e552c5729b2730922d44c22993b12ae46ccbe292b33306350cb82895528961adcc148cf112b22ec48cc875512464e94bbf960b376e4dfc4af8d33196a2b3cc5e969f209a3ef4a68980336466d8ce178c792811506e100841b09ae14d4a0d96dd297e5f0cb8e816732915c16b829ba1362e552c4aa86b73052255cd31971112b21d5499d5705b62e552c4aa9705350214d493a82a30402498487a96dd297e0a0c144895b248210544aa9a4335ca46bcd808f2d28a254ccd3b83ff2726553ad40d7050a6a0804d8b8f492a961cc4dd089570cba1adcc14895f0c72231c7469a81084a19d4d638f7b1e92247c47296d529a659127bdcf7b0bde46d4b6a895b3742255c32e87310c72401c463890933062554d7291f12ade6b847968f3f05d26dfcda287092d6e490ad63c7310d6e248c99c85ef1ef55c164ad9ba112ae6c5caa5998312b21adc491875526fe60a439893390be217bc7bd895f209a5c145729b2723662d8cc9d8b51308a5f145d89bb7378e31948cc89552896582c5678fbd30066c8c699984925665344b4f865d1a8633c426b8cc9358e46f4cea858b0d1e7054dfb5ac7a57e31e4aeb9409259a6ef4d5396032e4e3e2494e904925d635649fd95cb19a25ee465a8861358e43fc3d090cb325e4d7ccc3862d1d5e1b447f09bd6b58f552c9309b1712aa6e844ab865d0e622564b05892330521adc99c85f10bde3dec4af9a572e0a1d549bf84d72b466b1c146895f24824bdcc7983ef07460e5c2c896052bde4ebca5f93dd05056b1e4308091051a49048749281358e09ac15384ad286655d49ba90372fee0e5cd095ac7851a257c92089553742255cb2181ab03523f34d6397f70a6255d4c7d95e580a2047c7bf5575a86612cc9ba94e52aea40dae0dcfb532c5552eaa5948d12a967f6209904d18ca6c8c6a19b17305233c44ad8c79199267f465a890d232e53b47da9c1aaa976c5caa595e530522564359931d231957966328bdd37422d8c4ac919917624a9c7d98b511f6e255c8d997cf36426e14bed94d12a964134c148d4319e22b94ddb93872bca2f74aa596d112aa030c9209829362e256449186b3224e4c74dd0895712b6135cad08f3d0de2614cad38f5b2036573c08f812302420474cb196e509666e42ad0d54b12b63324632895923322f74dd08bb115ca6edc9c38c7928125b446998b6316a23edc4ab91b32f9e6c84dc297db36462554061944b254e3ecca68904d30526c5c49186b3224e627498e8d4319e25a7cdde9aa722be580caeb97272aba3e24c4f929d315a412456792eb2b423a2c6ac81f51ff642cc9fd82a7053e06ac0d48fcd2fee4b1c7e684d7202a66fcdfd9433062a3ce47bb52c7996a5ee466895cb35424b1ccea941731dd57969d2977f1a6632d463c8cc933f95b46dd08b6316a23edc4ab91b32f9e) (ReplayFast.packedGroup 6 0x64d4d6e88530d26182c8fa9215325b55ec9ff52838e621adc49c9283267162b6dd698acb6733f3cd9c9c2f325a6f9c7ae895b06120fd4dd08957341a135c9d190b52afa1094ce5895f384650cc26084b51ebe52fc7b389091f9a442c0438f752fee43ac35993b912466d0cc4e8955267e69143a1990d110e56ea875d92d385e6f9c4ad830909ae708cce59b4312b14cfe091812101fe5394dc891c4a7ff4ffcda28161267d6b4eb80940922bd6f9e4ad9b39325a6f9c4aa9ba112ae030c7e79c2f341a257c9dc863909ae0fd4ce388871c6e6b4c463990d067a0a348755be792b252344aa515f99926ef4d53915f37cd6eb6a468bb0aa5f3d343039a12b61b23043488672b67370bc4ad8309290d4eb6659984112ba4b04bdc946d232e4eb271bc42b1f09416e443905ab25b64b4dd0895712ba70bc4ad89551f9e38dcd06828d367164b64ad895f341a70bad9cdb392aaa3964c96842b1f093f3ee178fcf361a25544ad89612afa030c1fa952f084a0c2426b9bad319a3e1485a99f931aa420c26084b50e623d74132808735ba14c429598f7a9ca03e2a97c961084a257c16e850f097654bcc7b960722e65ae41be9256b1ef06ac0d4827131ed5ae64b0842506220c34a5f8f6722e6117c8414eaf92c249d488482012a4e37acb3a542980ae55aadb4cb5136d16ee6a6b99a89f9f2574d86895b24c270bc1848fcf0c721cc4dd089570cba246c4b09bb90402109429a96d9118e42d492d94291f063abcd6e82651fc25ae42dd97f936ad5ae693086390e626e844ab865d12ba246cb5c88c7326a3abcd6e9be29f9f257ce178ff712b56ee6d869bb90e6225747e7891b12b218e4c2c9ba112ae19744b09c2f24c262044ad8309118e42d4c9a8eaf35ba0994df1dbe328293f3e4af8961385e12ec20d8f8512b56ee6e1789612db2256a781cf0312b947d608f804506ba47d2a14d42912b94ede8308d4327f56c16d909b05291a2552d86db0d12b64edce17895b06126c344ae84bb37714ede4af9c2f061225741fa89613742255c8a98425276e55f426b93a3216a672cd9c99f93846130419b833d096a6ddc7e680871f9e420c90d9215051239dcdc85bad9ece6ddcbcd5b0d92c26c341009bad12be1dfc48d8861385e6e844ab8639350610947fa96f327be4d7478a941522a66d642c8895b1f0a0cec146900cb61b25648cc8bb1375a257c3bf891b1a6225845ee9c2f37422d8c4ab91b30c72231c879842512b6135cb6c9ad316a24e7c7db9aa3322e4a64dc29b0d2f5e5f6c9c3963b374270bc4b096d917ba2554b159b25385e466c6a18cf1232e4e04a478cc9257e421c9d99841376632caddcc96108366ee4a2b5bad92b63fdce17578bb4d244aae17dc2f2f1665dcdd6978b0d6e70bc4ae890d10c260a4dd08957254e256c209895535ca709c87f97892c3658dc26b9c1b095e3ce425e998332415e264ae890d2f122184dd089572e221974cc18731324264bc80396bd0c5a16d48655c27b5ca104c43090e925026b8426b94ed38354a9ee17895d30522564bbf9bad12b66e84bc59c2f084a60a44aa944b18ca2d8c4ac919917624a9c4ab8ae532766c9cdc292b30eaa1adce138acf202662f4a68904d267617bc2f88d43236625746598cf118f25c046649197310254ecd1492bf1a666104aeb93b3259a580cb9396f51f122d4494e8fbd2092600ca049824af172584dd69c2f12ba6e844ab978b21fe1e844ad932312b62584a8a8201375a70bc4ae88613742255cc52998335ca54aa991c95f2646246c99a96af26965bcc398881932d15e2e4b095152f162584a8a9bad385e25744309a87083643a49408955054662fc4ad9ae1348614d4cd7578bb85e25744af877f12362184463978aaa2b2584dd69c2f12ba6e844ab89590d5a54544af95592646246c3bf944921fe1e84865933512b657d4318842b09ae65acb5794331c3a4752a24dc2f12ba5454dd688613742255c4af891b12b21cc498f8639118e61642c5944931023cbaa8adba112ae6eb44ac87550d5a2584e17895d10c260a4a8a98a50f421e8c32e8731267617bcaa4862d200e661c36893ccaa2b258420d9ba116c625648cc8bb1254e255cdd687550d5a70bc4ae8cb330523194a8a8acf3656645ccba9b85307e4accc5e94d112b6350c82684d71992465cc409a291dee31e4b8098412766258420d8cf126ce421cd998d32b75b60a4e17895d375a5dfc4ac895b10c2135cd9f8291032e6c4c20984bd2d12663c18d831528864f5cba55b13b85e65dc4b05b3f98ca2f74dd08b63305270bc4ae9bad2efe6c2c7d989591a8631e44ad9197196633c44ab8b5123663edcd518cc9367e5f6cb8094d11dee6c4ca7e896132ee104c4ae977f12b2243443093230efe231c7b59a5b25fe687cb5154fda9fa580c9d99b63280a6e5ad89c95d12c22434bc4919710c232cc67899212d3e162cc2093b32c0653f499188c7314e432c32d939eae972554151827cb75b6eb4ba5903d12a95d2edd69c2f12ba256cba599770a6a080426b842510c26c4c79c9ae538356eb62129c2f2e96256c4ac86b312466eb40cb98a52d66257ca7a96dab75b60a4e17895d2e96256449186b312b6135c2128d4318f22f744308cb33742255cdd69977209a6ccc6998f4921fe07d4d3e935f273e6484b6293709e936e844ab9c2f3052)))) (q (q (ReplayFast.packedGroup 6 0x38eeb0b90929c7f38fc71d82129c7b38f4e01dba120b938f626e89551c7a2554c6180911272255436089233806431489791d09c7b254c0d0960b1c79431649c90c502be137402d86c1029a104c23e82a5333611bc99c82eb051a541c7d88e4929894316ce6895eb3370a34ccd5c039a86248c3608939380633c45ce8ae536124b2c4aa944b0bd62b3c7a8998d255e593cd0a8df31bde3cf49ac91d723a2257c69990c5085644bcbd3814d16a245bcc68991b19925c348548c6524da32d4da792b3176253447dc980336c64224aeb92cd25aa3eec94f8f892e4e580ca898c792811700e26e8df31bde3cf4426884710764d648eb91d112be10ac897814d22de057c23e98fb08de700ca1994dd29564f14a7754c584d207cca624e499c863922708ce0d1c224beaa90d3d52a423ca2a84d01d1d1d654eca983632a113966302922cb1d33eac4ab8b63236663a2d66c86b35f55b3606196ccb34b4b2ccc699bb334a5f3aa30d46107c66b344ae58ad92ba0b549844e499c92084a8c5c12307de03e2dd6c93935a9660e0f8959caecb2e74c5e9765369d6b364af877f3599670e5ce9b0925966c9ccc68b6312ae2d448d9984533854666b7b938b37422e727dfcfbf255e46645ce92caa923646c5b1523f8116047491f569dad267032862c95f0a4a65cac47c0c507c648fabb9c95b36c60c246324ecb9eb61d5413e5aef8a226bba723ce471d953a7674d8e9d2ee569d6b939a74a5d7257c698940325d56a9625e9aa523764e8abddd04d1f114186b9392d1212e3eec7928f8920c2354c6aa940327f6123cbdd4fedaf7a5e52824cc7937695e56dde97952ec551c695f9471231164de26d9936b6d32d8cdb48956b4eb69d49fd916520913956db18e54a22338d47e64e55a8124eccbdc960319a2572c72a582fb05e580c7ab9b552f4a444272acf572fce3e9c72a52eba59a5c9c72ad0971ca9584ebf39612b6df4b54db7529da53a4baab09cf8927f64a746ac92eba5d63eeadb7db6f1f7539567c490499e4a3eeadaad3b32c065c9cdaa92d119a2425cbdc904937da6fc479297a11f116d56daa97271aa64d1c72a53cfaf7a3f96c6c97952f715c5e0689716b53339047e45a7188fa69c2dd0dba112ae6a647f293cf2c26256c18b84d7384646645b18cc91fda3324dd089571fca4f3cb09895b062e135ce118d43353246640688b630d66248c4aa8ae528966c9cc9d988f218a3fdc8518413209a2d446328f5f03564d7cb4e8633308a5244cc1997f08fe5f145678bdd375a257465997db23166d8c8cb890d315a63646688e59207a4dc4dbb84f1230539668ed92ad111a34cac47da991246584c4ad86b312be2424c47895f12b6584cdd089571fca255418b84d73846065c0d5997f12ba218472c935d0b6a416ac47d3c7311e6ad27f6c961274642d4d2399cb28663d7c5a88fed1f065a747db8bb131021d0c3a2873f35462f74d828acf2fb64a64bd7938712aa2b94a259a2b21ae62b44ae8cb318ca2184c6c919723166d8cc178cd130ee52dc48d877f117222d49ae97250d9a1d64c2958ad97ba512cc564fe5ac26256c18b84d738466e844ab89551fca2554b09895b062e135ce119921338e672cd1590d732ed671eb09895b12aa0c5c26b9c2335326e844ab895f1212671c2159915356a683cd3e81ab32fe25749cf987c9fcb25849d190b5348e1094ce58fe5345650cc7af8fed12ba21849cf8f03227e27a47f49832b243256cb09831709ae708cdd08957218a428c2098f5f03564d7c9cf997f324221844ae4fed92c208047f65883afce620aa5bcd4312be34cc82694b6b75b2f749c39bad376d6c167db97cf360964d608180f8a8cf257c4439466b5336a64b099935348e256ac9ac959353214d410099352c266e844ab865d0e6247d44ae908f12b60c5c9d194331f064e7c7815a05a82a56fa8fada992c26256c18b9a2b12a96a66b099a9912b6258418b91f5326a065c48686b712726812d4cd1f512b6135cb09831712c264d4dd089570cba6a64746841326be660c43094f89d1b256cc9a9a9912c247d44af88611cb23a349f2976cb5336a644aa51f592b664d44ae89553533584c18b84d73846258435b997f353206acd5a54f9a73e6482c41d88325a25e94a7c5513a766544cd53593592b252344aa597f9fa265fadbdc4b5099e12ba7e7d04f0ce5584eb099c2f032e3f3cd9c86b71272256c26b830936f5568e1469184ac273f3cdd089573672197449c9c2f2c2610944ad9a0d0612135c85a95a312be63541358909326a47d494188872a7947d6e179ba112ae255434991f509ae0c2421280c312b238bc29a91f13329584e7e79ba112ae6ce44aa80c30e62197435b8939385e584c7ff961b263a58dc4ad9a0d0612135c4af84af24ce18e4444943309824c549419549326a6b744ac869335ca0a8c8d791f51f024ffca498ea52af65a94a3b4f8192b2243439886b7127218e4ca78f810b6a07a47ec56139f9e6e844ab9b3912aa030c398865d0d6e24e4e17895d07ea584c87f895b341a135c4af809124ce4a0c4ac9ae5054646bc734931d095e50cc2609315326a3a94349949923ea64b4d225613b85e25741fa8fcf3742255cd9c89550e62197435b893912b6683418484d712be0244933863925062564d728e69235e4c74b0984af111250cc26093152a92) (q (ReplayFast.packedGroup 6 0x109cb9553df92b252344aa52699bca37a46f581971c76256a96ccdeb1bd2065c6f28e3b12b552d66f08de931155bb614696ed27d9526e0d09bc9293548869108e0b1c5a52d2919db63308257fcc0157379e9a181cdc553c390c21f02852c9070c5e4294c8893c3084a11fcb9b5735882a6e84886846f05d25cd4796814d28d13e7ed618f9e9c4b39441118e2524664b649345b67af726d9c9e75811b02225527d7c6070c1252cad61c24927f22562c08d81120b94f1e7ad871b1ff56046c08895f278e07d414680dd3186255cd618faf118e4f7c3bf9379346a256c20188611f526b0cc08895f27be1dfc9e3895b118e601c06e840310c23dacd1a93793186255c7d781f50f4248d489797291dae10947f79a4724b22564b1b969737fa3f842c599250f8218bc3ee8f2b1e666e7a7d4d5d9366a692c9b6859112b6255c2128fef09ae3ea44ac969721623f8497e8f3d283e4374cb35bfd92be18d4dfe5235a78e4f7c9bc81f5309568d6d1a895aa7bf2574d1a895aa6f360444af828d01ba1dfc483937927be1644b8b858b1fc248d29efd379358660444af89070efe601c463895b080668d44309af727be1f047999103373f256c85a84d7339606a4dcf8f28a6f360444af89070efe231cc6189571f5e4de431a88e511da475477881f5278e60444af8907118e641c3bf863523aa3bcc77388bf26f223b44728f3d2602109414680dd0b225c5c2c685850f5e4bfcbb6947d1e663ae4a97921324a60fa47ed91f733e13bc6bcf8ef12d0e61ac386936ea60360444af8907358610943bf88c7278e07d414680dd2bb24c0498283dd07c60fa4b77997b28c246848d298a728fa4f7c79e863511ca23b497f96d3222a6e2ca968f331d723b9c77981211fb6641c92998e333e14c063bf88c7260167c6a9382e733e1601e18b895ab48f691c4ad5ac3a78e6b0c4ad4faf9ebe19747d7581192b6100c06e93c7374207d4c089807051a69ac9ec83d707d20f749fa841b27d26af4dc8581188364f1c0fa80dd3022256c18b987507ba3fec14f93e92f266af4dc85811a78e6e840fa841b3022536c4ac86c112460374c6189572d2e1444146975124f656a432e895b3586100cd1a831730ea582c4ae88611f5251cc7478f392c52135c886935f324a65e480e9aeb0e2647fc8699677319e6ba2a39c9590c7e51cc92a4e8fa6d23cbc7a68f3f1c8a63fc796921300a23834812527ba78e6e840fa841b30225d4446f94db12b20374c6189572d2e1444146983d24f6468ca348f9f010a051c4ad930312ae19744ac86c11d1e3d34491840330ea039cb73909d324a50cc9d1509d92ba218484e89591fc23cbc85c91372a9241acc708f312c0a3ca2b73c9570cba256436096e6aea34f1cdd081f508366044a6d89590d82248c06e98c312ae5a5c288828d2ea21974c8c9237346a256a91bd4db12b24f1cdd081f50836604449198c312ae1b04ad497510cba0374b4b93e92f261444146895d23c2256c18b893930ea0f7491b8e971d32162c80591690b161a3c4ac86c10cba106c288906b0ee61f94d6f87132b0259dccc3824f357a6e428b4d545042a4074dbf900722d24a4439791d922d9402e79c8e991d2e257443094b92de642c47a6906b042a4074dbf9433201548de4ae88612b52256491b90b10ef24fe4c328f2eb23360f48d194691f3e25747a68085028e4784a5c9303103a206c40b8819282a56fc397895b080661d407399191fc25b9e77296e7283d646632e858b324a45a4c8c92911fd641e2ba8dba103ea106c1469411097a4fac4ae97512a8948de40c895927f261947f054dba9b64f1e1bf8381297e4f1abf6c95d2fda3b5440e93df246e44bccc94fcf973a2d447db91b32f9e3f3c94c9baa9f9f2e747b18b511f6e46ccbe7998d25326d3a980d5451f36692abc0dbab2ec959fed9b9802b3ef256429a96a8a8d7256c081811d28d56cf68e183fd367944562c8860731e54f1e9e3895aa3d3256ca0e91e91e596e7e17591de9d0b394473e8e8512d56ba68238f2d32ae05344ac90e512461d5412992510b96661ad42db0132ad560e4b089232b05531e82e828d17ba531c4ae8961350a0244d7489570352231c79a9b9f1272445436087210d961c444ac90cb2a6e3e6ccfb967ea22b6e844b09ae912ae6a140d48bdd12724d6449189592cfe407494b816709ae379c6f19617298e2574048828d222a58dc463865d1e6a6e7c490891f2b0a514ca6e951d2a925e0442f886926023f3abc0c95902ce135c6f38de32c2e07c40d4918f356a256442a895525020a8c7049782a98f2584d4281a9118e378c6f38f3517ba24e4ba0895903fa585ca638167203a5e04a3395492b8a42dad42d05d374207c44af828d028e5ad44ae886112c22f74d7489570cba37ac6f18de71e6a24e40d49a85265225647ac917512461b0492a8ec523a244bca9090e51e9a51cc862895d0f4242e4d06992327623c449fc50c5aa924014c339368b5d32f74e0181f135d22f74ce690c4b5d3257c82e8147051a5ad4d7450c5a0ba07c44ac82a1373e066c1468282a16f135c85b560d92c2241cb06574192c21b04491893926b1390e72197409c7b24e471e89570d82248c862960b12a60244dd0828d336e391489791d0a18b09c4862842b09ae129418d831527a9431682e89230d826e8414699b72d1d) (ReplayFast.packedGroup 6 0x479c9128375295e12d42609799077e483493254af92b258d41f3948d0bd6548ca64830f295e0a6414a895936f6521493281ab224a66b2a57c959222e0f9ca9194af22d659349a191252af6059ccd98e6508d9609ec138f28a41b539414a916aaf33548c4ac8f2d335a058489281ab2f32483408180fd23d968864aa9421302225844918959291a17c42f7884f329e0a344af9793340658d41f38955284260444b0892312b252342f5952323ae58dcc2d916b34425a7409181210a360b64c719a711e59680eb1a83e712aa5084c08896112462564a4685eb2a4617c42f791d7109e20ec048808b130e2574ca79a21340670328ebd42130222584491884f0856473c8eb890712aa25744ac91172c2e06acbcd895aa3af104c4af5421a842475c4af8ff712b5548e08f9522a843213cc089358a3af213cc08935912be475cb1a81a1284207cccb851d7a3ae256acffcd43209a5772977d2ef33fd4dd64ab91b316c62d44cd58bdd0bd625545728acf28965faa8ebc84f30224d644af91d708564744a8d9ba1051a2e749ba8bdd33566c841f180912e2e660c18b912f109a20ec26b9ab526be06ac3e18fd120d61fac9245b2192aa4dd4a468bb112b2604442791d708560c5ca8d84d726be69f49ac895f209a350c6328b511f6e6a8c5b19b2137422e74cc68bdd2fb632ccdb19b2312ba612495994d112ae34cc423963515ca6da4bbc895908063ce408f80512c42424480d93a0aef35de4dba98d925825772cd5cb5115ca63a2bbcc95723662d8c5a8971f251a5da43009778abcb5024db3537598ca546c5a88fb735462d8cc249b2137422e74cc692b3062e255c8d9884f30224d64699895f23ae10ac8e8912f109a20ecb1a85eb0cba1c4c4aa8ae5159e512c20199c32fd6534426b9c23356a6c8c9af826b03564dd4cbf895d19666d8caf29ab504e241345729ba1173a2554a2597eb1a860a34d42895917625da49479b7531b24b04aeeccc9232e5772e12c9073849549608f9524ad57257465991972d5568864aa85eb2c6a0f9cc2d99a8a7374e6c40959a992be66a4d1099aaaa37546c82e81972caa07c40f9930330222584b33895912460344bba94e91eb65c6ca429433097a257caaa93591072212c96c8f6f1e6250fc8b1895d2202467cbd1877f120e5b7c7768ee51d724bfa8b1c03d051a0f8c8b195f6a3e7228444891f2aa37546c4aa558383ee1b04b545687acee4da2a8dd51b2d0e2562a8dd81112c224e4a8d99cd2b06257c25e819731b56cc636089233661546e18b895a9d9b6d1c8924e6d92be12f40a78e6d27c1680e8979a02b5eb3f84d7a8f2e9ea32554572944b1ea14c86897851526423b34b794dfbab5237ecd45584fb09e2572867d0cf2366255a867d0cf12a958f6b1e8960a19f417486798c3375b6eb44b0565992ba241cb2c50cfa19e46cc4ab5a15b42a2582b41d6831cd6479ab5fc1f52d7e25828a4d2ff2291388e0618954ad7f07dc0f49359342b248c4ac58f987fa63e2867d05d2366433cd0a4dfb924610944b050cf851a06844aa895b31860a94061805b12c2433cd1b8282b42b417414681a1342a37ec940895512b60a9406184dd2d7e421402d8e232a360c5418d93d5050537ee5bb905d1bf625840d091b3342a685c4aa82a5293658dc49192f912b206f40df81e92b0a5e0aa4dd05d051a526cc6a895d20ba37ec14681a112aa0a94b36912d23a244bc9ac895f2802030c7078091342a56348d99510ab1b5634ac4923f1fb65b3cd249b0ea93725640f4949aacdb46cc82e895501860a940d09511236937eec618954a80343fc0d0895b09ba428c4ad87a10f4643fc82e98d512ba685ca008dfb051a59b421584f3245a452ca4d89589bf72584c618954a8035004b3683f51bf550064ad84dd0f421e8c87f905d31aa2574a0095c3342a685c756895b09ba43fcd0c842b26ad68661fb895b09ba1e843d190ff2e0e700c14681a1095268642668f992166452c4ac81e937924fb2756cdfb26ad4af64ae852501225ad48d184471d06488ab36c4dd26ad37ee0d08dfb380610ac916828d0342452c4ac966d225e4af480c8954a45b07d40f4914b12b142ceb2d84331f19635682e895531aa6b52cd5c4bb335544264919108b1ab646c4ad572b8d82248c8e85019851a4062884d04323a15086146942105055f667af865d04f16d9e5ce9b66a7bf040c08291dca78f37ac6f28de9278e257443293df1d3a41749348f372fb2257443293df20ba49a46f28de922126e84b95895d10ca3a7439b860921f663547af90b312a9635640c99fb09ae6352b95d72b1ebe19748598954ae575cac7a68faf0c0e1a2cbb581f5245a40744639034a45b44bc1468214afb325844839659282a5f649168f5f084e5caa916cdeb1bca37a471d53c792ae068471d57d99f5e16cc9c6572b9d3a257487d881933f6135cc6a53df92ba219482e92691d2a3a642c393df12c25cac4ab99d3282a0a344aa80c32fb24f1c7af8faf296643ec3a387410c0a48b4756895d21f6207c4b080c31ff60a7c15381f5118e5e449d195530efe1f02916d25f245a3c8c78d916cae5737946f491091bd65caa9efd05d24d224e4497893527be37ac79b8de926f22574b1385871d323a54432941527724e347958faf2966164c87d87410c0a25548b6922d35aa3c6c926537992ae))) (q (ReplayFast.packedGroup 6 0x2e74cc698fd17ba5f6ccb381f512aa556c5a898e9364652345d89b6912b2248c4af828d2c9606ac28881a930924acca6880c31ff63d6c4ab97d9209a34ccc08886119e23c1447588e10d861b1442c95772502528c940886112aa030c6f68def1be2047c0289525249e406c7f0880d29ba3c7481191e9237638349de995b0ee66002a51d8bb294640e408e8e21249e3f847978779321e42c281cc95532ce257c82e80c331fa3feca4694a312b2248c7ad917b12ae443481c895520ba63f4a4689590d864734362981111d655dc430885911da23840618ffb1eb60a348bd895703ea6e84cb397d912be144421286e10ffe201cb3190431d4e1614a0f95791d8e50cccdb96e4a07340e48b2863f375d45967ad9164a8d3135ccb3895f20ba0a344aa81f531fa592c0d49ba1239a218421291a328d2022c042814d297e46ecb6e980b2bfa0bac9af8f2d20d65a9c1b787caa7b764949ed9770a94725644918f5b1e76528c2e4910d29ba4596dec90389e0b33244ac8923232e218463295a928e65a7c79792bf18f21de4aeb9409277a6ef4a128f052766406c94096032aba5494bb4971f2f1a350cd39972719a2572c9fd91651ab24a72a92d52512a963f6cb3895f0a224174dd09811239a21844aa80c3051a45ec4ab81f5084a63f438c90e935ae256c94084d7350a256449191e134aa4facb899a631e723d34ad4947326d147860fa828d3742255406185113022256c43090e925026a144ac892312ae6b5cc7e87130bde17c438c97d923c241ac3bc87731e56661c3208ec5282a6b7cadf858b1f3d47864ac892330222184874928112b663f438c895501864ef48f08f391bda37bc6f8811f00a247a4b73962129ba65128f0c95912466044c7e871323c22184d6b85ef21d217c438c851137420a344ab81f5384a2564dd0828d12ae07d47498641330e405c9d898bb0ffe468cc1e997cb84b7094b2d983d203a56a4a3995bf200e5b54a0a98bb11fa3c4c9215c25b02263f4aa4886121d221f438991e10bde17c4dd0828d03ea70947a695452172237c3fd970ab84b085480e95bf0d1a5b5447e984eb28b3f84ca25a85aa666a12cb3d81110c21dfccb398fd0be243a42f79ad712b6709440292ff214a5c2acb3d1cd0efe4174aaa890710c225540619ba1051a3fecaec88c7277a6e2c082810312b6135ccb38f3d336e61ea8e6c95b239a3fdc4af51cda0ba0a340fa895501860c2426b91cd302264c4c7e993122f6255cb6c93b912aa417406188c7120e0a340fa97d90612135cb589ba13022592c7fd920f054e2194b13885725026834a4e95690b0243742c9979f217e5dacb7d983ca93b0c2414692ff1e56527479b8777248e52fca6e96a7010a651a8e6c95933ee70cca468939239a680cddc51cd92aa47347045bb98612135cd349995377244aac98d17b12ae5b649dc8923118e417414681f512aa030cbec9c25241e2194c0085ff0bfa1804bcf99312c45483e0618ffb054e0a340fa964b09ae5ac4dd084252d26483ca5f808522d6047cabd80ff24ee13b42778e4532c1483e15383092d62030c14681f5084a5b74afe99071f0a6dec198833529ca483ae12c9390e4217bc2f89c249c133824a3f517b92aa0684c61917b2e5d66a6b4999a8a2170a342579c2333f20cac885930eb3cf5b74cf35b6f8a6a6dbab26c4c12c996a3639b9a8ca84350843909ba1051a4c64048942103ee647c8d19655035658d413e94a112b606a47e883172c5a65fca2394bf080238948a6531992aa4c644ac981112c2248ca1081f72caa3d7cb1a828d04fa647ca509ba11d7e2134427883b108e546c77e991f17ba4c64a8d8b511f6e6e845ce92cb2c6a50840fb94a135466e14bed93751966433c5b185e9251a6c94824895d344234ccd2f963b302267fcd06895ab3ff3194c6c9b75258267fa77ed0431e6e52fc04291a308263bf44ac895d3632248c7ad895703ee44bc46e939b042a537477c901d12b60c5c20184d727be493cd7a935f32493bf6b1f96c91dfa43dc2fe8f9125c25fd2d10d31912b26044a10991f1d7e2134427883b34424c644ac9811284207dcb2a81a9035658d4146827d323e5e4cdd08ebf109a213c41d83e301223f4429296b523463ba42269309076e621474185e92a0225547f9830f36f669e2d10c95d310a5404d06895ab23f4c644ac94211d7e07dc426884f1076211cb1a951b16a23edc4ad8c79062e647c3909420b23f2f74dd098112caa52845ce81ab03522d8cd51937525966e14d2f97db2c76647ccbf8954b23f33244b08923219e34c44af963516a22574659991f310a241c8cb9bb50bd25b246a18ef712aa4a34b4a93cf25a657728a1c95d1032450a98cc955291a1c84a105047a08e2582a10d42126326044a91896134426b24426991f2636255298cc959124660444b0531ba22e256c18b828d24e6549ca64cde532fd688620994212c6e6884daf895ab4436e84d73910d27fe256ad64c5ef3591680e2f59ac8aa475084c088961124625641f3830f2c6e213cb1a8955291a17bc2f885eb2a46680cd10895d222e532416e82d105ae257c87692ff26364c64bcc9adb224a609aa64da2112ba680cb1a83e712aa5084c08896112462564a4685eb2a4617c42f794c923ae0c3cb1b884f23ce2554a10981112c2248ce1951e7b81a4bfc98d91cf2632) (q (ReplayFast.packedGroup 6 0x43cca9f88e126de56a47978f3f20e63f6caa8598ba9b2487ccc583f707de638c82c88c7367625649dc895b0ef66bcc7b58f291e66432c7015059a7f2096c12f82612096416496d8f8d1f1e4f74a0b846f32d653747328f530792430cbcf94730b0a410addcc95b2c62616cddc4e0f90da383ca8188549fe74074146809134263fcc8c28fdb03663cfccf64e6ba03a231c26b9b7f032e06d4256518fa70607d428a8091051a3914c089b3b12b24ee479f895b1fb6231cd7d916b25f6214c42a918f0b22432c940877b0f823ccc3e99b9e9c53030c4aa55518b22163497d59e792ba3f3428a80911c8a0fd4cf395511c5249247948e6b242e4474712522192ba0244722886d249221ac91057ad9c8a4882e0ecb511f562e745b198453756255cc0190bd36d270745675b3ba39a2574d9d837d2dba5eb4a938954ae8b4ffc7968e732e895eb68e6895d36760df44ad96dd2e5e0c2421284d733f167de940830903de67dcbc55383b7424172816c95f118e40b28e6c95b239a43fc212938312aa5eb4b8396d928b2135c8e690ff03ea1094ce59c2327466dec2609693239a43fc26b97ad1fc60bac8824fe3a39a43fc26b9c23084a69f4ce58fe32e0e5b644ab979d118e67e4aed8f33368625649dc90caad27254c1469ba101865a4cdc884d7239a43fc17596a6b72367e4042916b0242048cdc8915721fa030c28484ed267e41f287ece4525ce6074af38fdb1f9a3e34174815921fa4b6cd0e84251f0a554c29882a72389455e1989156b68707d41519b4333ea5964c9357ad9fc6255cb8396d928b21094bce88c709ae473487f81f52f5a5c1c1ad895709ae473487f93a3064e0cac1949af320ba708caed842533f207d4cfb828d3742442c042960b1c8a03e413e82a730755eb67e49c332772672cd3e9c2327460c9c195832935e667e4aed8f332f5a53ac2768fcd2c3a5964a0a99fb1ee240ec80e980c9fc75c1cbce890709ae473487f8f3b103a25549d18fe3239a43fc9d184c1084a6dec26b881d1e7614d48d7905d32865294a6e9a99385d650e06182a31e7643fc0fa99f71f92650c04e9aa933f13f8e4ac8923294a1724e17880f1f9220c482e8e951d360a34dd099b71fc63a747a6992ab85f43fca6e96a6ae0f3194c088425239a5c1c5b1972f385e2e74bef8f6321fe5abc5a88fb73546663495984d728b264443d187a11e563ccccfc82eb2dba708cd3e99cb18f2255c146979d2aaa1dfc43091971a62231c67881f5219e332480290bb2bda6d0c9908cb31f9e5344b808ef72532575cdd5944f344a087496997ed30824ecc9e0960317665574b3f94092f723344ae59c0b1f124a746ac8d4327f5401614681f512b2255449190430b96030cad39697200a3d64da39b7309d6086410a95a904ae54b2a27d01d2a7e6494a279b44aa5b54b4a9f5459af3a473487f981103ea1444d0693a32e5e70bc2259555051a0852bcec95512be473487f99cb09ae708c85a996b097212cc3d187a1084a5c1c4ab905d01865e744919697208651646599a771f9a50e4a5f970f1e66406c78690caa8b34174061895f239a43fc26b842532d65c1ca2c8b511f6e6a8c8268d332b36047c78e82a30a6a6bb4ae796dd1c32549a78ed81119e233248cb8def37422e745a88fb7259666345b197df097631949598ded353e3bdcaeb80511e721e8c3d0904312ae030cb4b892318f243fc5d8938b15ca670cdb4970124664eccb01955d1e3a60446789ba115ca670c25d8c6518f25c045d88b9d36d248cc9d9960337da030c25c84b3203654941ff84072e9245ea78ecee51e3a4e82acdd1cd0f461e84212970721fe465ccb5905d051a07d44af9ba12b36255c28884d719922e74a2c8b511f6e4b2cd51998d16c65f7c25d8c6525661094d3e90b5097212cc63c935f209a34ccc088cf1219e2b94ce1984529a25c04dd58ef72bae6d046fa9bf305d2633cc2096a723fe4ecc7378361203a580cc92955d2ed245ec1518535326e506c80f808532116d06699981119e2257c25d8c6520ba6e845ce8b511f6e4b2cd51998d16c65f7c9598ae53386534477b95d7219e6114dd597012086255c061969712460a34288904d09ae07d4cab915b17626da4c0192332766580caae9b41203638848c395a71eb25cd2da0d05d12be030c25d8c65209a34ccda083ff130a101c9f4829f024242529f4c95f097212cc82e9ba1051a07d42129b91282e4fa4c6e96dd2556468ada0d4090a220a340fa9ba132ae2ec44ab981119e26d040619ba1051a6ba4135811d23596d065ee9b6719a2572ce058f89253a35646a193faaf3b4174061895f084a25641518535326e6bb4b6e9527013a650eca1979c9e3b3c74da0517b97626da4c0194092f723344ae59c0b1f124a746ac8d4327f547364ad91cd18ca2b948bd9b2716c664ec82e9ba1173a6634c7e8bdd2fb6659c0fa89552ab62d44c749b2312be0a34b258511199252345d89b6930924acca6880c31ff63d6c4ab97d9209a34cc8cb981110c233c421284d728d23ce4df892bf2bae4f6cdf8919718ca604467881f5295a3884acc971f203a6dd4bb1992527664d7cb0183152aba5c3c65997b919a2572ce058f89253a356497a979725e14f6e88693db28666fdcdce8f2d20d639849de9bd9276151a6a3484d7239a3194572917b364e2d8cc9d905d3742) (ReplayFast.packedGroup 6 0x4f0cb459a3b1cbe3974c48989f26560dfcce6532b851a09f499581f72a454f0e4309500ad17255472e895b08065a2ad1dc37512ba68ec3d188612a016246c489a7ca4bf1dfc4ab941f282a231c797925f27864604ce091deb47768ec7548eab07ce3d6c4ab837512ba0dfc4aa8e5b1cba397c79b951b07a6256cb99941f1f0a135c08191df06560d7cd1f89612772241c43296272ed63cac347903b0b0e3aa472c5a3b87ce0dfc4aa96971cba68ec72e88451eb6255c1ba895d06fe583cb4b8e5b0cbe213c1e9883922865b24a0a8ee10c7e3cbc2be85931ec968eeceb935903ee68ec1e9968b2ace50847b28591347e040cb99568ba1ba5ccac4fc0d120b96a0e31a88bf350555965a898e8b59f2d8c4ab94d5359d509694f8fbaa49f4084b4b991b12ae0f9c71591d133ae44bc14689552c1666a2ca5d4bf2ca96e86dd0905c9e4b6e8482e529fa53e38a4792570f92722582e0edc1d12c1560eac189609c7b38f44b0572bae562582816d02d12c169d67149a74a21344244b0569792462582975ce2925d560be714982eb6ab38a4daa50619c52418272ace291ca9620e71498829d5f38a475750979c52425ace2ce293389467e8cf8960b54b24e44b050779c5241dadf4dbe912c1630671498c0ac17582c4b05555aaaa2582a9fd53f12c1587eb0f8960a2a738a48a94f6d9c52454ad1bda3712c1612e714984aa23f447c4b057919c525e42bb6d76d12c15e8ebd18960ae9b5d344b04eeb9dd62582b3ace292ce9679e9dc8960af0f589c4b05027a04e2582a8ed51d12c15826b048960a0ff38a483f5043a086258280bd01712c1496e714925aa8e7247c4b0544d910e258295ec8fd12c14c4e4818960b03b24844b04e8591ce2582728c8d912c16cee3618960a82f1b144b04e758d962582a6cc90112c148164448960b20f24d44b051cd925e2582b6ec6c912c162fe4aa82a3317d6ce64ad84d7235e0ba4acb96a6a0474174dd0895f03e6545a908c28d010a032490857b39992465cbd959e99c8a67a2911cded332944ae940840310a937b66f68df1225538a64aa905d318638a2c69d8d3244639bc7329022aecb257c25998fa9c5341747118e2912be5d94288905d051a07d420d82791ff66ce479994bf2dba140c8e699070a6225744aa809124820b5414f9223240a536473a9416b6735d94714905d1ff6257c2889811051a07d4d9c841b367612cc25c8e512dba140c8e6851112ba0244c1e82d524463a1473a94d89ca338a44af9b3b09665d940fa905d051a09e40d481ab30226ce47fd8511297e0214af58e5112aa0a9c8e68511303a111c4ae93131f9a4af4a265b3ba39a38a482e976512be106c0fa8955051a09e40d481ab1ff625749208fcd36760b549025b3baeca6044d9d895928e61b0c8658e2912be106c28881f520ba0a3413c81a9035625747e69b39307a3fecbc38955053e0a9c920983133ce31945ce8bdd1eda2d4457298e916c63d8c7db9aa3370a5f6c65a9b630122596cd529b2317626da4d2f94d112ae5f64b4b8cf11a66248cb87994b1992406c07f810f3162493caeb99d5240a4ecc83582db0882580c7968d532aba3ce4d6693bd18f25094a0495652e3e350cc4f5473aeca07d482e981136722e745ee8f6d16a22b94c748b63308a38a46999765302233c4cf38c6517ba6cec5b1905d36722e747b181f51eda2d447db9aa3370a5f6c65a9b6334be53444af841b0a225e1c4ab89592d2e0a344ae983d124651cccea930b2bae2ec4664968b2766580c6a1955d12b631e4a049b6719a2572cb09520592be144482e9205243e536473a93dcb54b4174bb29811367225544ab9b3b12b223a447591cd12ba6a94b2d950921956a964758e2920ba5d94c089b3912be106c28881f52f0e679c1468279035206ac7fd895736762564b4b892312ba4904c1e8fcd2b526a9483582db05aa5c3cca5901b1e5a569c79c93f9208a509441993bcb54b257c288905d240a487ca6c8e7527b9679e4aa905d2eca3fec153976503ea41741468279035206ac7fd9811367247344ae99e730795d964ad8e291a666044678895f341a3194d9d895720ba6e845728b6312b2582c56790cf12461b044aa944b2dea2d4485e8b9d17626cac9c58f63370a65d4bb291cd196a6d8cbef92b12c76332484495d7209a0a344ae99b70eaa07d4c1e947333aa4eccb01955d312e350cb0995cb19a25ee463c9408b5df41744af9aef354938a682e89573676256471496c52d2d38a68e6895d27064174b2d901d03ea1454048828d1c8a57acc08842512ae6cec4ac93b9124638a4bec998b0d82582c49c94732b522554bee9b3b12b2248c9c1895501221454af586c12b5224e4b05965b084a4ee44439549231e39ac4ad57dd91f25f74480895b118e3fcc70796d525ce1c4cd3195bea5cf463c735598b92ae4e0c0fa905d051a6cec8e6895d01221454af5965b203a38a4bec895912463db413c8ffb331606ac0d488ed1f9a51ccad492e70a624884cf388c7324a3cbc4ad877b09ae3dac97f8f330b9652fc8dd90452b4e0bac9409a113175662e8e6895d27064174b2d901d03ea1454048828d1c8a57ac2128957367625644918f6d04f23fec0d581a91ca23f3497399070a624884cf388c7324a2554cc588c72706596c80e81f50a2a02441468e452bd62564491906b089a))))) (q (q (q (ReplayFast.packedGroup 6 0x61047e09b9b2c063d5cc088cf12f66620ac52d383173a2b94d8492cb12b64d1ccc6972f23925e04aec9bf8ad5f64a4b575b6598f25ef2bddcc793769477eab2938715c64e2ca938bb09fef6e6484453b7b5466c9c7db8ae32ab62d42c58cb6316a2670c85e9bb4a9172e74dca94091fda522cc585347b2366c9ae05dc0b268e4edca1250dba1b63e22af8c0c12be147268e4895f1fee256a8e4d1c9196625748ef98112706257c82e8d33173a33c463297bb36ca2f740fa8cc9314a465c5a8907f1f6e2ec49658fbf1f66464cd51998d1a865f6c8268e28a327464c931507fa0ee257adb2c95f239225749c1895b32365bd4db28ae533856d96c089383173a47244ae895b32362d8cbef8c651ec6257cb7a8b511f6e6a8ccc692b32f76465c6648cb319e25344c119b64b14b62944af57bba39225749c1895f20ba255457297ff12b6646c4ab8b6323665eec4af895515ca4174bff895b03ea106c9c1851124b66a1c8e4895d3236255c8d99b2716c62e74b7a8b51308a6eacd47907f04560a8cace507fb02241744aa8ae52ffe47244ae895b32362d8c4af96f52706319463c99c32e0241fabddcacf1c2e5bd45a8559d846657ac07495ceafff4e0c5ce8bdd2ffe630cab25bf5b7ea64128e4c95f083614448e481f506fa257c20d905d270602448ef959d2cea06ac4ad895f0836424a8efc28d20b94ba65d89ac118ca2e74bc695ff25d16766b93980f2c053bbee018b9d1ddd39062398e4133b2477ac5cd8b91965470e6328c7928116d964af8d331fee575c6329b652b8d4fc65d8895916c6255cdc299bb27e25f3ad9edb3d07ba470ac78cd3312be702cc7897bb284957965ce9b952bc941fedd08cc920fe32cc5d88cf1232e2b9463c8b9d2fbe31947b19b4b331a4acc9c58d33256e3bdcaeb95c72c064eccc2097612bfe50244ad996535de6ca283fc95f2e5e02444ad84d703ea41fc1be837b34fe5f0a9b3d5ff251d39566a18c6519e232ccdda93b32c063d5c72a95c732725efad62c5153589397e9408ded12a963ce2c8858d31e53c3e74c992532d258cca4f5acf96a261145d88b9d2e3e433cbe058178116605a96ac21313660872c07d197301d608edb1930aa57f332495f58b5b77a4b02723ce4731696e6e8cb930ab42b68544ac5477823e2552b1ad6350bd651da8c2cf4d0c124612daac86d10ca4612c17d3b3305e580cbdc93c937e66fb4daa9b9b1a61500ea1294031f113956a0497b919a2572c9e497e71caa4b44bd2982328496f06b0193c92b8d62c6dde9aa6a57f4afcc5891973781425ea8d8cf0ab8f34cc4af8d43209a571abd6ccb519924222acac95917665652b81c95716c6582cb815a8f92b22ecc86797c12176600a8ced38b32c93bbe5a896f725323bbad3fc28d330562b61ba98aca447256cab79222b20b625ccea9904ab2f256c876959734fd5c869409532b7eb6fd4b905a158eaa661ab3ed41101220a5c0fb967d342a4d62b1fc95d01225a5cb1f919d225e6a3acb2d803219e5f02dcdc1ef373538c64ad8fdb1c626592c2bcb511f6e6a8c4ab91b316c64a64dd598569c2f2554572944b217938664ae8091017e386470b97acab8f4b34ae394249ddf4e2c7775bb98bd627bcddc4ff381863fcabd6d7ad249141f60648de920f948469088952a96b379ca5a59b7851a6e84cdb5425a84a425c96a56838806256a83ac31721fe214a928d6370a6a4942714ce2920e94ba6974895a9c1f0f8c707546b820a51aa843ce29210d4526b4b914912c159bedd0966ead835b0482e4ded9bde37b274ece951d395b3614696ccae9b5d34b418960addb07a4b76588fb11e254aa38d47112b540c68189aceb5c738a4d7156018a6a5802afbc28d2bed531ea63895ab6632564d988960b3076e84cc14fdf9c523f7abe9c4251c525f4ab0fd8112c3d579edd095e6abd76e84af555df83e6577a8e4c1f51c524722ab9dba12ae54d8e71493629fcb3f944ad4fed9fda256a9e7d3cf12b56b9edd09ae6acb76e84b2d4fbf9f7e3c3a951dba1173a4a8c9655781973a5e02ca0d98d34be650272ece5d1cbe4d9c9aa895aa6cf256c1bf93671c560dfc9b396732c3244bc72b911318f22d447db9aa312ae46cc1bf93672ce60dd44ae977f2c3244bc5ce94a7313e31943aa8e5f0cba25542018b631cae3974cae84d72e664d7c86e941f312e6d3ccaa9608b69f350c6648375196625748cb97df1ec6663495992b91dee257c826837f12aa4174a258d33159e4a64dd59b4f2e0261049d992c9259a4b547dd929f1f125c9cc3b8cd12f72502457297eab13f4d9c72f837f06ea2574c4f924f20b94d9e4aa967320ba52345ee8d3312be0dd4659895d06fe397c6a1904d26ce68345a88cc9232e31945b19ba1173a5f7c7d98f631f6e6a8ccc697db29a23bdc5d8938b18f25c04dcc95dd15ca63a4c2295e4ace741744aa8e5b2ce6256c1ba93c306fe5a5c4ae960f1e6e410c8ed99c9278e61e43bf85cb23a2255472d8e5d1cbe21848a1976d30aa16d44ab84d7341e69f4cb484032d2e3cdcb9990dd1e3e1d5492f941f2e853c7e78f948d2b4e3bd4c0f874d25be3e4c422880aa78f4f0c1bf969706ea2574b078f372086476cce485cb23a2255472d8e5d07ce256c2018e3709ae213c9e391df2d5a0cacad153c38f464f0a92fc9570eaa497a9e1c37512ba) (q (ReplayFast.packedGroup 6 0x4724c9c91c712b60c243bf88610cba231cadb89ef126624dcb6588570f6641749d1833d06763c0421291c9238e4e0c348868d1ffa413cc2790fb1e8644bc7a6918503ea40d492d901d1ca663d2780c71529654616b19918512a95b2e4ad91c9327256dc49996d52502231c32e91c70612109426b93a3216a0cf419d96cb05d667e438a8f01242156dec08938312b64724463865d327221848e389552b6e44acc0891c9118e471c43085ef2f1e25548e488c7238e20fc86a8f3d33a258ccddc50d5a39264e446395b72daa17ac32e871321aa19d2bc7c8592f1e432c3178713206944ae895885310aa51ec3d987a12daa52cc33996330e6e407431789531e5667dc4ad84d7084a3ccc8e383092b7a172c2579b9f2d5a64aacfbc95933ee07bca3a59f7a38e67dc4ac55b7a3921ce4adb50d5a392407443e8953118e21849c181f521aa5bcc87d912f1e9a0a3410a51c792aa471c39387152e5e0a3493081f5302224dc49991c927065904b8891c10356231c757965d12ba64e47f35641a38e1c9c38a972f051a49840fa9811126e24cc8e493832c82231cb2e922b2c8247248e387150e4e231cb2e89590e465cbc146926103ea4e0c28a80912cb660f480e9a8d206a1644d0992fb31fe3cfc6fd9b7ea4572574c9c8fe790c24354b7990fb225e3d3410a901d2b7e6a3481a86910d1a5b5482785911fce484c3d3922aac8349840cb9641054e07d4bf2972f051a4e0c212979131da0244a94951935c6441c01e918ab1db60449c18b9d2e5e630c5b197df18ca3d8c0cb98ed3656663495981f52f2210946a192612c820a9cbf2828d219e4724678895d1966465c43098a512b631e466494d12e025bd487088c71dee34c426184b731524db4ae894e52e6e610487d980f103a523c84351c7ae5e4e0c8e39b4912ba54644aa895b28823f347ef5b49b692471cb97895512b651049c195191f9a3f7ada4d72f12aa471cda4972f12aa471cb888ec312b6135c2128cb32e5e2554a2591c728822b948e4877f10c24e0c14b8bb1292241fc9a39bf137de34c40a784bd302e17bc2f891c9270607dcc7397cd33223cdcaa49a1523e66b0c96a5817b02e5fb29a3d81112b64d1c9c18b9d17624e2c2f58acf36124b2c9578c65331a4acc63c8cf120fe57fcc5e94d124ba6e6c7e095d72c066fb48e49bf12f4255746a1981119e25eccd3a5b49ae22256296ad47d25a95246c089383173a17ac567972f12aa512c572895b29226d249a3938b2c6232cc63c886118ca47243898197366a47243bf88612e5e4e0c14b81f5032e5fb4c7688c701160474dc55b35af7263b4463940926da2164d9a95b7300621f443d91a92afd5246a489974a4bb5c045ce923324ba5dba761d81110c23b0c8e3d72f18ca60449c18b9d16a246cc7db92cb255e471cc1789590eaa2b947d5998d256666dc8da81f510fa21ec4ad8c79358a465c430991b28f657144298b6333861e8486590cd29a25c0421299871e6a6c7c99c934d33961ce456796751e4e385c66492bf1ca96b169c1865d2392231cb9799b7051a257428a81f50122085480e9a8d12aa6b14c0891b512b6135cb97895d0122145494092611fbe0dec1be94bf31da590c429953735f6040c71859b7ae5e60bc4aa944b15ca2ec48e488c70cba46cc5a88c6527062e742f58acf12b631e4c61871316c64dd4b2e9409336e1c4cb97828d2c6247244639a630122596c7ef901d072e3e6c81a5a63a32e31e4632981127062e74b97982f12aa630c9ba940916c6350c5a88fb725964abc5728fab331a4acc8d985eb31665e04a688acf28962ec46788cb32f76608c9b38fc12c063d5cbf3981119e25ecacdbc95d196a66dc9b3989734c54d9e5ce98d926ce5ee2c17c9552e5e60bc93a98b0ab936a9cae493b2b05f2b94b97944b21762574c1791b316a23eacc089383173a256cc8d8b63308a6eac430972f32ca4dd485e8bb310a62b3c3aa90cd269960be9c18b9d16a23edc96592af18ca2b947d5998d256625744ad991b3386534463c919719665024bdd98231992350c4ae9811232e32cc8e4972f270633c4146982eb163549c6f28eaea38f471c8e48d43316221acbe99a00b163471cbe99383173a2d447db92cb255e31945728fab331a4acc8d998b32f02534456791c718f2256cb978955289625746599197323662c49858b631c2e5024c0891972e5e47249c18cf1051a3324c175a0192ba680474e99d33871471ec089383173a2d447db92cb255e31945728fab331a4acc2f791b518f221f44aa8f330cba46ccb9789590eaa172c35f934d238e6c7c99c98c3159e1ce45b199c31c2e5344857842503ea25648e488c72e5e4d8cb2d99b733c20dec76094bf1fe663b4a9b50af92ba465c6648cb32f766e6c72a57e7afce4b448579424b4c725542f596312e5e41fc4ae80910a2a25648e4842503ea0a34b2d99b72bd61c94390871334c66a2c80e95a932d23cfc4638fdb2baa40d295ccef721124e5cdb1964f270d41fec088c7927062e7483f8b511f6e4b2c9578c6512b6646cd51998d25664ae45b191b31a8633c49e496031f826104b8092992f014f26c08919719e23324bd98ef72792620a8c9d81119e25eccc41507fb022350c63c895b2e5e31949c18b9d19e2433c0cb98ed12aa2b94c619b09268e2d8c96592af331a4acc95c98a52e02) (ReplayFast.packedGroup 6 0x4724de0518d882646329d4d05d275225644aa828d0342030c9985b5d996a6d743f59ad8a7534ea4c8d82a512a9646e38c905d12b6646c4ae8e3d196a31e4e018b9d15ca6c2496593112dda31949d485eb159e3d44cc692b320421364a108cf12c625a5cce6895f1c5649fc2098cc912aa472c940840707fe51dc9d4902109b25a5cb4799cd12be406cd18880b29ba3bfce21954904663b6c80b5477ab9e51dc08e8fdb272e5d94c4398fb1daa6a7c9428ef716a212e47699bc131665d24a449842a3974174c8d895d1c7a255402d93a920421364b1899cd12be104cb4b91cb29e63dfc80d94771fb668c4ca853a9a0ba5a5cce6895f2042700c715927f12aa0a949d491b52502256c26e991b00b62574aa180911c7a0a340619983286e43fcdc391bb35fa38629d4d9cd12be104c9d4895aaddb5bb44ac926b339a257a935d26b082612ec4ad84dd095d5bb6b76905cb81b37d46f8895f05b27032bcdd05d03565e6a8e1d6d50ce962269349888b1876ef49605703aa825c0ab1fd5412c7d7076aa09c1cacfb5504b3e5583aa82560a71ed5411c795d06aa09740ae575504b95574daa825d32816d54120594526aa09148a98f5504a635b31aa826cc2b06d5412c194426aa09108abbb5504aee5697aa825a5add6d5413759457eaa0915ea75b55049d65ad3aa826b4aa36d54128d94ab6aa092ac9dbf550476f513daa8244f2950d5412541637eaa098deb5ef5504d7b8960a3a755048e95a9daa826a72a65d541299625829acd54126b1467eaa0919eb54b5504d525be9aa826fa2afdd5412bf5582eaa0960aaaab5504aaa553faa8254facc2d541330968deaa09a36b39b5504ce65b1daa826c72ca7d541329d675eaa099d6ae5f55041c1511faa82447a8e7d541239d422eaa0908aaf9b5504ca75885aa826212bb6d5412ed95e8eaa097a2ad1f5504b474eebaa823baa75dd5411d762582cf3d54133cd5e1eaa09786ac935504b245027aa82409ab1ed5412c79555eaa0955712c15476aa0951cb3935504ce45101aa8244044b05135aa8244d282fd54120be2582821d5412085411eaa09046a02f550480b5473aa8251caa26d54128994af6aa092bca6275504989581daa826072742d5411d093946aa08e50b6775504d9d5021aa824082a0bd541282d39d6aa08e74a9b35504a6c5205aa824812b07d5412c1d476eaa091dab20f5504c8351cdaa824732715d5411c554746aa091d0adbb5504b6e5bcbaa826f2aa45d4092e023324a4591c8aa835504be689572e5e630c4aa5541af9a55044ab5153a9a26c8c95f59c592ba32ccdb1980ea3933324ae452c1a5825eb28cecb9d12b22ecc85d919cb7f36fe44a95487a4c22f72be6c95b2f9a521cb97828d03ea4724ce2827d04f206ac8a9895d0efe109426b91c31eda41dc29a822124b611c4ac2912f350643b4c3796f29edb5f34a43972f051a3db40fa99c504f206ac8a9895d232e32cc5a88fb729426a8c6a18b6318f22f74632981127062e745a88fb725964abc7d9998d2fb653446648ef72e5e33c44aa8ae52ffe6d8cc0796031eae2d44c228bb118ca433c9c195e52325470ebe694872e5e0a347b681f5338a09e40d5915312ba465c6598bdd18ca60449c18b9d16a23edc96592af1f665284d51998d2fb653446648ef71a8647243bf886119e22f1c8e197cd290e5cbc1468f6d03ea6714bec82790356454c4ae919719662f74632981127062e745a88fb725964abc7d994a135466634bed94d1084a332477b8d4323921dfc43088c719e2523483b853515c634c492d95652bae44bc9909b632de651f4787980f1fc2580c97551c397624e2c9c39b632386603cb018f5720c244bcaf5808b2fda5ee48c95061a39225743bf9487302221848cb8cb32e5e0a340fa938319e251f48d18d3120c1454ebe694872e5e0a348a9965a9edb5f347b696e8a90f256c18494872f9a3f7c82e81ab1bca378c0fa965e9fbf4174c088fdf12ba465c6599383173a2d447db92cb2f9a2f746788d4322222ec44aa8ae531865ffc7d599c336d2697cb1d8cc91dee256c63c9a691ff66ed4028980f22b6580c7ab971f279e5eccc414ffb92aa5f340618ffb054e0a7c0fa84252f225ac44ad8309290640941ff9b7b12d54446be6948d12a93db6be68f6c9fbf5f34146965b22a707d48a98fdf222209e2be6c1f52f9a257428a984b06fa5f344ae91c712b655f426b8309084a67e274ace951d3143a619696a6af9b07d44ad91c706125f349c190e920ba5ac44aa9a691cbe6374b6c957d084a668c94085153096496c1c985312df6409402b98c1274642d4aa98e351ca53a66463865d1d326494cb4901d28b95f36b6c99a321d2255494091c7270614544ad8309084a55f49d190b5065a409402b97cd318238d410b50e9b022218487491c70f661ec4b6c895b32724e0c28a91c723924174abe96af01220fd4d37865d203a52cca838e012f9964e6c08886121d21e848e387b30f461ec4b6c895b0d16417404883f5327255f4b5790350d1e58cc7f090cd2fa65b62866c959219a3804be6950512b21d542129383307a426cc5d94dd330e42042e58f5924a2514aa82d4772a093806184803f31ca380485a5939adb2256c80e9383012214548e38309084a135c0fa97911ca6496c257984b0a6225541c99552adb3256c8e396d93022))) (q (ReplayFast.packedGroup 6 0x6c7c79291b316a22d8cd43887d1fd625545728e1728965024bdf5a87a0ba5be49d489570cba4dd47158fa712b2256c20995c509ae12bca19972b225e6a1c81093392c163c941468755236a3b243d087a320da708c138895530ea3974be18f33010a6054cc391a31c164074c9298baaf7f4ea44ab91b31e4a2e745b18f6316a23edcbe7998d1f4e2564b81978118f24dd4715895b341a3194b8097df2562525cb7c972b26264084d8f92bd2f7e630cdde84132b8a135c257960b159e2ec48268d432f9a34cc8af95dd19e25ee4be8884119666d74bc687d1232a4a3a7d3d05d1f4e6c044ad4fa7851a41747d3895b36be07a482e84d72df22184c62841326ea4ea44ab865d1e4a38acb9699571e9a022c89794b921ee3cb4e0d881d0ee63cf4a769687208d3e9e82e96f9318a32cc79290bb2f9a2e749d48b631ec62d447db895723665f3ccc697df19e231e4664919712aa2b94a2599c3383a4ac4a4b9bb530e63e9ac62c95520ba49047928525012238ac9ba98c5317e07a4af39a87051a5be4a3c91b521fe256cd9c972132ad6316c62905cb17f62fc4ad4fa7a8e24bb6c079bc0af9b256c20996f926ea3c9471584d72b8a417414696bf095e112c222955504294dd6b7c93750bde17c471587212f9959867f2966125da3e9c97890db28494dd682e93a916c63c945ce97df1ec62d447db895723665f3ccc692992f024ac49ba963b12aa512c57285eb159e508467896312df238ac1468721364a69cc82e93a912ae46cc7928b9d16c63d8c5a88fb72f9e663494c978112aa4dd42f596313092647482e828d2df26d9465997bb301d6476632991cb093256c82e93a91e4a2e749ba895723662d8c7b18b511f6e5f3ccc692992f025f7c958963b364a0a34209895528962b942f58acf2c626124bdd8cb301221494cd48c6536466ef4aff928f17662ec471e9573235e59bac24d80f2df169ced399b6519665eecdcd98492d2e530c4ac5a73adf2465c6329b2318f269cc6649470b6cb104c29299a8b64b5be4d929b652f2a4b04c079a73a0ba50846789bc0af2b5e544ad52e9a5d269cacd4d05d07ea66a28c6cfed301d61269ac9bc0adf341744ae89552df24ea45b18ae536966124c9d8957236646345a898452f8a38ac4ac9ba133864ac4a25960b159e2e74bf5963b33ae0a345d88091196a256c63c8e3d24c26ed4bd6905d209a350c5678b9d2fd634cc6648cb512ba6834632940923924d9cde08cd119e24ab41f18e0b272d5be6b7c981d317e256ac0ed05d303a3ed4b6e8e752df26f148c6895512ba470cd80895aa3873f6c38890cb2c6e5b7471591c320ba4ea44ab865d1c565134d4e91d329b2226c45090350cea1644b6a8e0f2c6a21428e1d0472a9221448e18897345d470e9d489570cba38ac8e9960129b2226c45091c2b17f41744aa80c536026d7c20198bf1e59607682e96f912aa60747ed9b0112b5607682e895d37423ed40fb981d20ba463485d93a912ae6f14dd08ae5338646cc4aa944b383a67345d996f91f6a1c445b1865d051a417480e84132176257429280912d1a41740fb895d2e9e3b54da5984932762d44c2297c5256258ec5ce8cc9289632d4567988f26c26c9482492bf354e521c3909afb2aad6a9e82e8acf1daa2d44a258cb525163f94d538cd12e8a337466f8825105665a2c0ec28d2d693ed60f49bc51f6a112c80e8e2b26b26074a399ae720ba4ea44ab9bc53742257429280912c66086412091190826463432e89551c564904c56871331ca1644d8696d71e863c5cc719c00b1cb417438980c32c66086439b8e2b31ca484cdc39b3931fd6b9e82e9bc51f6a112c715935928e6104c8c693a912ae25544ae852501224984146924135ce55ccc5695e70482462c82e84431c563c8420980912752255c2f885ef3392473c44d9a610b2253fc9ff895aa317462c80e93a912ae197471594d9113619d4b6a91b4a317473c4479a610b22462cc7184af370e3e6aba2d05d1a862574c3b8f572fce572c67883e3018a256c70597449f6b4174de29ba112ba38ac14696bf2d695be682e9bc53742257429280911c565be40fb841326b258dc7da895ab78b41744ae852501226f140a698d7231a4ea44ab865d1c56104c23e99892b7e5b044ad9bcb0db26e3ab60d05d12ba14940489bc503d25be2de2d05d21764ea45b18ae53276255c8d99b4b231a2d44c2297c5199261244aa944b12ba149465a9ba133867074958963b378a3bdcbd695b912b65b04db15bc5a0ba6f1485d918d2752255c8d9895528962b94dd09c1d3386582c146895d012232d463c9bb520ba256c63c9b0124c23f6c8b5988f18ca33c4a049330b78b417485d93a916c62b94c9d895723666d2c8c68b51308a5f14c248955289632d4de292b137427074b1d9ad92f5a3e92d6ccc7937693e9682e93a912ae46347d29ba112aa1cdc664865d12ba0a340f496b5203a62b46789bc12766675434595beb15b41744ae9117315a549ab60d6c118c93e9682e93a916c62b94da598493276255c8d9918d16a26114be29bc525622ecc4aa944b196a2b3c7d2963b1e4a4d8482497ad20ba2b949d48b6312aa512c8c68b5112ae46cc5678fa51a6625740488cb512b631e4d8097bd279e3f6c8e492c935b23e5c1469ae522d661327cbccc919a23e5cae35ad9a0ba03146789bc0a663) (q (ReplayFast.packedGroup 6 0x55ae82e80c312b65a9cae784db09a24aead81d05d12ba0fd4048828d01866c0cd34911c9d173a2ca269042af375e6c4ad5a07a0ba25741fa809101860a347929a072ad600fcc9a9c20b40f41747928deb061e25740619a072eb137ae82e8de71bd607c4ca559cda0ba030c1539070a8a33c945ee8bb11dde2562b26d05d12ba0a34b264e2da0ba25741fa9ba1051a149416e8e2d295142dea459bc0ab9334c465a8cc92b925ee4b018cd11eae702c85b8e3b2b9651449cb4f2592aa3c944af99cd20ba66144ad8959275233c488b828d20ba0c5c93994c92a4d4ea682e93a916c66c2c9028c652d523ecc4ac942115ca64ecda594bd2fb6525c7159bcb1e4a257c7909ba11c4607a45ce9c2d2b2a6b4ab54cae520ba25647159bcb1e4a257c4ad8f21374207a4b549c3327522d8cd85920518ca42ec5d98b9d1ec666ec9599a9f330a0244e1691af051a521ca10956f26b251cc26b944b12ae6d2c9c598bd35a66a3cc2b94d52a3667bc56791b50cba21aca65873735c25b5483a99812b2e527ad69d05d1e4a34c463c920518ca38ac4ad956f1a8670ccd6995332fad508682e8f2512be6f2c4ad89591a8638ac79093a916c66c2c5d9920518ca31e469894210bd617c42f78cf1159e6fe49be994f2bf65194c8b9b07196a467495990bb281262f4a4b9bb52f5a575c0f496a91d9970ce792895f339a70ca766dbb5280548169029c3320ba256cbcd92051e4a257cde5998512b238ac7908ecd0122135c18499952a1a488a902cf25339a257a766c95902c23b34b54598592aa4174715895d12b63c944af9bcb330a4814d8e95492b8a135c9ac963708565d044ac960f2ade5bcc40f87fd27a63b2472090cb05d63ccca935857973a4ea4c2b5527aa4e4172de5d05d27522d8c8109b0b37962e747b19b0712b242ec5d991e516a23edcd51938b317a4ac44ab91b312aa512c5729c1d2c761974b6e8e7503ee3c94698895f1c56432caaa88c71a8667242f89677346616144ad8c7921ba5e7c26b956f237a256c792895f1c5621843bf95c53496644c3e651bd996a6ed48de97ad22660c5c1848cf12b5a3194aeb8acf1c2e3f04b938cc919a144ce82e895512b655bc26b8c7912be231ca258ae50cba46cc5a88bb312b234c489990bf23ba33249d992c926ce256c6f6832d2ba612ba9b3cc6528125c9c66897b926ce6fb456790ed051a527cd4659c99cea3c944af99c9208e5474968905d1e4a257c823951d1cea6724b6e90cb1c564a3cb07886121162014764942110b14a3e82e8e751e4a257cce489552042256463c90472a3a4ea45b19b0b37962e747b19b0721762ecc8f28b511f6e6a8c9c598bd2562255c8d9944b15ca7074b1d81f71a6238ac65a9bb52f5a4a3c4aa895b1c561c84ab7528fa51e41744aa895b09ae53744af87751e6e231c18b9b5f222e5a9c894842902ce542c23796011ce244bc8768e9521ca3af4a9f528f99e2575c664905d18f26f2c8f293a912ae46cc4aa944b2042256485d8ae5383a2d8c5ce8f63360e2ecc5a88fb735464e2cc5e9bb51cea5b7471595ad159e4a3c9e78fc119a239d4b6e90cb1e4a257cce48e03208e54746a193a912ae479432e8e2b19e2580c88f8cdd19be20acb23870f32d14b464ae960f21162004b795727a0ba34c44af98772e4e702c96895cb284a33c47c49b5f2f41447eae597e69dd7585c25751e5aa365b7473a8f2512be38ac86591e52c1e218442c8eeb289a5474402908aa3cb4174de582971e4a257c8f29555223e4ea45b1902136162e747b19b0712b242ec5d98ae536964e2cc5e92b118ca534473a96dd12aa512ca8d90971a6238ac65a8d43312a2b3cdfc895b18f25dbc8ce970124665024bd695d7280734c44af8cc92392580ce059727320a4b44a0151e5aa365b7473a8e2b2b5a4ea45b1902136166f2c5ce8f63360e256485d8bb315ca6d2c9c598bd2562255484b8f251a626fe48f2919d12ba32ccb1d97bb3736575cac1905d12b6135cd348f2512be47944ae960f2042256494b8047052e546cb6e81f71c563f6cae69281130a3f2482e8e2b30b6022cdaa8fca9f933f244308f4f10aa2164aaf95491df64bf2ae6d05d34d23f6c4ad830912b237b4bc590ed2b9a026cd118fd502165ccaac1cd43204225646f78df32b065f5c96699d936dd3c9682e895b1e4a3e9c14b96f91c56437c4ac9297360253c49dd95c5062a64a48dd9631224a0214b90972ca7773e9c4ad84d7082612f425754f189ae0c6ca7850dfa0ba104c7d384bd2df25d048108e2b2d2e474489790df1e4a39b49dd93e112b64ea45b197032b8a0c244aa8ae52c6217ac6328fdb159e6fe49fb920319666634a639023237566365ce8f633696663484b97db328240c4db19b9b301e6f02b81c4131f4e12f44ad84d7095d3e9e4aa905d2df24ea45b18f25173a5f7c7b18b511f6e255c8d997cf331a3e9c4ac97032f024ac4a4b9a8726ea38ac4ad9a0d2e5646d41f18cb318ca2ec49c597c118f25c049199b9b2c162b3c8268d432f9a34cca2595dd1c2f41745728e1728124d9ab95d05d2752255c9ba8e2b1f4e2564b7c895b341a319463c972b257a4c4cb058acf20426c7c8d98b511e4a2d8c43e8feb12aa2b9470b944b28125efad43d05d2752255c9ba8e2b1f4e25644ad9a0d18ca5be463c972b257a4c4cb058acf2042) (ReplayFast.packedGroup 6 0x7c40d49a7f2546406469893111f666cac9c59b852fb6534495c8c792e0261049d9960325ad52a682e8df1272e332465a9a6918ca6fccbcd92bb2952065c5a881a116c63c945ee8f3f37422e747b18fb727e25f6c8a493b31bea5f7c7d99a9f1dee33c4b018f5728a23d7c061828d12b631e4a0497b919a2572caa398f12d7e5ad413e55479a62702aa54d05d34d237c49cb979b25763c945ee8cf119926fcc6329ba1196a2e745d894a912b64174aa3979b1e4a030cbf38f29209640fc82e95472fce3ca417291bb12ba4904d348df1272e3c94ce68bdd19926fcc79f8c65196a6e845ce8bb116a23edc9658c791f7e4eccc2097012fb666ec9f8995329f53efe6648cb51be24e5cd348c651bea5e6c95d8b511e4a2f745d88fb71f7e3eccd4f8ef719e2580c7ab905d1e4a030c76f82a520e13b7ed348df1272e5e6c95d8cc91dbe4174aa397e71e523cdcbcd8f2501862564b4b96bf26b241c4a0b938d2d693b7e6998b6328a233c4df98c65196a31e4a0497b919a2572c76f503f92ae0a9483854a992be34c4b5f92a320324c447d99b2b27166e14bed94d1257231e4b8098412766580c96bcdf51be25f5c6a1946ca293610463c9700a09741744ae9ba12cfa67cabf3d05d12ba6e842929a691be24e5cbcd92bb1e4a2f746788cc937e63cfc6328cb5173a433c5d881f32a2e4a8c80c8b5126222d8c7db8fb32f9e4fc49c597db28a2534495c9b632766580c7ab8c7928125ee466895cb1a865f9ab97d0cb33ce63c2aa3d05d2f362574aa3905d1bca3cc46f0979b25762574048828d12b25a5cb97838b2096452482e8de11bca69a46f893972f364aecb97838b25ae3c94ce68bdd19e23324df98df518ca32d44ae80c337422e745d892412f4e0b6ca54905d12ba0b6c9208df51bc237946f8979b25765cbc1c4903f1f160e2c96b8f25339a6e8404880c31cde0e341dc83bf1ce6539474384b320e20a9484a9411343659e48fc54a9a9520fbc4ad8c7928822d447db8fbf25963eccb7b9a9f370a3bdcbed970130824eccb018f5726125d24e1082a520e145264af96bf26b2505c8a48ebb12b651047c65547aa8e4174798895d01222564b4b93593676505c8659149225e5d344ad951f29ae015cc69554792be1494aa38e6f1cca256c18d805720cd708682e8f2517ba2d445d89199270e5024dd08b9d1f6e4b2cb7b9b852fb65c04c2093b32c066cdcb8f978d2cc14c2682e8df101863a1c25983630922134483891f9054a686a84ac9592d2e5afcd1b9200a9cb4174061828d12d6539414f80f91bf2425295dd05d12ba2564b4b83e3257607c40f996bf346e257c92082db29524c241dc83bf1ce639747e89201297e12cc7929c20a5774174061828d1e4a37ac13c81ab1dd2256ae10dc21339a4aeabcdd79b36066a9482e80c3051a37ac13c81ab1dd2256ad81d05d1be269a463293972f366c0c6649bf3196a030cdd08b9d051a33c47929bad2c7a2f7413e92a32ab62d8c7af81a926223ecc9db9b8528a25f6cb1d9b633046256c9d996031eae5ad46989c0b2b964c1c6684ee9a0ba257418b997ead6b417426b82e9118e0a7c4ab8df51be26e844ae8091051a2564b5a91a31dd2443480e9925317611bccb18f8f1cfa3e740b85b03a0ba332479f8df1196a2574dd08b9d1762257ca088b511f6e3efc9659b0320ba6e844ae828d12be5ad480e941105b60244cc185251e7e2564b4b83e321824c24d248e5d108a652cbf7880f0e2a1c9c4ab85c934096c0e6788f25375a2f745b193f135463eccbed938b29a24ae4a289b6327666f02bcddaa520ba030cbcd81ab20e20a7cce69ad517ba69a46328cb536064174061979b035641c414f9ad512ae256414699cd1e6269a44ae80912d2e41b482e944112b541b646399e720da33c41f1884b10722114be587c334a241ac3ba96811e56172cdf4880f29ba3e8490392250a466cf2836cdf119922f7479f9ba1173a2d8c7b18b511f6e4fc4bed8c65196a2ec4d51938b28a26d8cbef8fb329a24ae40f981f137e6256c8dd906d2b9231e4a045b0392be6c0c82e895d05b649040f981f107c64c0ca5490a32cf24992d81ccf1360651044ad5b039be26e845ce8b632fbe3ecc7b18cc91e7e2ec45a88fb727e26a8cbed938b29a24ae4a289b63360559e6268895aaf3707cc0f8979b2376256abcdda691be24e5c82e8cc917ba6e84d6a8f3f173a2d8c7b193d512ba49a45a88fb727e25f6c6328cb51be22ec4d51938b28a26d8c9d997df1f66534495c81f101225e6c82e895d059a0f8c7e89679084e48c2bcdccf12c063d5cdf98c7928125ee466895cb1a865f9ad81d39719924eccde059e9af1a5982d34da6920ba67a4d81804716a23edc19c833d064a0cbc022979b340e33c44ae83f537420244061828d12b25a5c7ed911d22b645ac745905d1e4a2f745d88fbf37422e7496599bb2fb63df4a4b8cb52b72332477b8c7912ba0fd40489bad2c9a6a8c9c59387376a4ecc7c299eb29525a1471683bb1c4e4f5472d956a9d175afc9ac8e8b2c7d3e16b01895b1a623e1426b96a708ba350c6a9946cb3d34174dd09b0306720cf4192832f2f3625741fa809101860a344af852533d64904a5499e920ba25741fa895f29523c94061828d1cca39cc90091b12d4e07cc2518278b3d33f6c88e99e92d0a0eec71393d51cb6)))) (q (q (ReplayFast.packedGroup 6 0x33c46648df11fb632d44ae80c3051a2ec44ac988b20ba3c945ee9a6918ca6e845ce9ad516c65f7c7d989572bee33c4a548cc91be23f6c65a895d01860a348678bb112b249a45a88fb72f9e66949c597db29a255446f48e9b1e764f8ccea8ed51e5a4e1c87398232766580c7ab921320be2b94db4971f36ea256c02899052e5e63c4833941d34a1484e82e80c329523cec6f88f2d1fb62574048828d24263844702906712b537a64ad905d1e4a2f74d348c6537422e74d6a8b632fbe3ecc5d88df1295249a45a88fb7334a5f6ca688de92bee33c46648fdb196a25744ac8e3b2b1241740619ba11e4a6b544ab94a924d238ec5ee9a6918ca2e745b197df1f662ec46f88b511f6e6694bed94d1219e5f3c9c58f372bee33c46648fdb12ba024465a828d12b231e4a1c905d18f23cdcdd08b9d16c63d8c4ab8f2517ba332463290cf1762256430085e530022b949c699e7364e34cccf9994116a266ac82999c336d26114db19409320a522c84492c92c0663c2a1cd7012872109c7928bdd19922ec4dd08b9d219e2d8c5a88fb72f9e4e2c63299a52fb65c047fb9b991e6e255c678895932d21e8c8219be928563a7ccea93b3378150ae4ac8f2517ba3f149c3940923926f02cb4d05d1e4a2f746648bb137422e748678b6316a23edcbe7938b18ca6694bed97011fee3cdc4ab8cf112b22b94db49565308a522ca0496031eae65a474f942b320a231cc785969b2d218248139bc133ce231cc3399faa8736e647fb80f909ae0bac213935f2d4e50e4bcf935b33be1e8c821543992be6f04a1c939d27655626ac48eef36c642248d88c7920ba69a44ae80911be23f6c14680c3242652a49348f2535aa32d4afb958907de6aa482e8b631e4a2f744ac8bb11dde3194a049ba1173a2d447db99a52fb66d8c66488c712ae5e7ccea93b32fbe3ecca68908919e2580c7ab969f366e0a34708910322b64b74b8f83732f1a0dc489c9660b553135cd5451b192be34cc8d895d7324a63646688fc12c0663c416a8cf12b9633741c69426b1174f54794988b2ab63ccc7af9551276e4e2cdc297db29a2675c82e9a6918ca2ec47928bdd37422e7465a8f3b1daa57dc9f190e719923a6ccea93b335aa2d8cbef8fb329a24e1cc118cf12c063d5c5729b692e3e6dd44ad990534d23194dba95f719e2332465a9c0b2f4a67a2cebd9d733ce231cbcf90cb33aa5a7ca158ef722923f144ad8c7927664e1ca049603320a3d5cc7459d7a0ba3c945ee9ba1173a6b545b18f63276e6e14bed95f733ad3caedd08b9d17626cda815d9e7118e40ac795506fa0ba0a340f881a904f167a663c99e8a0cf0bac83359259e4a2f74dd090cf251963a63e1942b282a19cc4518d3138154d6e463979f37d250ac797935b31d2649271dcde91ebe38eadf4d05d12b25a5ccf388c726b2432c41e9be9204e41bca0a8faeb2d35054cb486711ee6257ca1990d0abef3c946f595f71bca3ba44ad55f7a0ba37c47ed895d01220f8cafb8f251bd652a47e88de11bf2652c82e895903565a5c4ad840309ae4774a6e95f120366ad44058845346d3f4682e83e30122030c7948fd12c5e577c08783d6b1d32564b4b8893113a476aa54d4a920ba3c945ee98e912ba4aec4af9241051a6e8404899830a4a43fc6648df11fb669a46328cb501862e748678bb119e221644ad8c7925022b94842831b062a46ecd849b2716c64f54a8b92cb3282468c13e8b513356670cdb4829f054e6114bb99409291660c4db390892c063d5c66898f137ea66c2c74d05d12ba0a34dd080912576257ccc18b9d1e4a6eb45ee8b631ec663a418b895ab1d36cacdc297db33ae46ec4ad59d7a0ba3c945ee9a6918ca6e845ce8b632fbe3ecca68895d12be49042928091196a030c1468de11bd207cca8b962f23462d4414f82a73062452463c99d728122b94c7459d79992422467891c937814aee82e9a691be23f6c95d90ff18ca32d44ae80c328966e845ce828d12b2675cdca831712b56e5682e9ba112ba02446f88fdb051a030cdca92131bfe1644ac483f707de69a47928bdd18ca2e74dd68b632fbe3ecc7b190ff36566e14bed94d1196a332495d9773211233c44ab8bb112b2256c63c8315281258bc9ea91c9053e0a9cb1e955b2c063d5c7af9b37118e50acbcf8fc5312e6754b8f978d2ac65982cebd9d72d7e2f7413e92a3054a0a7c1538b6325820c5c4ad52c199e26cacdc2895b18f2650457297db28125dccd9192c131be2564b4b93593676451486358df959e56241fb8d4320ba50248e496031eae2564ceb8bdd19926e84a0198df2cfa6b02dcad05d34d237c47928bdd18ca6e845ce9bad16c65f7c7d98f6321fe6cacdc297db29a232d466492bb2ee64224678895701860a348678bb112b22b94dca8b5136d2231c2c6984512b631e4a15831b062a5024a458fc527aa580c7ab971f2fb25e7cc4b99d5320a5e34e0597a52cc16e5682e8f25032e556ca5a81f12f36256a95dd05d21fe6e845ce90cf1762256495d8f25375a2f745b19b2b27166e549c38fc50ef64d6cdfc52bba0ba030c146895933ae5afc13e82a521fe4aeca54c31712b54aee5b189592d2e4d64d9d99d717ba6e845ce90cf36566e54dfc9145218d5e6e82e9269327d37c682e9bf31be269a46329ba112ba024465a8b9d176233249cb979b257633c47928bdd2952) (q (ReplayFast.packedGroup 6 0x61d40fb933d1ca23b2c9db97d904fa4e2cdc29941053e0a9cbed8ef72b665c04dcc980f25922114b649b691e0e202ca0a94dd1dc23d6431f8f2f1e72135cb849b6cb0eb41745ee8df1232e332463c9ad51bc60c5c7b7954132fe32ccdd08d33173a2d8c7b18c65018625645d898751cba4f547b493b727166e14ca097db1dee5c04dcc980f25922ec4dd08b9d271632cc6328b631ec66e14bed97013732603c5a891971992433c57298452bca3344c3b95c6b0eb41745ee9ad51bc6257c7b79541062e6e84bc9895701860a344ac969730ea0f749a8962f20ba6b546f183171be2257c7b7954132fe32cc8cb8cc937422e745b18f632a362d447db9aa332823bdc6998bb1271631e46329b852fb65c04dcc980f259261d41ee8845239a641cbc980c3219e602c7ed8fc52036573c572829f054e611489d95e51a865772b17d3d51e5258bc042907d053e0a9c8d1901b12d60964ad35605a0ba0a34dd0895936da112c2248445042a4f5472e9604b6d32d446598b6318ca6e845ce90cf1762256436e8bc915ca6da4c22971f2bca5e349774fc597626e845ce8b511f6e6a8c9c58cb318ca2d8c7b19b852fb65c04dcc980f232e33244ab89592d2e569c783880f1f8a205c9c38f2728125ee466898772b8d55066f595412e1d4bbe66892ef2d5663c2ad9d05d37420a34ad995af37e63b54c1897a91fb659aa7b7d05d1be26b546f18f6f2c3e256c63c8317035265fc6598b511f6e6a8c5b18f2517ba3194dd08b9d2fbe3d8cdc292b32fb653445d8938b2e026e64dcd8d3312be433c57298451a86579482695dc9edf41744af8de335aa3c947b7988d20ba6e845ce8b632fbe31947b18df11bc66b54b0f8b511f6e6a8cdc292b31e4a2f74bed94d1018641c414f89591ede3974a5a8deb260667345d8938b1a66257c259895b18f2100ccbf97012cf632ccdcc915537364e1ca048cc9301e465c9649acf37a23344c3b95c6b59f3c945ee9ba115ca6b3ab0fd05d12be378cd6a895701866e8414689592d2e065cb0f84bd029e474489a912f0856408c73693e1311a4f54b3297531c8e3d640219b310376406cb418e4ab5ab4174dd08b9d35aa2d8c7b18f2517ba378c6f8944b2f621e8c3d08c7931122d447db9aa3328251444ac904319e231947928bdd37422e745b18f6316a23edcd519b852fb65c04664919728e250246a190cf12b25a5c5d88ae536d2611485b948b2c1a580cbc38f57227a2b3c94692e92f655ec6bd8905d1a866b544ab8de31be2030c14689591d9607c40f993d515ca3d6c4af9ba1173a3c945ee9b2b2aca065c4ad91bb1d116cae4af904d1a66350c7928bdd18ca6e845ce8b632fbe3ecc7b19b2b370a5f6ca689197199233c4d919b752bfe5c7c79599f333895ec682e9ad51be221846f180c3051a2564b4b97b103ee4a643bf95552d7e231caec950126d66e2cb068fdb0b963cfc77293a11e5e210c93c5299a32e4a62bd8d05d1e4a2f746329ba1173a6b545b197df1f663d8cd959b852fb653445d8938b1be2465c664886119e2030c14697b1032e58f44ad8c792e0244244af941119663bdcdcc980f37815ec682e8f2501860a346a18bdd37422e74d6a8b631ec66cacdc297db17624e2c6648c652fbe3ecc6f8886119e2512c867895916a23cacbd89b232fe61dfcaaa88c72bb24c7c9b58acf371663cc08f8ae51daa5da48ac9ac122a64a2cbe897631f825ecce1b8e90afe73c945d89ba1173a6b54d95938b17ba3cacbd88b5118ca2d8cbef8fb31ec66e14bed94d11be2465c6788c792fe642da7ebccc9338b32ccce28ef7378157fe63295ff1fae457adbad19719926dd4bb1918925d93d6e82e895935aa2b94061828d1eb63c945ee9ba1173a2d8c7b19b2b370a5f6c63297df1f6637c44308cf12896433c5d8877f2aaa231caec931f26d6508c5679b8b31e62d447779ac1023e3b54d91915336ea5d8cbb4980f22b2580cbe88f572f6644f294ccf2517ba3194dd08b9d16c65f7c7d98f6336566e14bed94d119e22ec44ac8c7931122d447958eef253242da884d50131093a467ab913ca16f6c8c6649ba1219e51c485b58899e4a065cc445ad5a0ba3c94d6a5885ac1e2564c428e912211378e82e895b28520c6c0d58057241616446f18de11be22564b4b901109ae58449f7501190c21dcc3d090110f856b364ac96972c1937c682e80c3051a25740488df11fb66b34afb5199a0ba2ec48cc55f7a0ba57dc6788f2517ba52a46f88fdb34d2319465a895d01866e845ce828d12b25a5c5d89ad512ae2d8c7b1906f311606ac6fe827921c63cb48ad939703ee3ceccdd97db1e62172c772969f1a86417466481ab018637f49cb8f2517ba6e845ce9ad516c65f7c7d994d11dee37946f0906f219e256c63c974728b65c046988b513082575c7db94032f9e477ca044f31a0ba33247928bdd18ca6e845ce9ad516c65f7c7d98f63176266ecbed94d11dee255c67890cf12b23cc4865895b18f2516c5728b51364e6da4ab2984533ce522cde04f31a0ba3c94d6a80c31bca3cc46f0906f2aa264fc4ad5551a0ba3c945ee9ba1173a2d8c7b18bb133765f6c6329b2b27164e1cdb193b32fbe3ecca688ef719e2580c7ab8957051a2564aa8902b1e565c7cc6c8cd12b9663c2c45d05d1e4a2f74d348c6537422e74d6a8b632fbe3ecc7b189572bee) (ReplayFast.packedGroup 6 0x39244af8d330a361484aeb95d12f723f04b0197b331e14c7e82e8f2501865a5c7b44f9ba0ba14944af8091051a21841d28f9b263d6c8e82e9ad51bde37cc7249ba10a4a147479280c3051a5a5c13e829f054e148cae88d31311231945d88b9d2c9e4aa45ee8fb3254666ecbed94d1054a3da4a0493b727164e1cd919bbd2eb95a5e4ad905d1e4a2f74dd09ad52c9e2ec45ce89592d2e392489781f723a26eb45b18f6333765f6c8ed842b03e607c4c448c6523765e6c5a88fb735464e2c9c39b231c72424ca5f98b936c6509c82e81f112b25a5c724912f03ee07cc8ed842b212606ac8e898892376135c9af9ad51e7a3ba4cbf884b10724f646f1895ea84f33c4a04905d1c9262dc89789592d2e6b54c448c6517626e845ce964f25523c945ee8fb323a26eb45b18f6333765f6ca688df31bde5d72c5bd8b71a6162e66598cb531720e6ca13540997626e845ce8b511f6e6a8c9c5938718f25022baeccc91a865d748e496032fae51b2c44d05d1c926e84c44895d0a4614742928091196a2ec45ce9ad52c9e4aa4792907116c63d8ccdd8bdd2fb64ac4a4b895b061250a463c80c3051a135c5729b2727164e1cdda97ad1c8641744ad84d7061250a40f993d51c720bac19696a69c8709f4721829f054e520cb538cc905d6585c6f391f920ba0a7c28e852312b60a9ca4183092852448caa983ff072242fc086907ca3f312bc22e91f912d63ba46789aa127663e12b0bd61729c63ca2c44d05d1e4a41c44ad942935aa2f74dd0964f173a2ec4c449a0d366e5c7ad06c95b341a4174d6a895b1e4a2f74dd0964f17622e74a14988920e22d447db9aa327164e1c63c8b631ec666ecbed98731fda5ef495492b1292e37bc6f997d71a62350c82e919b316a50a48af95dd19e23f946f59a3d1965538e0f881a929c539267248f2517ba2ec4dd08b9d35aa593c9548df31bde33248cb955512be34ccced8cb32c1e31947d98d4332e62d447db92cb33765f6ca4b8ef71bee33c47eb9199270d37ded6a8def1be65e9c63c895b1e4a2f74dd0964f1bee2e748678bb12a3659445a88b631f6e6694be797db27165c049c39b9928125774db38ae53089583eaaa895f341a256aaaad05d12b6555482e8e492c1e6b54dd0828d12b25a5c7228e4d1c7e07dc0f881f323b610aca664e49a0ba3c945ee8bb137422e74d6a964f2552030c14690cf12b25a5c4ae8cb5012239147268e3f03ee07c40f98d531c92257c69890712d7e255c5b19907239a3d8ccdd97db256252144ad91bb2f362d447db97cf27164e1cb1d8c79376a5eb4964905d35aa0a34dd0895d012239140f981f1237650a41fa8337065a4f549248e5b09ae5a9a964cc65281247249648eeb0356015c871920b0b22350c950960319e2100c41c8845109669ec769895b12b24094ba394550fb61f5c4af863f1eaa6902775c1f303e24f5421394cd89ae424ca66846e9c73135c71c8427095d52164ad905d290a06acd6a828d374225740488e4503e607c48dd84d71dd5521682e9ad5051a6e844ae80911c8a07cc0f8895b23765212724d05d35aa0a34dd0895d012239140f8841303e63924849895a9c934174d6a828d3742024472284131c9a392471f814d23f607cca5f9147093e43e4175895ab3b74174dd09ad5051a0244726814d1c8a07cc0f8841333b652fc849895aa7b3256479493d91cba509c938906b10c261ea6f1d60f0efe61ea838d05d018606841529070b5ab4174d6a8de31be2030c14689591ede51ac3d4976d2eb2257caaa895b21d238dc1af81f736766224b24944d1d0a431c8b5986d020a6772b24d05d054e256c1af9ba112be5554b0787b70f76030c14689592c9240b48f19907239a4074a4f8f13232a085473f9b85098212d419d98f6b70b31e47928bdd37422e745b18f63219e2d447db97cf370a5f6c5d8938b270e61ccca0895b23360c2467892bf1e563e14b8f918cb1ef0cf4c7b5759b5aa68344ad576d9bc66b54bb68f252eb212ec1878959082670349ea8e5d05a65f24baf8461095d5db64af9759aeb2100c4ad5759a0ba546c7928deb1be2378cd6a8f6f12ae0c3c1f3946b0f72030c146895907ae5d6472e919f2eda5e8c9ea8819282a5f647d796952f1562164259884b81b4174d6a84bb08266e84e06979307ce030c146827d21e23cb404596cd23460cbc19c8e33240263e49ee546ba0ba38dc8749ad512b60c246f880c328d6505cd06895ea82f41744ac9b3b282e432c1469555314645aa71bd05d21d26b544ad83091be2030c14689592d2e38dcd6a9a0d12b538de4af960f2aaa476c71b946b06760cf407c50e9a0ba6b544ad8f251bc637c4061828d04fa07dc9ea90e912be6834d6a50e992b60c244ac96972c1e476c71b84d705d643a27b7d05d018606841528f2520e16b5682e8de335aa3dbcddd96689edf3dbc4ad5bbb863e6eea7b7dad51bc637c44ac96971ede257cb07935920ba0c5c4ac9021282e37accbf9af6a6b3476c215905d1be2378cd6a8f6f12be231c3bf80c308060c5c430828d12b25a5c9ac9ab509ae06a4cbf884b35ee629c9de8f3331e6667a7b7cf2520ba6b546f888611bc6104c7b7960f0efe51f4b024f6fa0ba2f746f89197199231e4d6a8de3062e257c7b7954132fe32cc061840310c26e84bc98d33173a2d8c7b1895718ca0a344ac96971762))) (q (ReplayFast.packedGroup 3 0x3c945ee8fb301865a5c95199bb2fb65344146827d054a0a9c14f8e491be637bcd918c792e023da4a0497a720ba6e84d6a964f1e4a2f74c448c6501860a34b4b827d054a2564724931f0f461e848218f6928122ec495199bb2fb631e4b80895b21fe6c8c4ae8861173a4aa47d994d11be637bc79e97d72f466b34b4f8f331a8638e4c5b93acaf4f257c69997a70a361484ae88d4327594c7ec449b2312ba2184d6a8f3d263e231c6f1531fa0ba030c1469697263e3c9413e82a536462574c448c6517626e845ce9ad52c9e4aa45ee8fb3254666ecbed94d11966433c5b18b511f6e5f3c9c5938736c66e6ca0482a7053e) (q (ReplayFast.packedGroup 2 0x4aa47928bdd1f66030cb4b92a333765f6ca688cb3051a09f415293b727164e1cdb19b9b1a8637da880c95d10c244048cf88c70efe5b7c7b59884acab417479296971be633c4b2a81ab1bd662247248f9b1dd2256a7cdd05d01863c946f58f9b21fe65fc4ad4df3a0ba62246328bb137422e74d6a964f2552) (ReplayFast.packedGroup 1 0xc44905d1e4a52344aa588992aa4174c448df319e26b5479e9655220234cc4af895d18ca2ec4dd08b9d2c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008846000000020004000000004000880004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008846000000020004000000004000880004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008846000000020004000000004000880004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 103, 107, 122, 158, 173, 205, 206, 210, 215, 219, 230, 234] 0x44008846000000020004000000004000880004000000820000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

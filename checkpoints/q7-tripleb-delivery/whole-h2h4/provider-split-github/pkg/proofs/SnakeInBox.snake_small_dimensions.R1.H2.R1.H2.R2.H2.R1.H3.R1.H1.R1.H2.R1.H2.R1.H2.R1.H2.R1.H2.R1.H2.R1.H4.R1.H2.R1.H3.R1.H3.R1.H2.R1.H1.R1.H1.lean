import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x124898)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc568ab)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x128820)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ca31452865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11a804)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b897)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102169) (leaf 0xe0dba372)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x102a03) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc51833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10f1ed)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x103175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de33c5788f)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd95ab248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc9d8c240)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc5a8b3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc658523e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe37a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1cc32863)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239452865)) (.fork (leaf 0x11518d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1161fb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8d6a236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120810)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe5dc4250)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd4da2246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121892)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba3544e895)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12581a)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe6dc638a)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb6d66234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2544681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc758723e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de39c578a7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1141b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc758af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431845) (leaf 0xced96242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239462865)) (.fork (leaf 0x11218d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1c23646b899)) (.fork (leaf 0x104177) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5602c)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10e1d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc8589310)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x141852))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd45a1246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10915f) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x105169) (leaf 0x12789e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x104a07) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ed)) (.fork (leaf 0x1822844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121812)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10813d) (leaf 0x112a23)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb255d2b8)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b875) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2d44e895)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba56d236)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xd9dac248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe6dc6250)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb6565234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd5da4346)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x10f1b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5a034)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb956b236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd8daa248)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120890)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac5d8ab)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb5563234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x106151) (leaf 0x1da394568a5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20238440861)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ed)) (.fork (leaf 0x14227448821) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcd593242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13a2444688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1298a2)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb355f2bc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x72064)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3545a895)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe0dba24c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c71863)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c678c7)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x124818)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x109147) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4768d1)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc678af)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xeadce252)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7aa275c7e51386200a274c8c7119a2972273ca091491137643d84dc89cb0ccc18c84e385ca0b9c15d44e193ee255449c44df8462214426ec87f05e1136e522896b0ce1136613b82ba80ef01dc36444d781a2034c17644d593ea115a269c82710520baa268c34d10f621d2118ca4d109a08c4428446988d21b2216ec2dd05b20aea267c2790879133617182e10575132e15f82c505d9007e1828a4100de01cc176801f004a033a264cead1d7910b62168d1a898f10b468c44c5885a345a261c42d1a2913062168d1286a70d4c61644bf86a630aa25ec353185112e61a98c26896f0d4c61243818702307a25ac381183912c61c08c1a89430e0460c449d8702305a1e3c3c71801124e1e38bfe89230f1c5fe448f878e2fea246c3c717f1122e0058bf087af0f5c5d4447f87ae2e9a23ec3d7174911ee1eb8ba286bf0d7c5c443a387462de223cc3a316ed0ea61d48b6a86b70ea45b4435796b60d5c1ad8b4c88eb0d5c5a4444994761e92222ca3b0bbd110e51f8510887f28ec27f40f7947203da047ca3d011d01fe51c807e84a7094c3d18a4e887b0cac18c4439948a19dc5648674886f17b433a44358cf6174c32c443381922902216cd0f00023442214cc030bb63012213c1831489044651e837d0221103e524821f044629142fb86fe87d301d4037415982b2196a011ca4b0532008c15043e594861964563865687c72e045c183e18aaa291a1e3cbf5060e2fda1c0cc13182a0df62fd8a4886bb300c5408c0486b330bc6188137826e050c521862114890d4e610830d18450d465f18be114fa2efa005c00b17a62f7a005c3e107c60f5c5d583d1173a0f1c5c683a316fe0e041a9835906ba0df41a8800b1d763ae4587400b80162c721a8c35116550df61be8b3486bb0d745a1435986b22d4a1a9c35316c50e061c08b7087c72eb45de43e187ae0f441af8bcf17a22efc5d68bb917522e6c5c48b8114f22e0a1abc357166e0be459c435786ae2cea1ebcb9f06162e821e8c35f078e2e2a1afc3d107ae0d7c1ad835716ba2d7c5ab8b4b169a2d1c59d811b16710f5e1d48b6c87a30e8c5bd43c7878e0ea41c08b6e878f0e8c5be43a996ca000c5b343a396e60c145ba438186a60d7c5b0435386b20d4c5a8435986ba0d645a0435d86fa0d74599437d86fa0e0475c8eb716190e060058b1a86fb0d44594435f86a60d6c5a7435386b20d4c59f435986ba0d64598435d86ba0d7c75b8eb516150d7e0058b1886bb0d44593435b86a60d5c59e435386b20d4c597435986b20d6c75a8eb316110d6e0058b1686b30d44592435786a62cb41ab83591d623abc582435980162c4a1abc35116410d4e1a983571d663ac4583435780162c521a9cb2306a328f458f400b94722c42004c009158a002a1a3c0091586002a1a1c0091582002a1a0c009157e002a187c009156e002a003c009153e002a002c00514da001a186c00514d6001a185c00514d2001a001c00514ce001a000c00114ca000a183c00114c6000a182c00114c2000a17cc00114be000a178ca3f14762962176ca3d1472295a175ca3b147e295215dca39147a294a15bc00b146e0022158ca3100150aae514800a84d3279c005426793ca002a132c9e30015098e4f0800a84c3277c005425f93ba002a12ec9db0015096e46e800a84b3236c005423d91b2002a11dc8d7001508e63eb8006846f1f5400342358fa6001a119c7d1000d08c63e78006845f1f34003422d8f2a000a114c7910005089e3c1800a844b1df4005421d8ef2002a10dc617000d086630a8006842b184c00342138c22001a106c60f000d082e306800683cb182c00341df8c12001a0eec607000d076e302800683b3172400141d78b8a000a0eac5c30005074e2e0800283a315ec00341cf8af2001a0e6c577000d072e2ba8006839315cc00341c78ae2001a0e2c56d000d070e2b58006838314ec00141bf8a72000a0dbc535000506d62978006836714b400341b18a56001a0d7c529000d06b629380068347149400341898a46001a0c0c521000d05de28f800682e71474003417189e6000a0b7c4f10005056e2778002829713b4001412389d6000a090c4e90005047e2738002823b1394001411b89c6000a08cc00709c2001208bc00709be001208ac00709ba0012087c00709b60012086c00709b20012085c00709ae0012083c00309aa0002081c00309a60002080c00309a20002078c003099e0002074c003099a0002073c00309960002072c4c70011038e262800881c3130c00440db8982002206cc4bf0011031e25a8008817f124400440a7891e0022051c48d001102862458008813f10dc004409d886a002204dc433001102661ae8008812f0d6c004408d86b20022045c357001102261348004810f099c002406d84ca0012035c263000901a611e800080cf08e40004065846e0022031c23300110186118800880bf08b4004405d8242001202dc11f0009016608a8004809703a40004049813e0012022c09b0009010e04b8004808301b4000403f80d6000201dc069000100b6033800080530194000402780c60012012c0610009008e02f800480430174002401f80b6001200ec0270001006e0028023000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f623d1c347097515f6185857c8f3f214c5264795909e29323c9c001047d1e464288a4c8a63000c298430f861e237a1c3c387149d1e3e18380ea85eb0bd452642fb85f6293230cc30d0c3101be182806e85330a64525443b85f200aa14bc297149509ae002826a871f0e3c5274385870a293a1c5c38b149d0e261c48a4e871b0e345274341868210ea0c2c185148905a60b48a4282c7058c521415f82be290a0b2c1651485059e0b38a428b970c1c2e542a18542292a14fc29f14951e3614d8a4a8f17246c52746578cae290a328c6511485196632c8a428ca7194c52146db923a293a364c347145500260048a348d631b2452340c5818a2902228c45114a11246182853e888b290c52780f503b6074c22243a9860e1ac42e585f114910a2624886db17d60d445f68bd317ae2f0c1d4416182c2290a141c28305120aea3c4c7510aa616923c3c69f09b91e16632868318cd0db61b682ba8197032c5204437948a19ec21b46c78d8e2d62233c4671d011e0e2338e7e87c70f8c5c2469d8d3a2e4a349c1990d2629123c0c27904fa1dfe4e689908efb291c2a8877a8cdf19bc522477b948e1c3c36647799cba271c72f42c79afe0b1c6c0477799721c4c65d4767948e1c342e986d08eab370c4408dc480d7292c14c806b05351d1e34881a905e21cae00282ec8e5333d41118cf28dfb1bf4524429d853a292a393ca4b054229bc14e405780ae2902391c4a703ed062e0c58a448e3b0424524876b14891c6e18e8aa9062d1c1e4e6850f13211bee43e887914b91be6527824f0def11941c346f5883a04ac1f346f38c4a18ac175422384462902376c1fd03d91bae0fe81ed0dc706ec0dc82ba8dc329142fb85c689eb0c044408a4c892718e431d82ea8917293c1b483ef070d0f4617c84f4878f18d431782ea8703291c3688ad90d990d7e2e886c886bb29242f7870d0e010d4e417882d05d5002e1ae849306a60e041d18c11078e002c5d6835f176a122c1a88bc68017122c1a883d117962f740058bf289270d6461d435d989e31342498c3d06ba30fa249c3a3181a12d425f847d86b230e21d1c4930dc211f45ee83a307a22f32370cbef0db711f45e98bda88fb0e8c5e483a9975a0d5c5d843a386ae0d7c5db435788fa1b6c37083a307521b1c1ab46e187c62e1a36dc69d17291b1e5208b5500ae2d5a35fcd01000e340a35ecd3b000a34f235dca4b1a9209f46a546b9948237c41a68df28d6f292c35c86b7149e394c4d58e548d73290c72984051ca91ade72984011ca9119e5288e7d08ce39ea23fce9d068e3a7a1ebcea500123a9a1e8c35f17760f5c34e83d117310d7e23f86b707c60d7a35bc69d172d1abe2ec86c88d4329242fb876b0e091a765c7851717211a6e5f08be30b6e16c417846999af2362c6c681879afe36046b98aaf1ad5060e27c85a080b329140c18059030d1a56178867786160bb2332c4fb0cb5198623384588cbb000413a865c8cbf08dc17846439022190a32ec247047d19562a686d28c9f1b3c523464d8bb21b3a325c95b1281191671b83c31c71190e40b82f08c7f26944cb46218c0e185a168c2d11495140e28182ea8c2f1f7c3f283188417291c0da82f1041608543654615948a19c40ee81b505e1184e527891915d6246a308c84b1499183e3638a4683bb29142e381dd0ce1183616982cb05d9119e2338605149d115622a8a508c17239c47482ea8c13195452146078666292a302c9f3148d180e1a4831a810f292c1508023149e0e3c1c3808700b60bb2300c4ab0635143e3ee87e305d5015e287805714890ef61de83bf05d917fe1bd8379057517f6526885115d6214a2fdc84d149917e648a8a4e847321d411c886a8bcf26944d48a4f049e0a622d9c5b30b6a29722f2c94b128e25144a482f10b5a16bc52e45e19c6e253471c45df9122225417845c98d162972200c4011495146607985188b8f19b452245c5949e0efc079838a8b87293c1df80f30719170610f812703e9033e06782f1000a135a2dfc88b110e0bc22dec94f12aa29722cdc8ed11d60baa2c8cc6b190103360668a408af72154526457986c608b22bbc87515a221ca2bac3c914b515ce522818d150a13c22b8ca41043e033a2b7c5f3126d15b673383411cd108e60e382388ad738dc71c895b12ba0bc22b4c0cf1481159e1b18a4e8acb0c6c55883168ac7187c4cb45619b3a36ba2afcdfd061e37fa2a0ce870a810326520821f0191155e55984568aab1c1c524454386d21142294c5291d2115062948e8e8a7b251c4a28a5c845b119422c41d5845a07520deca49037a291c38687068a77175417845398d56172a29bca0113f62972292ca030a4914d633e86748a6719f43408a5c8a5f38dc1e08e388a5b2034564880a8a57222452e45299d160d0c7464527956a0c7a292c5f70df9148e0e082ea831b063452245218eba291a0e6c1cd041a0bc228fc1cf05e11476521865315c219420eac1d505d514661c58aa5071908e611c82f089bf137c52644958686125228bc55f1491023e524855f011d1446139826d057501ee03d8557149914165278387071e016c1de82ec89b309fc26c4417882a105c3364503948a17cc33644ff860e173c31285ca89e70c1c0de8a490bea172a0fac1f5153207ba0d5c197035619ba278c187148913be38d869b0f0913b625281b9028e) (ReplayFast.packedGroup 6 0x273440448078a162734403490f8a96124246fc55b1491237622784e710d5236e2e986b091b31c3c2ad870291af137443a48d58a8e124245cc32f063922de0f58a8b03e122765228895949217ac38687049127290c2e983f30e1a29220dec1bd1491102620483e69123154c3ae85a0911f187c31b86ed148506f62f581bc88db27d42368a4c83971ac40e5864e9117207440c8a5c84a3094c1288a4c910f274c20e880290d3292c1fa80390531219e175862d07a121962f7870484c32724004423d847a297412ec25d04c226520b1ca4302c629fc0b44631948a2744370462d8c6218b4175413182620aea430c79b0f55188e313862305d51dfe319877e90bf1e34551829e90b7175c17848558f1608cc2fc48538bae1b2a428c8e311ca0baa427c74f0c521d2a0e8ca4d0aa21b340e88790909b155456f87029097119452848499292211e4a582f0907f18a44d2899c86db0dac1b64823848a1e4a410c02f025210ea2bcc57914a1206e52580330c091efe1bb837505751ede0c8819505d91816525824f07fe0a6222dc46508b511b6302846d149d1ed65218037032a05923d9c031028a10ea3d4c28b051a0aea129c25314951e5e70c8e2c897b38346f484bc8eb3371c6eb47479b4a36d2394cd831b2d1b1e6ad8d6e8d7f356c6ba46bd8d7e1af235dccbf19a51ade65f8cd88d3b12dc6544695992632a22f9cc93195d127624e8c808bc7310c62e435986b2315a2eecc4318ad130624787b71b09123e23a87291ae111d62ee8475091e130469245dd8d76357223ac56d08ea1ed4675456d8a721ecc66a453989de1e5c66044ef896e1b1c65544b7896e1adc64a44b7893a1a74641449d891a12dc636448d86b2127462c43e9860a004c26683e886b312341ac8c448057003c00682f9009e144401540078eb2001c277451b85a6205440f82cb0d29145634481a50e8d132631688e5060e17cc2e885388967235428d44859416178a217ca2312cd0d565118514845728843d4409584560252049c3550125020e1aa808281fb10bc07e43d3890a0f4a07dc48501f502062428080890712cc24141138966044a1abc3570f7d0d6e1ab8bd706b617745f4448d86ae12342648bd888cf15b423347bb8ada1eea3dcc7b90f75205e71a8e44901738cc72247fd9c6a390a3fdce331c851fde7098e248fe7384c71147ef9bc213123f5cdc11ba11f966df8dd08fb336746d847d79b3e36ba3eacd7b1b1d1f4e6be8d8e8fa335f46c847cf8972359a216ccdf08591f36670842c8f9732d466547c9996e33323e3cc89193d1f166458ca08017002c63c47c3801631da3dfcbd709190d5e3df835717651efe5d78bc487af3a541eb44bf9d260f5a25ace951d3111f67498e9885130a2463043e38512317a005c2890016318a1d1c3e3188d0a263df847d097e12d414483a3181d1efe1f18c4a8f7b0f8c62443d79d2e0f5a294ce890a51119e73c84668f7739dc23347839ce61e0a2b6ce510ad91ee6727856c898f393426346b99c96131a262cdef0989130e6f684c28abf37ac2af86b91bed157e2af8e028f6f35b4394c6bb1ab112e669584b8896334a425844a19a4e128235ecd23091d1aee26086bb0d7a34846978d308d7b1af469f46bb8d763532216ccf1085911ee677847a88f333b423c46bf99d211d2260c7b509821afc673872919ed1afe35f8d048f6b33443d9ccbd0f2f329c363cc910d6f31fc34ecc69096f315424ec359188112365f3835a86b317741ac84b7093a301c5f2848c86b30d6461945dd97aa13265d78bc085372d1c14d447f968a0a6a1ebc4c907ae11fc75143d787ae3aaa264c4c90bba11fc75045dd87ae3aa22b6c56d1cca1adc72d456d8ada39ba263c4c71cc61adc72c44c78ada39b2262c4c50d7237ea262c55f1c0d130e26186b91bf1130e2af8e04897b12f435c8df4897b157c70044b9897212f46978d38897b1af46a344b98d763552258c4b1097234bc69b44b98d7a3512258c6bb1aa5128625084b11a5e34d2258c6bd1a85128635d8d50891f123c2508d2f1a65128635e8d40891f1aec6a7442d885a123c3948cfe891f1afc686447b898e11ec3948cfc88f71afc6854479898a11e43948cfa88f31afc6844475898611d43948cf888eb1afc68343e387c612f41448c0b09610f8e1ac8c3686b70d6c25c84a1091e30221adc35918690a6e23d869d07c611e41ad84750d8d033e2ee8a46804b290428b855b019d00860108a4b01a6009406f829b066a16922e4c87d10f2172426e45e580021f6c3cb4545826a1bb229fc3050a8a14fa1b3c6d90daa24da1a6c367069a29021b3c897063903ae183836701de03aa2d9ca430cfe199228cca4f077e14621b2c945128e16cc2f2423f8002091c1b2823e8cdb232c469831e80a301345228051139a19b23b9c3070276042407546d1934226e44cb4435886a290a367c2230ee512ee5018a488937168c56685a888af07b454681f087e7291c3688acf0d9d0d1e198834707e6126c25d445394a2115c55a845288b3294422c8a9908a519c63388a448f63115c528444f889e29423d7c45914a11c163828a488e031c0452446cd8d9a291a365c6cb148d1eb63688a468e071c0c52446ff8dfe2922339c673148919d633a8a448cb7196c52142f785ee29323d5c0010f2d1e9e48b8a4e86870d0c50847a5800a))) (q (q (ReplayFast.packedGroup 6 0x58248dc30d05e11fbe48d82f08f7b293451287948ef31ef43bc89e68f7b293c3bc8e31102e29b449146bd8ef2248a25eca650fdd11fe23f8a650979157e532855e885310a43de447592ce1af214dc42912ce0a6c23a8d748943259c250453988520a6c29c8cd88963259c25847cf92ce1f3a1f1c42907c50e8e21483a2851310a4144448f8852259c14d848e8d3b10a414d869c89df10a414d84ee89830a6c21489670982365a1acc29b08520d622b6c429053615b2552c29b085214e4669449d88520a6c24e448d88520a6c246435188520a6c1a844b788520a6c25b8cae8f8f002c3e347c580161f123dcc7790f71119e3bc84668f771de43dd44c78ef2131a35cc7790d711fde23f87f68fe711fc3f944c394ca130a262ca651bc6131254fc47f1c1d2a7623f8e10953715fc2c182ea952f04ec09f82ba952b051c0a482ba950f267c4d18a5c8e4b290c2d984fb0cfe2a1a390c7250e420bc2547ca470d462a3638783809517212449e4a8795ae1822542c185151e0632541cd7f0a363602513c8bd144d2a06525803110bd0b1652582c5006a0a7a53ec27504f60aea53dc55b10dd29e652289cd14eb18544894a6f825e1bb2536c5e11c7d29ae3d082f094d3290c27c875d0ca50b0e14d8429091a164424e878518a50b0616082c314b5298646588b493cb1de471889e5102e1eec35c85290dff1e0c2a08a628dfb1bfc57486fc906f21ac41b886c8d531aa452347c391a6232c2b2400b88521f0c5348c5114ce29840054a6987c6002a533c9df187911fe70488ef1c1510a6601847f180630145338429148d299e07a8a4288ff293c0678c048537299c14d84fd08fd299e5218a4b08fe00f414d496792ce292a532cde7067e3792531ce9b07ad29861d1828894bf04d452cc41307cd295e3c28c3e94ab29142f586890ce9294e0998a2a947f08d44394a3d85d617441e38a4705d6182c1d44a3b846a21b2497c92f148924d65248a4512fa17dc49a83c69243285c4904a3785d6166c2fa84fe946b02ac05282f69467143451648d991b22922518c04f1455282650487ae945f08d443a4a2d918a25aa515c02f087528a656585a284a729341298a278aa617ea512cacd0af5288e11a822f0f2928865088acb10a5287e20a83e690a7291c38688529423291c38685d70c9d283e2008a4e941b1d8c3ae81ef024e290a106c6b1041a1b3246dca470eba236a462c2570f250cfe462833f149523164628a4c941700cc21d49fb836606bc2cf49f583fa04d40f749f3948a19ec2f5843890e319ec17841c790d621c443a81c705e1279e71888171246279671f8e410a5e389c71547158f321eaa169c2d3052d067e632819f18cd11ae65c871519750d6e23587a286af291c3658ad50d990d461ab835106b509961328a5c92eb07f44ba8a4693c7357c6b949e198ca1a5c63349df98ca066463349dd8312200a4edc1b10c11276652285ed127e086433a49d39c3638aa4bec97d148924c6498865692f3291437085f712f1273e632869118cd27266478c96938f291452485eb0cea08542aa49bf948a29242f58705042a19d24dbc50d05d5070e0e185548e2f32e438b8cba8bbf370c2ef8dc48387071c0e187908847108c52249b5842208841dc49af850e0a0415d49a9842207ba4c9c5cf05d50eee632868918cd0ee61dd83b8931b21d40e3886a92ff156c178497d8bee27143708979830219d24b4c70b12d12196524870d10c925d62ec8a428c9b07f452182030c9a291a44ec89d148125ce17582f90dc5227610f80c480ef01dc44e49698e2229724b0cdbb1b99224e038806e8c2b043c08581890c2901de4b0889300ee292c199831d11a625cc199831d11a6115c10181fd124a234c0da8189035e200c4b4897f0c1125ce522850b12d7273440149679a3a094468f4965843e05040f5496194a22554525495980a620824aac33311bf0c6446ec27b04ea1b8a449c893113b245c303489394a2292c199831d0632234c13d82750dc6224c52289cd148e113c273887111ba237c178889c90e321d411a880c9097190426e88708f03026c52d464195a2235a12cc32f063101de5288a4b06660c7418c891711a609ec13a86e30f02042c087825911a61e04528827b04ea1b8c2288457040607f45238a430c8209ec52882750dc6114422b8a4708da07f452188d30f0209e422784e704c2212c4aa89a5149e119403b8a489097294437188dc8c8329344258a4f134a176403d8137125109665228807111e2734285861480f7194c0d6865880ef115c0fe8a43134e268428b8a470406042c0868a41043e07ac09d82bb00de01ec05280770d9a15a432386410e221c2c02b89470df6190c3c882590a61255652886e31482087c0f58137129f264c5818994928f26844d38a5c8f0309e4528827b04ea1b8c22784e708a2224c522888f139a1e044ca8b01149e11945268a4711ae2272449ca510dc6113c22b820303fa237428b8947148e139c46b8892928f29341f482bb027624a249ac55d0df924c656a8608925f2714370492d9c3e24ae7178e3e925307ac493c21f148124964e1880c92471ee435c85290f0611f42a084be9243272c00443b98772296a48fc1fd0b8106f6524889515a206f248ec70f05e1246e387857c92330a1c14086e2922f0c745558318922b325c65649138a16) (ReplayFast.packedGroup 6 0x1f446cd87d71b561f946dd8b1b1b9a1fec5a9892d0d792f0e5208055113923a64748b409393331c550877713912ace05180a1071923c60f78ab28803100447888ef070d2cee522850b1675271e501855d170526fe52489c715a226fa5e0ca4517692ef6632869f18cd2eee43d8576977335fc40f8d80976f33146468694964301ec5908658976b1f845a34aff926e2bfc49c4bb38732389a5d8c387019f033c5234baf8a1619fc3384ad595aa29325c6c67b149a19fc5c68870975719f434084e8975300141784ba7949e122c1f78ba580b60e3a5d1c5530b3d2e8652688d695ab2b5426f4b9f8ec61ac25b3ca4d10f62d9a32bc67b0cad2e762b485170e0115664b28a408a7f156429f4b9b844607c25ccc5d30e1a19ec30c4b978bea172a5cac9c307aa2662202c401080a293c4d28a42809f29041a4804f087602a4219496799ca1d8c671428992ce0a245498c5a85130a246394a9398ca319c6298a9318a12e4e2518b9185b609625c7c94b149a21245c6c54f09bd07660df81d905d52e2e52583ef048e0a6212bc25710052e260cb819314b52e1e2a48490970b297438889e90d992e0e4358af910d92e06469831695c7266c571899096ff1b8c598878e96fb31bc3c28b7b987e178c5218c6f18e2277c62885dc96f31e445bbc33514952dd64ff800896e71df45b8c20d05e10fb61f6840896df00045b6c6e314a1220e52283c70b8d14ae441852a96d7290c33d85d50cb12da62fb89c5126d2a7654e83d096cf1e843de4b658a1e18720e7c1cf0b3d2cde1988a5a966b361c16386a8953b00f452547c98f9232c465145a39662119422c41c98b4607242d047f7966e29423f9cb35149d12f625e87f6898b13143fb44a1898a1fca23cc47909410f8e1f18c7292cf0a2463a47f7953a1fda2afca9d1c4112e62af8dc71bb512c62588967097235a254fc4b11ac9275e2588d628abf157c54f44c39bbe130a0acc4fd02b1108e4eb84228ec71d8c5234b4d8c162d325a5c01516952cf60818b18960b03c407387e9160906f60d481bc83a30744523497582062cf2101c1fd040625d432c4ae183fa080c4ba8652944328845234a0d8ea228324aaca9912a9223e319888e8f6709fc3d9422d94a22384477822d149d0fa600683e888df11b423740cd820e0332410c04d10412b0e1ba8ae092372054306881f12352a161e68ac2944b2a145224a23845e293411a8a251445217e42f8a4a947306a409b873f03d51126128844880fb0f8451c807c80ff0f8403f45e38852178a539c6a714e52d8e11186fd8dfa29225b0c7e90fce0baa5afc8d311960c7251eca3d148d2d761fd83f714b52d6e0dd8a5096b3027452d4b5794a212942284b558b9e1ac25a9cddd09852d464778450969f014c21d4b4d85d60f1c2f886a516812d2e3df88c49693087c52289cd168f14344014b4589fa0a625a1ca4309f2279a5a0c5d10b952cfe4a4893a967b03c44138b18861f23041874b3b8cfe19ca59cc9ef0d912cde228806f16612cd61c4838f019e10043294b33819a0baa598c36f06e20aea574ca4715d21ac2572c4f707a129ce2a58ae482030d2419140cd820203a43528a36819729040658a7301992c6e25e87f2955f2abc58d8a5a965f123424e859113be3142181c3030eaa2932596c8bd149920fe47089c3107d298e70a8a4f0f2e39043dd852914c615043c184c70bc238ea595cdc916532a7c6ec855e964f31940d08c66964b290402a80c8958f169456385a690e319fc438478798ca319c4f0878696471ad435982ea9643086417843039b860c0c6e24b1f97c62f8406ec0dd14812c765278e151c3638c440b87b90a52298c2a0878314da1ae24f5c9eb0d912c6e6bf82d11b01214642888609633182c58bc79d0f552abe6c08d7f059e292a3accd7f155e360223fc75908fd1bfe70e8e3113ca205c70a87b90f2e14a472086b90dfd2c563f38492962701545224ad7948a050456b4b118b1616242cd4b0f8c7223b44c84b0d917a22d20b4ca4302d229c40b347038e062b6c380446d88da291a585c62f138a23b44cc48d58d4e157446a4b09938624da2a3c5810a8e1a9c5724b07825e04cc15d4b05938a2bd61e3899095d32ba4307427d84fa292a036c06d05d92bc65248ca30eee32b4661492d953a24b2513ca2714992bbe523875d0ecd2bb6522867b0bd619d21abca470e1a0d5a292c52514912bae418883305d52b96419855d09212b86170824504da231256ec03105312a866648ca31959220621d82ba8c3b143430e871789f20f42235c46b0e2e0bc22bace371c7219142ba472199721c8465d45db94960a74550878c892b220424a40cf819e176c5214ac387960bb44ad8ac295b32a7470f4ad7883a109a482c9050d612b562a782f095a7145c4354acf8a2e21ba566c8cb10d52b2e1be878e84a3094452547a78f4e293a564c7510aa61682562ca4307ea2b123d3c7a715ae1b6a562c03902c12b0e00182f09583077c3394abf9496293c1278086956f232c43a4ab384461c12558c95f0f49148e52180cf02c903d607983bf0721010e21980430189033e07a80cf149d133e25184ce845305bc11485228d5335ac6c48d570d8d06a63548a48834b319463381a503520bb2555c0d501ae296a532c08905d9279e52185d9134a194a2a1ca5108ca150a491c0330266)) (q (ReplayFast.packedGroup 6 0x1f7c6214167931e262c3a540618aa61d4402e81a30b41017652587510f1231a424d402787b60f541ec8a5102f20ba45248827194e291c3a885531052124c41283dd07be270c525886906320cfc1988327004e160c54d8bf911a6038402e846d13e22824657883680bb291c351875107b20f541ee83df07b6270c57480cf03aa17440e985cf017e0e2c3c08397148a1dac33a81a703f2059a013c8691496291c351817b0e1e1c3457c87890b42068c60682f1053a2054013846d13e220e41c7895b0f49009e40a8005181a0c9c1958ae90c22033c3248911046602fc291816107160174013806105aa2cdc16b841107a60f3a41bc59b0bea24da1cbc6b1019e287c5c48165127a00f44ad859f1796309c4fd880482f70e0462f41799892292452883d907aa0f741ef89c3149621a452387510aa61a8c65381791492292c5238553194e0f74351875114a20f641ea83df07b6270c20a8a450c661dac4df8ca90b8a32ac621817b05ce0b9465b84e301de0e2c1cb8b7e82f7291c3518a51195e11b435880cf07160e4c1ca844f047e2e043718cb5100505e6501890518be1c3c38681791406261c4c7898b16120d9c3a585f5153505e66218cbd19a6330423684470d62033c1c58cc9019e2904386870f14061d441ec83dd07be270c62784e3060e1e3c1be817b02f22c2449c895b150a2a6c4c286a30e96073402186d711a620da664ca450ed617dc49a8cc91271334e1ee83db13860c64195833f197e2e044064cd1860e138a666c3dd07b62e02665c46505b632ba664c95b16e133065258387174e03bc65b84e2997f27ec26e82f1045e1e7a65ec63909262a6c46a4905948e27c44828c9e996f292c019829d0a36282c02b8808996b015c5054caf871e0e4c3d74cab948a1dac319898b0e9615fc54d85f11106142c3fc84dd0aed32a63b58633148e1a8c2a9875113e20e04358870b0e22174454d88d50e962d342878867143228544458c1a994f292452386a30ea20f641ea83dd07be0f6c37a8a59148a18cc3b58a0316d226144768a9b0e95327e50188e1128132565028b829927290463c4c91841a137a645c9fb1225320e523855313e22d9c6134c8188da1ac263fc231184d31f619f8c0898f708c40e64c7986920c5a63bc5ed043624f263ac5ed129624f2639c033053131b662f891d8e1a2472635c033005531a66068c63867e0a6262ec0ef0f1d312607883dd0fba31244c48633148a2cf43d5871510d20f541ec8a470aa61d441ee8c5c98931f740788c4911d61eac38a8b3d07aa0f6452385530ea20f744348c5d87be0f6c50f841d13863172630c1771011317e36683f308da2ec262eca490d46280c49b8c5908da21041c3886f019e1b743d64c598d9a2dc436e886f107627ec4048c5782e62f2a627c033178d312662483d507b21f740788b3d148e154c3a88c43189a29141ee83db1386104c524876b14f226fc26e857711a61f0c18d833f16f21e7c2368799070e0bc40678c4e98ab033c3584c4f8e1e1eb2626ca4918971a8c5234c4991d62914623ca49188b280c5b44c43917a286c2c38a60984b286c2c3874a90cf0bac54d850d184a219a3c0c38b0f0202fe1c380bf071521a6525833310d131065278a5108ba1ebc051838e891f308416f8bad091e1ca461684c098773314647869498731a5435bc6b708f130ce5218039186530de02b8426986b2a9c14b4c33948603bc1ff8160986326945f74c2f94960ffc14b4c2d8eb235aa615ce83140a3a1216fcd9305be364c4158d9485bf293416f8d948f8b308464387c4954332cc5504c298e2629220e6c6c30f1216840d181cc825b18dc0968a44932713e44c94c278d6207343664c25823e046c5258a9d07fe0a72611ca4d104a22f43c84c2198f606a463e4c1f94a2119416d8450983b0ccc18c4c178666305a60dc0e90a1a2fea5faca5117ea113a60cc4ab0a890c7e199831e982f1c6c18c891711a609f42964c1585520a82609cad91c5d1f863ed87e105d5301608b810f1092256c52783ef18092b7619e8adc8db7293c4a486da8917293c127848a826304e40984c118c3e2fba607c6bb08e9302e527824f1815303627e803d1485302e232838e981300f42d04c07849e0a8230ec5850fc218723d3ca4f12921e9a602c465049e0da41c74c03975a1e1452181a5163e2cba600c7b701e605925ffc13b027e138a18fc349063d0966253825895fb21bc57e886c97fb0bac57587aa97f7143c4044bf985d20c5a5f8cbad17e12ede64c8cad176d2fde4eb8d7697eb2ae422a4bf38d561ab41754bf197a60d425f7c99915ee265a5f6c9c511c2265a5f5c51b0a591cb63b1872d03d91dce3df877297d318e42e54be7827a05142714b37864e2cda5f2c0cf15d12f7e6c586991afe36045dc8d5f102a1c845eec4791986335a5edcd7f123636025ecc2b3055e0a7259ac6bf16692f5e2fb894297ab29f440d4b718ef62dc25e8c0ef070d012617b804905f511e64b3847888eb259c23a447b92ce11ea3e6c9670f9910b64b3842c891f259c24744c192ce13025e7ca4f08ca0d8c1c74bcd83ea2942202c40514952f2e36686b10b3e05dc0e64bc991660c62536ce270abe38bc3bc88171c361af470b8a6c8c2f292c16d832b0c2d2f1e026843a978b25945224af588c61e8a496c9cd15e91f5e6af8d790d32) (ReplayFast.packedGroup 6 0x2b941754c6390922502621c6330d561ab428787b117e62cf25d6ca0316112e0659785a702e606b43384b2f82ee06c43384a6d8462247205fc0bf0f022cdc1a2831a930b126c6068c630b4924163b0875b14b920de525820d034e146c00c891a8f0705dc2cf4713906e0baa24aca0d02f5112e2c088d4868f27c451042cf91962e02107c1f9041e07ca15ac46d09aa0e4c1c742a78f3a289a12bc95b05e105f640a82f081eb07e410781ee804f29440138783148e154c52481b9059e292c1ec83d507ba0f7c1ed89c3068e03d4174844b088e138c16d8033154a0a6414e833f06120c9c6048a45165e05f42088a47092a29b20bec5f714062da457f8939130e0e3c4ae8cc081eb009c5288a4b01ea0f743c18a470aa6292416783d907aa0f7c1ed817d07b20f541ee83df07b6270c50f840b0836294452085c10ec607fc0fc89051882310c52d417d948a05f45288a4b068e101c20883ed188e2cba0bec2b5189103d61ee8a51004e1e0c5238553149206e41678a4b07aa0f7c1ed817d05d2138c17c8aa511aa30245228b2f18560f7c1ee83d507b2292c52481b909c63024522803305320c9c19882f9088e291c4e1841101ea0ee41c789f110a628f43ee8cb682fb009c3c18a470aa6292452583d907aa0f741ef83db13860a9c0be8319062e234c07082570e260f6c1ef83d9004e292c5288a4913860f741ea82cf148e154c0be8319062e038412b8331148217043b181f9034e2eb2389c985148912561dc838f072227c42fe80cf092a1c4c3654c6993f6201a624c3dd07b6270c4c288a717010ad652483d907aa0f741ef83db154a1b8c3c982b5062e280c2c085851841311e5258b3714b60a8404b8322868f07fc1a349a983f226a2621cb37068a0c8a615ca031843166c5b44c09989e29024c2c9c714062da44c38b470b35095e20383ed166e2cba0bec3dd07b22944013878302fa1b8c3c989c307b60f7c1ea8a470aa60a9c52488bd04ae22f41ee83d9004e1e0c4e183db07be0f545238553054e292450f8c0284af291460187df0dc600045248a471386209453988cb116a2eec2bb83c704ae20345da898510fe062460482ea84cb096c1324c0985e217341d44c038fbe20944658a03116a200c406886b130a062432085ef161105f61ed83df07ba0f541ec802714a22924525803308760a6414e833102fa0f541ee8a4b00660f7c21d805713860f6c1ec80270f06291c2a982a717971f7c4e18b599196200a0bec31701c22d641ee83db062e03845288027148e154c52482cf14960f641ea83df1386287c0be8a0d03ea07e45d6ca6d120a31025acca45165e29b422e8c4107da1ebc27385f711c22c22597c1f903de084452043ed94a2117423987ae854f29445248a4b0dea0fb452c8419148a17dc55286e30f260a9c52082a1034e280c3b18aff03de31041088b36954b292c019843b055a0a72531c70f0e1a25a440982f08dbf1b7c36e8936922306cc48947b18a1a2a721a3c461068d1e0e1ed802707be07b43b182cf148e154c1ea83d907ba1ec44f286b1154a07fc45b805f01c6292c60f878307b20f6c60f82cf004e291c2a983df03da1d8c1ea83dd0f62279410686b1154a07fc45b805f01c61bb452588bd1482209426f8965144e27ec52289110f020c9c15087df14c6244a3c1ca6d05420cfc1938781122217ec57c861087a71e0c1e942cf804e0f641ea83dd07be0f6c0d482cf148e154c3d8432194960c8459b82a08643027419047b1819e22dc0f680e300be1d8c0aa81ff0f62026614c829d01322d623d8ca4714a211743d88a4901462ba44f8838e859f0f6c1ea83d903522a940138a4713ca292c1ee83df059e22dc0f680e300be07fc53682a1064e2cdc3c0840708162c765228ac591c2311a536c09d14d90c8659b8a5b012e0c82552ca5108ba0e4405187b094db2cdc52d80970635298e20c82c0941311742308a5a93cb11b44f88386859f20941ed83d507b2009c52385530352292c1ee83df183e289c45b81ed01c6017c3b181ff148225945228a4915d21a94353891116c20e2c05f878101362cdc15082c1059e232c29649d9949621a42d08c7b181a0cac14c416182c22b1460447d79842300a16fc2df18561f5a4b3cc2b14d9219e6108bad165d1bfe61586fe907330ac53147d998562c723bccc2b0ef11f1e61589e4858730845d682c28d7b30ac35e472985be1ca214dcc21175a259c14d4539975a308429c473385be1f622b0c2df0ac11a765d68c210d3913be5d68c2109dd13065d682df184213021accbad06b115b65d68c210ad919265d68c21154912765d68c21093912365d6848c86a32eb41a845919842164225bcc21175a12da2a0cc210f8d002e610800b19123282294cc2b0a510f4e6158540879f0b7c6cc42d79842321a16acc211909074e16f8d9a804f009c523840b148a074c26483dd013a0b5c319882710520b5216bc3cf0b0615fc16b8a9a879f009c1ea8a470aa61d441ee809d034d0e5e5258c7d05410b5e2878b3c85ab143c43341d381360f641ea838b149e291c3a88a510aa6033c1ec83d507ba0f7c1ed89c3080e02741f6840b013629141c7863308da119435886ad0d56143c43380f109a6291431988eb0e2a292c14e82a10e4e00f419a85a10e6629e456a84bb13b1069e150833f149621a4604829c82f3)))) (q (q (ReplayFast.packedGroup 6 0x2bc434a8cdb19ae1aec23d847908ea275c6af86c71aee1a646b98d890fa2074c1e785611b56369c3f28dbb1b6e2c6c6e68dc916a62ca456c8e1b1c62205c41c847f0e8e1ca46c08bb90fda137443941a787ba0f7c4e185830afe290430581a7148215fc1ee83df1386263c177850f082a292c1838a4509c61dac2f880511415069e17781a7082a0c1c31c8a4509c61dac2f88051194d20de2a9835f93e20d7a2c6c0a11492059c41b8a451892292410a8027149e0f6c52889d9148e27c441b8a4508de154c0b383dd130a02841ec83df13860b3c45689871312163411181eb03ea11c43b1860b09a61ac42c088f3063217ec1958a4a8b1b29445228a4713e22884237855316321d8c2c681ed153a2b1258cca4713e2154c52288030a1614345b884d3177522b64ec83dd07b60b3c5288a470aa6292410a83d907aa0f7c456822303ea1d8c0bd8a338db21b5c5c148ad87b60f7c5288a4902ce20dc5228a4113b20f741678215004e293c52389f1144211bc2a9898501420f6451987630b1a07b40f788ad07ba0f6c1678a451386263c114861709be142c30a8804915b22b418b80c3158a142c5258a2d14161b8a562c7ef08e2134a54eca450c2a201a238c2f908e11fbe5dd864109ba1fba519c3dd07b60b3c5228a4708de27c42a9898507b2270c54e8a4507b6270c4c786210452185c648850b14652a764568ac509a62a72562cbbb00ee31a45b84a9d8242200a456c8ad0b02161458b8b4c94672cbc33881ad0b3d276641b8a451492028410a8027149e160c2bf860b148e11bc28781a78b06069c54d48379492028410a8a51004e0f641ea83dd07be0f6c50f89c3149e291c2a982ef11c20b3c5018b8314821b7c2e0876302f50bbe47085830afe280c5d685f505de1c4a24ac8e118890bbe28781a789a62c5a050c21514a2009c52783d507ba0f7c1ed89c30142291c2a989f102ce069c17282db05d2292c5248a21018e1564522846f05de143c31a850d153a306c1e88299035e13745bc41a7804e293c52481a7148a27640d38a45014229240138a4f07b62944523821507b20f741ef88370ec612540f64837834e29140b38a49004e293c52389f10aa608541ea83dd13861ac43bd85d105de039c41b8c1a93b323842fb8bac8ab330243718558930b0cfc45e8318892b11bc16782ef05f21f8c238ca330dc511be31785f111d1105e371844e85df134c063850f1631069e4e183db07ba0f541ec8027149e294410a80a102ce0f7c50f88e1148e27c45248a210aa6327c50182cf12922c240d382230daa12520d3c55311b2290417885c1123e1d8c0d38984842f22f42d041a7836605dc4024167804e293c1ed83d907aa0f741ef86f514b22c72050c21514a2009c52783d907aa0f741ed89c301420b6c1748179148e069c2a989f10ea205ec5b386b110d2276402e833f184e05dc18d81b311a620120b0c50f11cd031e2ae8b86814308540138a4f07aa0f741ef83db0142291c2a989f10ea21ac406785d9018e18cc524876b184a078418c833f02c2292a063c027149e2b141ec83d507ba0f7c1ed89c3148a287c5248a0311c205e458483170bea234c4e38b830a1e156c49288030312318a050c215158a009c52783d907ba0f6c228844f08da02845248a471442154c3a886b10ba2085c319876b184a059c18b8319067e0bbc063846f08e2120c4698a490ed618cc06c89c309ce120420b85491005085e05080d9004e293c50383dd07b605e418b831911a6022c06382168a9314342694417882a29241ed89c31096142c59784170ce2200c2f881ad0c42143c2a485a6842f0f641ea83dd07be0f6c4e18a45143e102c5c48a5b11c22c244e38a4106fa17d428782171006015c5124ac587ba0f6c15c8179062d069e0138a4f07b20f541ee83db148e154c4f88751034e05ec35882a9158a276419f831a9927156c4244ac58ea2009c52789f10aa60f741ea88bd13b108560138a4f1956291410a8ac4959713742a785fc8d67161c6494215842a06fc6558a45035229440138a4f07b20f7c1ed86b305d2291c2a989f119b222dc0f682230ec629243528ae90a1e033c6698b1905f204842718acb082d2c6658c8b4c99b306fc2c186ab0c162fcc65ec50f162d1ace2088407042a06a45288027149e0f641ea83dd07be0f6c227847314921acc0f681ff03f2311a359c5830d66134c65e4215995629140138a4f042a2b1266ac50d07a133265a68c438a1a220a10ac027149e291c4f88553195629140d48a5107aa0f741ef83db1386332416d82e910d233541ee8027149e291c5288cab148a154c66482db05d221a44f883d5138618cc3a88c4305320cfc5bc80610bf613743ce85d717e608543074cd5916e07b41118763130a292435286a715d2143c2eb8cd3165e13743de8b790f3a0a643d88b4c99a7262458b83c6842b143410a4cc98822101c52381a907b20f541ee83df07b611442278a410142292435181ed135207fc6234cc1904a212a65ec6b30d6a143c5918b18996f0cfc45e831a91cf1e7447387aa99570f6c0d48559189932a63518a48994f282c5254ca1819e1e3a644c59114ae219a0bcc82502f1321e087811718c51b6e52787a10db532165b38ad495831e742fd46898d121a441784215842a2b024c2c985149531f62878c6183663182572c5090926) (q (ReplayFast.packedGroup 6 0x10741ee89c300b6263c4c4863d12821b7c4f7895310de205c435405b948e29241ea83d9004e290c2a9804114a214841ac81a918be1c2c38887671406016c0db89c710de08ec66688d109ba111c4a386b5070d016e1ea83d907b6009c52183df14a21484523855314920d640d480b118be06e4522841d1482087c066841b07ba143c31e846d13ca1b1402d80f701f2044c24181111162138c17c866f009a0bac2cd865b144a1c5434f891c90e70ba411484d3059e0484443481791a21bea35ac0cf00f518f60d48a4f148e154c35880cf070e11942238985059e0c646488925016627ea307c60f104a2944174804114921ad452045419486291c2a985210a81183e1ea83d9004e290c29085cb0c3e291c2a989c30c1e06a462f80b11492280c2fb8853123a082c4b88b688c1f009c02083db14860f7c2908a470aa6172c307861f03d6088c0bf863d1492280c4be88a711ad18f61ed83df03d607b402f817f01c6009c5218a510a42291c2a983dd07aa0f642e5860f149e187c40b846d09aa27941c784e7019e026c05185b314962cdc31e831a902f0f641ed8c1f07be07ac1118a470aa60f745248a0312fa235c3f684de8d6b0f741ed83170692312231ec8d311ad172e5218a470aa615061ac8a488a3b0cfc60a8cb6836306c42cf41d1948e1d7446d81d105e113f66bf888b1b010efe2f885ca8753290c30f89a516d5085628b8b828083009c52180410a4102c61c7838b08da3152020c3d507b2291c2a983bf035205ec10a8a51004e290c1ee83db138602c4522861f00820cfc46088c3168a0a644f38a490e220c642238387019e056428e853312ee28043b887ed001101060138a430162291430f83d507b2291c2a983bf035205ec5288a4906b22bbc388854105d2010422382db05ca23541c380cf00962ba42d982bb13de137448e82f90f3e1e642bb82eb075225c427e83e48a8329240588a45148e009c5218817004e290c523855314920d6452780b1148a187c1df81a914a20f641ea83db1386104c657846d08ca1ac42e786b51922150227ec8d1119214ca058c3bf0352291c2a98a51004e290c1ec83d507ba0f6c20e80b1067e0a84525898505d2111c5248359019a2bbc46a8ba70a1e146c3f68924816310741ea83d907ba0f7c1ed8a1f0836291c2a983bf035205ec52880271486270c524835915de2904058841d07aa0f641ee83df07b6287c5248a03148e154c1df81a902f6009c5218359042a29444e180cf070e0e2c223831909fa18f445644fd999a15045c1891d0dba214a058cae908da27941c7804b00b603dc07c848311620ba416d84e310e62f1c314821f179a13f405885a09163292450187af18821202429c95b12710efe0138a4310a60efc5238a49102f033440b80e716c9205e50184d311aa3082307ca430c3e291c1ec83d5138610d4307897108da205c1c7460f9486187c52384350ba625c463b860e90a70f6410a83db004e290c523855314920d645278c1f077e0334522841d14a20f541ee89c3148222c417488d50a1e259431486a315de317c3858873067e230446182a110a6207c40687ec90a7280c41c84dd11ae0bc443788d10b7a214a458c3d907b6290c523855306b2293c60f841d07ba270c228831908da0cfc57485d3116218a4479888f178923ce31e88909163150426f88271052264c456c5a10c0d21ce50188390a821374178879f10de08cc429c6dd1271150652184fb0a8216ac4bd8c60877f291c2a98a51004e290c1ec83d507ba0f6c2098415148a29241ac8a4f056a307c57480cf0ba6173c1c583bf0726113c174885311aa0cfc3f6850f0542292c5f54853804e290c20a8a450c3e104c523855307be0f6c1188791171a21e443e88531486291430f8a47086a174c30781df0e3210e44a382230ede07aa429c4df09f6082c2d5897b122120e643f8a7a8d6b20a45b284d2818f1ad406348178bda257449e47ed91a632da337c4fd178e29022a0c66f148508560138a430a4220940138a43149208540d48a470aa60f541ec817b0ece1502337c4fb13b616aa2a0c70f117a15045228a430c3e22f43ef88cb177622d417889770415156650d876b0e9508560138a430a4220940138a431492291c2a98359149e1564522861f0fbe22f41ec83d507ba0f6c4658c1f042a25dc45a458d8ed21dc44a3435986b2291a2acca49117a15061ec83d507ba0f7c1ed89c3143e1074601435993e20bbe2ec8ae8842b154c45e8a43041610d426f846d13ca11440678309168a1472105ca430cfe13ec30441a7948e2d341758a450d4a17445cf85c082df2b7c643416783461692050c345064e0c6a013c027149e0f641ea83dd07be0f6c4e18a51042a02842c682e505b60ba452481a7148e154c4f8885316ce292c0b781670ab2291417784e30dc613b40f682230ec61ac45b8877b019e142c489820b0f1e0df433742ef9496282c019805705320a74404833f103e137a0b7c027149e29442c682e905b60f6c10a80a11492069c5238d57199e32342a083dd10d22efc5f8842905120b5c64d87c9085a1f3c4f88b670aa6214c34d8a4b0eee1d546d08db305ca39c470a83df131622c40b78dd505de261c1ed83d907aa0f741ef86f514b2291462242ef9ad61f742ac8a4518a22d3462d81b716fa2f4c65182d506b232c464b8c89198e) (ReplayFast.packedGroup 6 0x17746ab8ccf187e0e8c14482d719362fc45bd82d5192e2a8466d847b13ae29442538dd50f8a1f2421687cf149639c45248ca315e21ddc5e98cd70fae11e434a8d5f0d761a646bc847503a61f444c78733079e1f946d68b1b1b7637345a98967165237246db8da71b420b6c1958c1f11bd31262c885f28cdf19bc2c847b1984229145218a4711c2293c47588ed13862924225859b16c20f1c2c28c3b14960ffc3d88bd89877232c5da4c3384de180a615c2e705ca30a658386ea9843291460a85f7149130565d68a489813112c5a64c0391a61c6a5cac40507fe2e545f5c8e1149d2fa650188eb16d12f6e3d087a497ab17dc37e4bcd96f60b525e2cd89079d0596077816496e70ee45b94baf948607f40978c328ab318cc2ac4b8d9572330a04cc15501312e1e53e8a0a970b290c52583ff03fa24ac6198a7c96fb027414b4b73941229fa5b5cbe301be2f82260c4c10e522d965f18be1163e35fc6c085b112352d163f487e71699116e52584a708b60cac0dc81bb17aa1b8a53fca4f071e29fc1c449db819e276a59ec0eb149e2cf259ac46d08ca17ea102c3fd08c2081219bc21f03ed081619b82050f4525de52780d501ae25dc26b45418ad6385c2a04b2f88da119463f4b1d8972386a58ccb8705d52c06175812111052b165c28a4691e323c43b186cc95731ddc6524aa591c22fba542c50d0b3529ee58381ec90b7216c3094a79821e045c5454a718bae184a51bc7df124105b65218633025a29140b1816d03ed110e02b844293ff07e40fb49f98a1e248240ccd7f103236024f3cb31183d277623a866f102e1aea4edc76315d124362c08585034d104e3528412870b0e2c55c83848faf2efc61f890d0b2200143eb49d9966219720becd7f1b022ee40be498f9aae2cd4525498b80021baa08ec11d0b41261e5b8816782ce16824bbc0f30f0123ce4ae8a848eb330fc5218a4518a6277c47946a9879e1d64354417f98a605fc6284973861a0bb231eca4307fe18f249fccdb08f524ae525803900b5248e63782d4854b0a9414c4921932a2c044c8490d977e30fc521859110ce0eec34d45158a2a319a484cd87079d0a96152829691e717742c848db949609cc552426b857e09aa458c99715ce266a456c5ef1296175c386861890e7164464c48418c7232f42494821921a24242fd48178b221a523d9c5ef12ba24ea37bc6c717b61ca235ecd611ae5140e52283c70a051ad634a8c0e8d5f361c1e78da68cdf319463381a506161a22307cc990c1d18f64918a428c1f328c5788cad187517a666b84788b97164464c8cac85430a84525453d91c22b7c4ff853c85430a84538829e8a7b268c543853d13f224fa2b6c56d08e915063fd8ad90a6724ac35e452193fe2482280c371166229f462743cb87960f3417644db903e201a241cbaf1489104e2fa8b40882301343d944079042138a1efc5cd0bd22fa21aac3550a010f6e2f7895d12710f562e983f2805700c401542b588da2794228823b81de138a0e1c9ef13d229720e0c70f038506de363872882231f7c50188cb124a277446b408b82e619ca02fc6a50d4e0baa02dca4b06660a62020c31b0aca2de2013c3d907aa0f6c0138a43008229442908a470aa6016c2c1805f01160ba441384d317e6173c08986b101f311b4657408b80be105452283db07ba016c0138a430c5214841ec83d5011629243b580f9041619fc28584da81f306a4523855302f603e448e408b804e290c02083db14a2148402d83dd00be104c0458415148a15fc3148a470aa60f641ea82b514921a8c3b58ae902f6173c28780f914f22dca02fc04100b615fc2c18a47004e290c08881a900be209c51b8a488227291c4f886ae82230f6c0208a5100b6160c5238553004e290c29083d900be0ba441384d308a22fcc2e78c8080bf0f6c1ee804100b6161c02f8a45083a15fc2c1859b148e154c0138a430a420f641ea89c30116292435180cd140628dc5d68c5f0162143c32587ab0dba292c437886b1082234c62c8333063502fe65c8c291975022e523855313e2176466c86b080bf010402d857f0b062924615405b80b610542098a470aa60f6c0138a4307be294429083d907aa270c02f88bd104a1f7c4658a490b96022c0d48c5f036e2eec48e408b949e291430f8a47138607ac15a822315d22a7457680cf0dee137a02fc05b0822101c523855300820f6c0138a4307be294429083d907aa0f7402f82e90382209c5fc83190a82022c5278c41195e11b42308a5b022606a405886b1072a173c3c9897280bf009c521805b082a291430f8a470aa60f6c29083d907aa0f744e185cb00be06a462f8a490e1e03e4438891d1676142c088405f80b60f6c1ee83d507b2009c52183df14a214842e58a4f0822101c523855303d607b415a805f1492290457480cf070e118405f8a4a836f291430f8b3b15b62a72089c1eb00be07b2088cadb0ce103e638587111486187c2a98bbb0f861fb446888c90462251c4f786c50a660f9202dca47004e290c1ed80410c1e291452480cd0aa614841ac841d07b20f5402d85810b0a2d8441288cb14820bac2cd8887124a259438a8189035231b202dc3db07ba0104528860f148a291c0138a4307be292406688731482259410f81ef148e29241ea83d9004e290c2a983db14a214841ac81a918be1c2c0588a03148a))) (q (q (ReplayFast.packedGroup 6 0x39c60d44af895e2f2236fc011169519261b0812b07e2287a103c763040d125e3b08bd4840b125c102441391ca104a237c6a508dd07660d4872c82b3033c0ac40f7819e03da0adc15b03b1112e10c8238885f291c5218a4b090a2e5401e83a5073229442538421148a0eb44e1826f14a229242258a41088a10bc4908a4f070a03bc2718bf5118a1b8a2d7c13311b510be3f387e90b3610ba242ca51094e12122a0cbe507091216521803d148e292c2108a45074a29441d683b10c6a18bc0968a49089629041758b61088a2dbc59e84e3089d11160998c6a885f0bac5a683850d4a033c5cb43cd948a14343b5892e870b0e1452743c585b622e21cbc0d501ae2aac4bb8a09078a29fa1afc95706850b4e16d832f122d0abe71388490a81095612a8792812f2024492805711a6031201eca43007a292c4708a4f07fe23ac47688ef012e270c1578a49148e154c54d875114061a8c46a864902f602c4572870d123a214c36e86ba85670acc1cb42af91d623b454d8840807b294404b803d0e92270c04b803d055e2922094c27b02510ade1af8a46855f15fc0b6850f0e8a26420b6c5f5175900f604b8a471952292404b8a47149600f41998a43131e00e44e182b71162101414b82af02da285450c8bad080a280c4a0825f135a26cc2428445148e154c3a886df0f5a1c2c38889690df6222c169416d9386025c01e8a4b148600e44c78a47055e293c15b88b1080a016c13a827b1322129c52181fd0dc605b2169c8c9061d0abe5258333056e22c42028297140625d4157883918c6207c2848808856f1f8c3ee82af94061c4c0d1c55d121d00f604b803d1899017601b82d2807b291c4e1809714e222c452582af0346211450a8a1900ba2aa43a885531486292c52783ff1492280c5d685ef0bea1b7c4a085af0f12126c12f811b118200f44d68809158a0a5c4d888150a360adc21783cd12c501765218a4b149e0ffc02e8a490dbf1d442a98a431496293c1ff8a03175a23542f785f5128231f412f84dd135a26cc24284450f5a1b7c4b488c910ed211604b89c314e222c415781a313222c3c31d85af8ea2154c5218a4b149e0ffc52485af175a2e34324878904be1eac4618845135a1ac44d98485088916be3a885531492280c5d688d5171a19242f78c7d04be1c541788c270b5a16bc46c89ef0eda2b12538c9c3012e1f74420c7e30c922922157c2af148d19265018b7a855f025c4e182af149111d608d8802866b192423a42af93e21d442a98a03175a327c3518c8711aa17d4420850f132e25d447c87130da62b9448e41a3812e290c5238a4b05660abc150832b066a2b242a987510f120e5c0d1840507fe293c4f88c85171e29c218fc26f06660c7c55a860297b325d424941298252313a5eac8c316712e36501894097031bec460885696f7031c3894b6d94361f7c4c8498f85660abc30382a092272924501876b17a924463b586a30e95149e19a8527196d0e5e157839717b11f1666186b68f632e345db456594960cd414c803309c6261229cc4dd10922f6c178451d9222244c0d785a8856b0b6c21e40618ea2154c2538a4b069209bc65b856500c21e245c083ff1906293a030c05d0ea2154c2538a4b069231ac28e871b0aca01841738c7f1906293c59882b489d327c45b344798a7211e2212c8c90b7908b659884508137291c2a989f11219025e5288a43012e026c48f8a408137290c52584e9148e154c4708a4f07fe23b447784a7012e049c5248a41043e17040f58a0d01ea07fc0d481b90376317c0588a7d0e1a1c3c04d8c4f09c626146208c4701c20364212871b045a112c5b08cbf0a03232c49244e9948e292450184a71496290c04b81271386154c274850107fe2db2280c5531492129c5258a43024e270c52789f11482087c0f58a0d037206ec5748a7d189e138c18c8985065617ec4808c9e89d313a42a98a491406129c5258a43012e049c4e188a511662bdc3d883ff1482087c0f58a0d035206ec280898f02f51ec65218a49089622f42a984a71496049c4e18a4f13e225d4520821f034e07ac50682f9035206e40dd85a50b421ec453e84e3034604041958c8289d3154c5248a03094e292c5218097024e270c3e283ff09d22db6520821f03d628340d481b9037629f42808c4f02f6138c38d88d3131f1b7c43544e99486292c4e180970f8a0ffc253812701ea29242a98a03089613a4520821f0b8207ac50681ff035206e40dd8a7d0a02313c05884e316da026c6208001188e109438987e90f611f165248e711aae333c5f88b7b05aa30fc1d1828905ae32746518cb11392336c23d89d70f8a1f2421687cf094e292c52181271c4e1d547238a4f1c2a17842748dd51482087c64681eb1b66325c0dc81bb15e229f466b8c4f08f2138c16f831906563682274c9f10aa629242538127117a112c520821f03d628340d48ae907021744388870b16c2266c4ba899f1346243427488b492cf16042c282ea91bf048c17547b1917a280c58488cb128220340f289fb046e1374178855b10ed1aee50184dd10dd14ce3fd8532879f21fc3cf409794a2290c5258c2111de238452783ff0f62129c1e78039175e0ccc495829704f609d404e84e30dc6290438d8451116e038404b821114110f3e3d88c3f1842323452388e11c2e293c4778db318a229143aa8e4717e2) (ReplayFast.packedGroup 6 0x13a2060cccf00c20ec42538e471386026c52081a9148e27c45248a210aa6292c0dc81bb14fa290c0608129043e138c50682cf130a1dec5dd82f113f6315c40240c19ad6355c5238c8d187e2fc42f18c510bba0b5464b8af10bd2357c6b98a49194629140d48a4b037206ec53e8a4708de27c451085531496290c73880c105b60cac30b82b50f860a8425788e70a8e2eec26d83c705d62dc43f7850d0b2a0f42060cd57148e30fc6468bf10bba101c6ea811080c30184520409d85ca0b9c53d406180c2026c01e84a7013a29244778d571496270c52389f10aa6030450c8a15018e1d44351848d0a1e2ba41c088b10e161c444cf890b17022a1a060cc3f191a291c1bb8abb1ad62fc42f189c31c8e290c66788b7194605fc10f85dd05aa325c57885e91abe35cc0aa8dd5043e2914738840705b60ad438d845514fa0304179409d9492026c04e8a19142a031c52389f10aa61d4435184e885e70bcc0374155948a0552234cd6b1aae292c48484691afe360434a82cb0cdd13a6508848d0d9a143c38588e705d6149c5b884dd0f42215c4608ac514c62ac2235c50b0c2a171c2f88bfa875735ac6ab8a4b127e275c6bb87d10ac21f9458d85e91abe1a646b983e31b7637345a98ad90ef2386c5948dc91b6e369c4848bc51afe36045dc86c7102a0b2c23589dc813b355c6678c3f17e2178c52184a7116e05fc2ee82d51946087c522821101c601846b58a4b0136270c01e8e471ce2027452188b7043e29144e18155914a22bc4738a4718122f0204ecdd5148e323464b8af10bd2357c6b9840705b60ad4195844f0e36114413a827b075611cc1a280c108c60bcc52d806f07f2027415d8b07052e0552203c7551b6630fc5f885e305aa0e8c1448c9d1962272449f89d700161f242948d6b1aee1f4464b8cad17be074c3f28da109d20f8c6dd8dcd16a61314203855f8d2a2f4c3eb44078eee36cc6b58755181e11a43638da71b6e3724594855f0ef223842fb8a031c3a250c41c847f12961ca2030ca41007a026c521840707622b9c4e1873d0842292c3a187490c3204bc0308a46880f026c50d83b08553101c18c41bf8dc61c8a0adca4b06660aa204dc1bf1486056c0fe8a4b0072270c2538333097a248409686ed03de06ec0dc8a4914fa2904199809b063613940618a52897b07f413e86210fbe0b94173831b160e1bac0fa843b055b030c52042a984de0a8415482ad0646294c615415b82b62902246ca470d560ada234c909178a2ee43638721181d056e0ad81bf9386292452385530ea2031c3518161056e27e20adce711496270c01e84a71486333c524815b06ea0ddc1d88d6b013611a46d98dd5148e27c46468a491aae292c723846f097a0c1446a81bf14fa1bfc5e98a21056a1232234ca450252087c307415b9486292452589c3094e291c4f885530fb2292c5218a490762129c01e8d6b01363754523855313e2333c7388d571386391c4628a4b1486292404d8db31baa291c2a989f1191a333c7388d571386391c23786ff1242239c09683c702b60c145108bd3091a0b6c15a827b04ea29f4371844f03da11441d58763194211a2462ca450252087c50688b715d206a40dc8b5b0bae17443be84e314fa1bfc4c282cf056a238c40647d991aa12f45228129043e283445b8ae903721b8c5ad85d109c629f4000850f130a069c08e89208c1f1b8c45b44bd88de143c49088e7078d12365248777194630fc1d18289193632c4663893f13ae002c3e585291aee1f445df8bf10bc61d547238a431b4213a42b0869b0fca123443382d51932183c2f986950bd22f7c6078d5f07c61b1c35f8dbb178a37346d38b531b6e12f46e48b290abe23842fb8a030fb2266c47d89428dff36cc5248a470eee328c61f83a30512323464d8cb1198e24fc4eb800b0f9614a46bb87d113e22efc5f885e30eaa290c30b850f1b4213a40df856117a628843f2869b091a219c16a8c990c1e17cc34a85e917be303c6af83e30d8e1afc6dd8bc51b9a369c5a98db7097a3724594855f0dfe280c23f88390e531d1c0be8728813722f43ef88cb11ce026c45a46b5948e32343bb86b4872f0e5c527485194062bfa3e7cb73149d0986500826082c318e40b084928f9b04540858ad48dab1b5436940c78afe031a28ac51518c91e3e58381f48d1331943448c668c33129c22283490b5f138c38d442f8bae18621d8ca51054a00f45238a4b04de290c1d283b1075a12142538a4106921c6c2a982e7160e10ba242c2e5118910be2538a49148211141a4871b05ca138c371878f09aa276c0f642a5807a10845218a4b148a12142178af70f9a2944254803d075a0ec41d28a4b148609bc2d787cf0b5e113c173830905ca138c1528b0702ab1e3c0aa81ec8f9f06e437184e311891f361ff840517da293a360ca4d0d8231ea293c58301ce2b92027c8bd0a4d005e143804e8027005c0098b7e8ee706e4009877287bf23b435583de820703c4081885089631f34258442d885a12c2399c7cd0f9d14a621687ce896b14a425a447d8a5211f20e9c1d30e650f8e0e98daa85af0f8c16b428985120b5a23dccdd08f50b5663882d48383070452441d184620742471ccbf1499073636081cc8fe729fc3f948db93ce29422d1c5a314a10f3631d83cc8a431dc4290488b91c62c5a422c827162d210656e8a4a8e5b)) (q (ReplayFast.packedGroup 6 0x300a15cc4a705721c6a1cacc0f0eee291a04cca470d3a026201ec03d041f129c528403d904a00f204cc777181d00f65258a4300e2291c013803d072e294446587df083e049c2a988bd072a06a41078a4f07fe0d8c1d6839907f2114c1c58313013a118422e8098872b290c2e28a4f07fe0d8c5248421097d08fe10f8129149e0ffc1b188b7141a1b8c05882e504ea0e5411f44bf948e0e64492838b14fe200c067846d031229b436543ab843e28e21a9c5e3124504760b18523173d038657d811d06a501c603880e1148a275452483ab104e20a450184bf11da15521d5ca51094e0eaa211c7df150a24b21d5ca4b00e229443168a4501c2275421180271c8e37541748ccf187e0e8c6288c5b148a328c52482890016290c5238c8d0eee326c3e58cb1198e24fc25886b508d229045e984c312aa06e40dd835114fa36cc2ee82b50eaa13a416a87d71b4239c470b8bb707551ad652486e1148a1ad447685488d6b292450184bf948a292425f463d8ab61c02316ca4500e218d431784d288d7129c4aa86ec887b130c45b4401837622da025c04b0801038652884a7149210f462580e1149601c452882e901f2108e412807081f3157c52040e19496292421e842300e2290c52882e9104a009c2358a4f06c60ffc6578461148e03e452085530ea22ba4058871b019e0e541c980e1068a1e0422781f90c7a1302235ca49148a1dac41388290c5a11ac5238b4d0fc61cb44908a19142a1a6652389f10aa61d445b883810bbf2044531455f86921c6a261c34912322fe2194c329068a0c7225ac10b0bbd10f652884a7148601c452580271c8e355c1748ccf187e0e8c6288c5b148a328c5248289001610f452884a700e2292c01382e90846291452484b5104e20a4520871b11a60d24523846f0a1e29245a68b46887b293c70b836307fe291c646843d0eee326c6d087cb196214a466388251baa36cc3aa8a411ce21c6c1a48bf10bba0b5422d83aa898306ec0dc86e314fa1e4a25ac8a9105a20bc45583c7124111a611188b688b7325c578407180e20ec6013803c80e3290c0388a5105bf0184152ca4f07fe292a038c07114a201842b34071804e0a9461f83a318a2316c5228a5100c201c45238c8d17e2177416a8c9715e2294425384b51b4239c45248a470eee328c61f83a30512323464d8cb1198e11ec6ab89d700161f2c2588553149e14bc70b8e471baa1d546d983b10d461d440588bb305be1adc2af43b19c8e328c5248a43199e0ec41d5443d9496293c5e782db072a0e4c32e845a86130b7421e42cd89ba1a3c37d42a58eaa2924013839714a2129c5218a4f14960ffc25a8da106c6291c61f8c8d18a201c45df8bf10bba22f418487c3199e154c11887cd148a1a242c882cd1ce2385c7238db3054a11a2184ca4f06c6292c52383ff13ca03e40778313061231cc27144699aae29243bb8ca3187e0e8c1448c9b1962331c6288c5b17e2177416a8c9715e211ec4eb8ccf0bd2357c34c83e300161f2c3998d790fa2074c3f58dbb1b9a128435f8a450d12292c5218d6b08d21b1c6d38db71b92130c5e98ad909821de43a38b1c8b8b293c1b182db08ca15e41c98a7e8a371dac3198868896b293c1b18cca890b2334500877100110a06140848487af0f045e7439780c22942166cca30d6a2922164cd730d5d044625a83d681c72914403850b0da501c60308a43149e009c01e83630b8a129c102851b03fa292c495827b04ea00e41998baf14fa1b8c5208111052e07c410880e30f9e0e5c16482cd016a01c4176451b948a05e45218061149e009c01e8363148e24ac525877b0b8a0ccc01c82970a3609ec2538a4b182e2ebc27148af8df621ba434c7511849215e02b8886906f1b8c0bf47ef85161baa30ac615148d1f662a9875102f51f0e52386a30aa61d442c38ae90d8205ea3bdca490ed61a8c25747298822139223cc6b7157211e2390cdc90985018601380608c2b154c3a8820c895f29242f5870d095d155630a8a448a9f2b442aa43cf8a9e0f3a37fca450bee25e433a847105e11b4e0da86728d0f1b8c0fe81f68d0b1a8c48e83f28cdf154c3a88ae88c3317cc3d846158c5a0bac286876b0dc1183e38a82f08bdb292c13c88688b2b1a8c48e86d28a3f175c28f44bf8bee24da23ec47d097d05be0b78a7889d3292426dc5f710a112f62f68938895f1554568889488e31a143438a5c880f15442ad857c87f30eb41d2844e86ef2aec228433784de0402179c44515861b8a150ca470d561d4441b417f83fa049c19b411194960fe45be409b94ea2912030c09b00c2291c5248a1514321a8c088415b86a217720aac0b9016901865208a43094e018452583330072270c01e891f148a29240aa81bb0372291c53e892b080a12f40ad88e711de11344cb817f12a9056e0dc81bb14fa291c524891f148a07f41998039097a239c0ad82e509c62c1c44082f903ea3024061831a82b7291c4aa8b5f181211c20aaca431492018448f8a45094e056c0fe8a4b066600f437688b7013a04cc3108b5f11ce05543df8305148e2d345a4415580c2129c521891f148a223c4e18a4b0666056c0fe809d16be22dc1118621153a239c524844f09ce212c4df8b4902aa291a0bfc547078d05563538b4c8183362c1f140619492026c0608a15143201840d48111818e291c4f885530ea2) (ReplayFast.packedGroup 6 0x30fc61e8a9118cd12065248a07090110fe5258c0d087d01ee03d8a4285bf1a9416f46858d8a1b0223cc479148d12de1378684893b127425b419f80221e7209ec13d033d01c608c8070813b2ad404e452781e2149a381c9cd182104b609a812c8027003c00943b184e20ec2152c3f50549068e41481a2879f0f3c526451b8d46146a215c9c30855155e5288557089d153e3818a4887fb29242a7870486eb088c1fe4287850e2562140c3750501031e41480c68ee7003c3b9434d867e0d3240dca4b0656206a4b1c4a3003709e415a40198036006407646618c3e18fa273c4e70cc1257e1288245149a17ec4f88a4680470fbc01145d58baa0f9246fc7a91725075e0eb88de92af093453f491989562462496ca41069201540214919850a31e2487ca4d065e01d417b419d832606741f245db87ea176a0c2ca89030923a6501855b1705239e1be84268103081c0408208918b1b8c4b2489394960fbc6034235846a20121cbca4912d21a8c1cb484d9356283a41fc4a908a115be47689c50add1e9647087a49023139c2274505949e0bb41258504900f232c2bb47ef95a615a23eccdcb16511f3e527824f174d1f3604288928f872f4452740878092021a3d8c76303fa1682096c127025a29143d2c9c517dd1e8e15d85110f390efe35283be8f3b2a5c5a74677948a049c33b4793992e292465989c88f1f07f43c744db93a2136a177ca470eba0bba2d2c553117a16923c0c137186100fe01f8316896f2fc42148c5b1246326425b87b1148d1ab6197810089231ab4248477d94820d245e1447989de11e219acca5066906961a583451711067e15d87a9178d03b66328c67034a290c3c28a45033e03b21fec51701890d6e1fe835a8dc322ec4f546d587ea297a35ac13107ea0f9a29dc2850a762942298c69f0a6117e65d283868a7714ec1b4841d094605041f383ef149506fe10f81be8acb088c2b2453b94a218a4527853b134a0dec55e88ef1482293c52389f10bb217e43ce86b517e60be435b841f149d1b4e3a781128d6f138c63c453b949e269429d8a470d6a1ab452785d90946292c1d88a690c151ad6523874f149e044a29dca4f134a293c52389f10bb217e4525879d10aa184c3a784a307622c840e58a6917e501ee03d853a8d3315843f246858666138c08046779712062a337c74f0bb21962333ca03107118b62e986848227154c089453b949e21243c586db0a751866590878a8337050425583e681db066c176401381da03fc00945c58b1229ca0a2c6ab16a904f60a2813c8acb0df43338426820b04140c7441f9436107a274c9f104a5130650d8b61116911ae33b8b20883f1f7c41f43b187ea1bd209ec13d05750e4e6468c970c32291a1bfc3f91c4d0d563378a468643330c23d42df93e2174436a88e8854b10141ff8beb116108fe477899080c3250456f893c807b083c5288061047e0a9441489c3007a290c2878a4b07fe0a8452742a594860b7a11fc02700c210144e1803d148622c447082a4839b0d542214071821a175c2ca4061847e0ec4528806105d2009c4e1803d00e2292452382a10d4627c43a8855315d21b344128af9104e20a42698a9b14960c84210826f039a23845018c868643124c52386a30ea2154c4f886cd0e161df430a82a10a1e149c49082f1143228543d08699101a1e94464895f15890b26470816e839b073415cc33f063108fe52180711492291c2a989c3007a1d443518061047e22a413e8a4f14a20ba43f18a4b0572103420f836301623104657839308c20dfc22783210326049c0f08168847f08fc52542b38e8a1d244c8423f80c2270c01e8a51076208fc5238a430aa61d44174826f0d660aca11fca470aa6270c01e875114921a8c525846b14a20184527823f06c60b2211fc82715f20ba415c8a0301d2149c11f88ef161225042f7871b11a62494436823712fd08fe50185530ea21a8c058823f123a214c36e84c089871bbc260cc03170511ae4128060876329440388a43149624ac13a827b106e29021a9cbf106a50e5e4268a4880c329444e1803d14920ec40308a4f06c6291c35187510aa60b261cc80b0851b3584164423f8fb2291a01ec20f14960e5c524823f007a294414682e9148e0e941d7841307f2130417c84d2851b29245218071149e0a321cbc23f149629240388a5100c2293c521828d87fe291c2a98a4f06c60e6453f8385148211b4067821f141a2ba211fca51094e08fc5278a49007a29441d88071004e0a343f182b8851b2384523855313e2290c4cb8a410b821d8c64f88f915d108fe521807114a20ec4146823f072e290211fc28d14a20ec452180711492291c52082e9024e292c235855307fe087c200871b116e0ae446981b90fc6200c53e8565024208fa1d5c9ef15890ae6413882914061c4a146c825076108fe10f8a0d0b4211d20b8c28d0fdd03d66c581d2807b292c52380f5149e27c401e8a51047e0ba4521807114920ae421084a70aa6209c4148a41034e05c207ac03d14a208fc17480710572292c52184a706c60fb420f840d024e03d459b831904f609d437183f8847f290c0388a51148e0ae425380610aa629041d5823f149510f60ff87a285730ae45254397894e087c21e42b9807a29441d882e905720ba42538a49104e20a4501871302e305c40918396897f2d7c40143979006))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc0e2886e93a32f9c3f449778fba1eaa3c1c1730f051fbe19982790635071e51881c6890729144e88483086e0bc2043ca4f1496293412782db010d0e5621988d30fdd0cd61ca833485a7129c169410b822a042c46b472b86fa31722aacb1f16d61cac34d436d948a27442aa413182620db220bc41714a11d36351874d12ed28c654188028d531aa44844a2986fa042460a49ff8fbe20d416d8b2d11691b1e4848bc5185a1b1a4e7c333020101fe024807f05ed00ce15d80330f4518fe470863e9363017c524486795a601ba42bc27909460f9a0c5ca45031a215c0c547d789ee26c23e9c5871591169e51485a68fa305a4525475989062b6c59d46df8ec61d3c0f844ad86920b6c191411188fa12b408842dd949e0ffc526824f0f860cac40d82dd010d1a4e52189a507c91a3628b877c8bbb0ba42284185830a109a2d7ca4d004e09442fd4591866630ca035ca4b00720fd4199827900d512665228c510f0a2af224ac29505260e1a201c587042d068610c81e50ce5039e07880e703410eae10889fe861327445da42a98236077a11ac1ff0932100c57a41e394a211444778369131d037e3e887d3185a35da00ec01d148102be36f8494810b32343c9401d803a2fc45e681e708b501c65f885dc808308d43cf401d97e20072012c7510aa627c4038401d938630fc5218bcd010a116c3ac80af18a217742c88a4714922f4c3eb80df0082007422d89cf14920eec00c876b0352078c012852480832a6417c87510ed6319463386930d1a273c1dd81a9145628c402b851b172229342a980c709ba18cc02885f10a1e134c40188d3119223441d5804081bf2f3422d80850eb230fc0578c510bba2f4c3eb8a4903721dac56e80df149508d612889e483d304a42d740af979a116c0428759187e290c5e980af17c2219c5df8a490ed62b740dc8a4b0252037a079c235100615dc174862081bf138c4aa40af948e2f3422d80850eb218cc0d48a490ed621a43bd8c3f148606ec0f481b903c202bc52185b101be03742db82f1000a1edc1768a4b025229f40b48309019e03cc5268ab1149d02be5f18867177e02bc1548a7d14952b962c1857f16992b7631981a910d2291a56bc2db0af12b560cc867888b7333c22d85e895a320945864973963e2dac4b9869a957b316c4914abb94fa30721c9c45b08f502165238c8d0726021252fca1b16c2166c52f4ab9894a1ada558c9f106a9296652583331715008e0118a4a8af72934412857a8e3f24ec58189388e3309c452c421b949e175c10d871f0e322a1c3c5479b8f362ff251bc9cd146d2aa66588cc6953b17ac5cc49778eca1d2a07fc0ff031916ae2a985aa874b0e944bb4a91938a2f5a544c84900c12a164e187df1161095612a8a4494f71d5c53d49758bee2c4c4ba4a838312203253dc629184907e63a881f894f30bc448e855b0e11165e2a3849310d1164e2cb85930bf929de2f7894b11c224ea53aca4500aa291408482558842109a120c24104a929ce0cc8697148529c606387128343124c536419d833a2e2452d81a107c926f64de899f17dd239e31c841289932d0426488e694db270c5b64a5f8c6627144c84a5987de2962529c3ef143d257620283ef13311816525833d007218124a6c3ef083a0f9a3f4c3ef004e0f9a121c24304a9193e2368610828b0514523439188ca1be4127894d07210b2e3f483d084ff0b2c52541df81ce03a43f08b5883b7076c0ef864e827304e413f8a0a8e8b28145fa44bd92ba12f2203c91d09ba101c178449189261d142a588290aba1242510c223043e25f243bc55b10fe21da507c289140f2fc421449f9940624e22acc74f162215620cfc031033d27ae522818b14ee06324cdc8eb0fce266a4f3c3ef138a158a4eec9c30a1e265a22dca47191a116a2b1c3ff080a158c52149db949217c43b5891d07f924c6521861f10e224c2187c88d061d2756111876b03dd272626e8825100d14660dc8c5c810b29246518777187101ce039808500dd0ef628c83bc933b09e40cd48fb84f23072443c46d0f5d1d0652886e306ed1bd6205841b14b507e6523854d151d05364e48a5103f206ec0dc87a914a212940fc873b1492280c3a08a4711b221944e1814d11d623b454d414d8c9205b45848c4512820df452887450e9205343ee8a9a829b04d425283f106d20f9c0dc81bb0dea270c520821f133a23ec0a6823705e2292c0c4812913aa221a0a6c9c30372249440488d3059e015c02184e3088e10ec0c688f3029a0e324eac4e3059d1bd614186f483f329245288a410b0e160c2bf89c903f209e452541f986d20fc409a84a5043e07dc0fc859b0c92066c205841b175a0df462e8a4b025202842718a0916ad27262bf85830b0e29245288a470e8a293c20982eb1496258c22a8a4c89eb0dec271436d85760db462e42f5949217d45cb86c50e09093612684f505e9215652785d9134a2152101c9a5040526fe58386ec936710144a7899d07de2faa4d8c50907a126b629d83b1148526ae00c8a82931f270c4c8497f84de13aa4bbc3a7084d18c6111821f0c6125d61be85f715ad25662ad852b10ed255e0d481ea88ab1f744ba437794a20ddc22a43bd949e0bb41de89568f3b187c3d246ad85b61ab2360cc0d14950e8e0958a1e85870b0c4338a4285332de4128829885af0b5c63282890746) (q (ReplayFast.packedGroup 6 0x6fe5218a4900261cf40df42a1875a08761da8426837f1d445258629148205e42af80c70eda1d942a980cd0a1e26544a789a70e362bbc56288d311d205de321892482630c1c3d140138946004a035c18102e61822009c73d0282292c0358a4d0026006a07fcb610d860bc2009c057002623bc1b983d90aca3052009ca4b04f203fc52183f511961f7c00983b10746270c51888e1162d03fe20f801280d7292c009817904f227c42a9866b04461d4402b845501fe290c09881bf11de0dcc1ec81770aca13c44e1893d15160c2c43f833b0f6e124c03584c9163a0ad435889010ead06fe525801301fe154c3a888e114860fd413c83a313860e041b38a4882630a8454d40ff8da6004e03680131486292c527836907de19ac111875100ae09e43f48251048e092c59d813105d210ec07f8057027103fe2718a4901fe03bc50187b5039a0bb43438417072904c65258a4f002605e413c866b0262073418c88fb037d01b6527836914960fbc03641bf867e2b22098ca4304f219241b487e904a22cec2c1857f1536166c0b68a488027292c527836907de088c3a88057112609e442b89db0d7e270c013855304a2091c59d831705d20b9c009843b02721b8c34384e302622c0c524837d14521d943b68a0310722bbc4fc897111ae0bc424b84248027015c5258369129a09e41f78857004e0c5c17382e904a22cec12582470aa6270c1118751002609e4314866b0ea2160c2bf8a9b14822ccc18383df0b9e04f43118c0d0526110c32d8653063612cc10e897b11a61dd436782b1038d004e52488d514062904599839505f2046c01084e3037e004c056841705d910ee54d813919a1105e06e849a862f0944123824f0aa60c5c469898506320a4c21d86e3082e114464a846d166a21643084b3b904e01a2449ca4f06d2292c1f7817900db09e435f4023949a292c127843f1126008c024806c965b16fc4364b2190e63122378c6ef0de221aa58ec82705d22a6c269811b130a2b220bbc37b04f205dc0b98a410252258c27a84e5149a26145d1498d931a318a581c17716052c5e5248b1383f22a22588c18102e619424ddc8c11589073608d81cc830f29640c340ff832203fa332cc8d102d188e0c08a430c4619924cac9bb13422652587c9c3161d16ae0bb81730b55100e01c8c0d080507360b981cc961b0dc43e14b0382e616a2291c5230f5910fe526824f08ca0bea0e6c1cd087d0ede526824f08ca0bda1d7c3af076e061257dc46d0d992bde28b889c95eb2344464839695e309f44c74ae78eda1d940e149ff949e2cc41c745db8bb6292a4d5c8cb13fd06de34a8c0f1aae292c0db89ab091d060e07480f103052a2e1b483731516293a19bc2db06560cda1a1c34314b92b7623b847314b52b4e5418c8f0f2516ae3a885aa83f307e4523494d86d2253255ac2eb09262e5a004c9c113fa0022558c4a70b852ab60dd8a9491e701c440b8c0f1ad606dc5b2848e8d7f292c5278a4d08ca0cac0434209921e19b40e342079ac21afa07dc0f7040e03ec104453b91e602c2143c53b050e290a549c421111124e634a8817163e1452472c46d06ed132e1fa8856806b292c17684cb0069126616a8499187d00d619980349083093c13d88408e4f056c40b43e398a223920c3c0c107c6061a15fc19f05750a7652582bf0e4d01f6022806300f9020652582bf04960a7203ec08100f9248e3b1874f03d90f9e252836907cd122e06785d9149e119424544bd8a1e2b8a12bc939097a095a2f1c8ef06c605b216ac5e312460b5454980708cdb234c3368ab50635170e10f81ea8a0b170c2824185830a29122f4cc8d148e2f742f48777194a205a08eca4307fe0472487c8cb038d217e526824f08ca243a01ac03510bd22265228055043e0162442c92314ce0d423abca4d13e21e52166c87d08e20b320c1ca9b0eae060a337c66f14850d0e1a18889110a0bc2552c071102d177e2ef891c906720cc5664aa3948e154c4f882ee87130e34551838894cb302c2fc8a64953f32b4190496b8fbe25aa1a8c35112460b54549815a91cb10a462d82d5093230fc0ad4353948630f43c28352885b17cc52987c9150610b2264c8e509910f8e6c683e283a736340e940df953e037a52cca9f1af1275e4eb80de88f7331423d45e9998a17a216bc2d71939002e16b800a85130a2464d4a53851232722f9c28900150b0e16185f28d2b0b0c34a479b858632622f1cbf10bc50d461a885e28d871e6c17545978d46165a2acc6a30ab11aee38686ba8d0b1b0c34242dd85ba292a256c4a709592536138894c93b70d84529424d849a29324bbc27b196912763f08bfc88f31aac4ed439b893a11e20b8caad02e1044e0898a4680d323ac4bb406780d2019c1cd838e8eb31d6452249cf84de273a145c28b14b127264e18aa48ac720c4566453f8692290228cc3710a3109ce08c89c8833f09cc0cf452787de158a092c0e90a4d03ae09280ea867720a429f4235867608d2507c8271115004e09d801283471a9c0d148379aae283a0bfc031094e05fc41b82e512a91ca613c84a30e5110b649f842c953318cc51b4a0f941e002c6468c9b0f921ccc5418a46806300c409f827b178d10a61a88428950729246518777155101e6068807901691c9e125872689df094430840eb821203aa19ac4ef066906fe0df8a40838b) (ReplayFast.packedGroup 6 0x1d44212855301f2015c1b18a41043e10ec0988a49018e280c00982390ea2015c33486630a4a143428586a10e96145c57b859b14f21c2c50c8a150ae2234c54885df0b7a16ec187413188f6079c5ad81b9054229f40a282e909c600c45818a411492280c46c823905e204c42688af6828b292c3d7808908da05140e6447b8ea2004c520821f01f20d8c18080c7140610942a9805708f6270c09d8127027e050c2718a430e960ddc38d80cd1432285423686cd11a6143c4928a310c86298a23dc7230542135422782e705d21b343588395019e02b43b98b030d0a29f423d82f081eb293c473845509220bac3a585090702286450a80f488f7134465b443b900208543be442582f20c065268a4b0563292435180131406236411c82db01f2015c18086a3056221a42a3859702462c544758bfd03b6270c4658a31084a2032180c2b50e360c0413e827504f6234c3718925138606241788237045e10ec1b18c1e8877293c47088e51522250c3d3837d1486049c1fc8427124d109611782f0882f31242f443fd8d8e369a1decc5b110908e65248a0310c905be4b483fc8297015c1be8669144903e6528816f149a03e40638a4881f3129c524816f149a03e452788e711c2270c22a82eb0a122c4a07cc23902de29244e18a4d0aa6292c3a88a03148203e447587dd104e2cec0f287150cce0944178814b07b2071c469871b077a0aca0a5c1891482280c2a98751160616ac10f831f10762b3c04b40f9847205bc5248a4d1406270c3518a4b00261d4402b849301f21c4c17c814b0b06046c284874b1432285420b82e902622bdc469884b10c9105e50189c30d46154c3a8871b0112234c13a88e9124a1b8c2ef886505e208dc0308afb16a10f66137831f069232dc3c14131940621bc35d84dd0bde1c2207cc0f90b062a6c5208b33060e0d240f48a4281f3154c3a880f905ce0b941ec811b0d8204c417543d9948209bc18f8349196e16821dec27906d227421dbca3104fa18844c28782867f234400441e5938625040f28b08852f09f44c2416f94a2292411c8a4b094e05ba10ec91d052d05be18089c305b60cac3a88b5f099e0ad430b827504f628c449286e3067e293c470816f193e2a2445888f911ea087219fca03138611945a8831780c22eb40f2823705e223a42ad8b2d087d0c4639f874313210c0613782df894e0ad211cc23905bb05e452642399492151c0098a4914a2292c15886a310d2048c0ed859b16c2270c03088cb14062bac5d68a310bde08e20edc32b04de12b452041cb83b6072c1784037806e1ddc19042b991d62fca01bc873006d0ac6355863910d1008e52684650045004e39a8012855f0c34157403b94820d2401d89ae852f1954178403b8076031210ec54d0b29004e0098a50809301241de41f984f22bc2014c2751045007e1d08bce8027129c0098751003e29240148a4d0aa6031c22a849305be143c39e89210ffe0e0451941e3804a154c3a881f9070203d62ef85388113307410e40878d3a1f12014ca4b00520ad400f80130e7a238439c8af0806f3294656866508f500b61278465009100a600f801311c21ce4536401f9496088c52780f5149a093c2328a49010e0ad419582db04fa09bc21f8049076e0ac40f183ff14fe1f0c2fc8a65011229f401b802d0052007c14b41e38e7a292c07a8a43010e078a158c2db11de0d8c5d685ef0dde2b7c18e89c311a628c459641e38c52293415a8a4f05b6119413d827504fa1b8c0f140879492293c009808711de0d8c46585e3175a039c57586f0810f286c0438a4b149e0ffc2c380f5149a1194127822300ae1f0c4d582dd06560c4453e83b700520312043c587148618a45248547143603d400989ab149a292c1958a1b149e119453689c316a2237452588ef11da021c28789b2855f0c0417641d1857e06fe526833d00ea0eda0a2c2b5028903d607a812701ea06fc5ff4145828a307418c833f0306134c0e8823118ad061e6af8186843b0ae42d040f59492290418b8553149e004c7238a4b0cd6314c5e9842918b6221416b875100ae05e40948ca31506280c4e18e7101ea0ba416d82e709c6199c598821d149e03bc111871d01d6109c22383990711087610e8d6b10020d241ba8b82843b36843358c5300162f4c2148c5b110a0b5c3e48d570e66375452087770eaa385c5278a4b1b6632341588c970faa32b42b083210fca2fdc58d80c11b76373439d817f0a322d4c581837d055e27e207aca49140605e45278a4b01ea23bc1b184c3175903d65248a030cd6314c5e9842918b6221416b87510aa60c5c0bc8a41149604a45418ca3018e004c723805701ea292c5278223075e197437183f9043a2fd207ac0f51ad6200413785910d662e0c18c86ef067e2eb41ec85a081eb39c43358c5300162f4c2148c5b110a0b5c3e48d570e6637543bb8a4b149e0ffc3aa8e171b6632341588c970faa32b41908bf701ea1f9458d8417049e11940bd87af0dae300c64a44179aae2fdc7138dd514821d5470b8a4b1b6636840608dbb0e7605fc6e6871b16062d4c4698ad911d215ac29943d98236166a1d1ca4f0af20e74605436784a22cea19dc9c309790c5e39e81bf05d2290c52487650eda004c02b80c70c520334501850f132a253c4d386fb0aee21bc4698af6856335fc6c088191772205440e8ae716e1))) (q (q (ReplayFast.packedGroup 6 0x34c06a8b5d14c9093609c88cb13861f7c51885011796015c526833d08ca012c520891f1486087c126883505c20b8c54b81f5008e2922126c36308ca11645028477073a11cc126861f026e0a82126ca4906c6270c3ef8465148218fc605840513660fdc1fd8bef1426285c41f8aab1266177c0d48b9c808f232c5208a030aee0e54023890f01a20294186824d05d904e65268a410272293c525804b123e290c4d284a70c2e2e4416d895504ea2ac422b8143152e2b8418284f90c16270c4cb4139809629045258a4d094e0b6c1bd895502762ac2056c76d04c1012e0258179015901ae52783ff0a09012e0258a43149a04e452782b1015a2f2c52884a700d504163db810505d907460bf8a4d099a074218ac13b02fe293456184cd037e2a5a0fcc36314a101b65338abc8097294409c806d015a286c3148a4d05b60cbc09c8a4f08ca292c127802d037e012c52589c30fbe26cc11f8abe809709f418a81f914fa253c0258b508947202c21d852f1c4d105670d84148927355c4eb44419b9212e221dcad90ff9105656c8e308017002c3e543d38be61f221cbce710f710e2673887ba86eb39c41e94049809229321b3c59b156900360068b8686c3161c4d542cd90f20b321a8c7db0af10c7e56b8a50805b00b4526430f8eda0c3a16cca93148901f6052807c85870b9c42f428786c21c62139c5830a49082621d8a4680530b6401441f78712293a0bbc1770585078e0978518833f043c139417f801a067a092c7e3024905de16a879a815b02b452840cb86c2105426440479482034c02383948013234450c876f001102b65208a4b02fe129c6ab8a4114960c7c6b58bd3085230f41a88a531506323464b853917ee20dc4eb8ca3195a29240f18a430876033419f8a03138639c43bb83330eaa375409c8e17149e05dc03582091b42200c6d98e470ac2234c14387e50e3609ec13a8b1b10560b9c41c817d018236ec6e68b5315b2110470d8b291b9236dc6d389091ae6357c10f87c50dc62a5c0fb80ad0196145c489886f18a61e1c393420986660c7c13c88fb1056082217aca4914060dd2169c55d1665078e0f182d31499078e52684a702ef0b6c19784a300d613ac18c41398272124c0bb8a49117a161c1b388251436154c3a886a311ce031c17a84bf09821d342ca88cd118e2b120bbca4b0272124c0bb839714a105de52480c711ce1a8c47089c308aa143c45882eb02ee268c0928a1903c512fe473854716c1124e5258a51149a2904253806b097d0e5e18f8a40867f09f4303850f050e271a0bbc8e1138622c44d18595141e292450186a31242124c0d1855d0e6e0d7419f88d9072e2bd40bb459591c2267c4dc88b08947234c46583c486f7293416d81bf15750a1e465866c827304e42518a50827329042d5813914a2292c14389ad06f612da09cca51148216ac52485bd00d6280c525833304f204ac470803907ea16543c689c3104a232c09c881f131916f65248a430b56292c20f85948b5729342d58a41050a1ab452845ab9496293452882db00d62f2c47d459594a201ac1998279082213943368307138e270c287880282df2924351816e8af3232c40745658dae1b6443542f58b8a0bd20dac1b50ca1130e023818c8103292c52183ff0102130a29ecb0d149d03ae0dc80ea8a7329246518777153d12fe253832b05b60cdc4e18617097d14ce45e87d2827320145798808809b013409c45258c4e1c5a264c3ef1339130e60082ec897b293c4f886db1092216a259c7a10c2103b64f08bbd01d912a65f185b717c112464248c630bae14f4309447b8c662734490444f8c52269c50a894e88831f1c254877881332d9404c405b84ea016a21dc74f021a04643164425808e15ca02dc03907fe091c02d405d80ba292a1eccd611ae61aa21dbcd57030d03b65d480ec86eb08e41ba835c8727294c042839287472b0c15f436794361d4c4d186e0861f28645ba43018fe21fd449042f5962a2f62158ca4b00720cf41278605154e30ba14bca731159073616d89ce825710541b9812a8303270c64f4173940615744194145824604843a5412b8256132a07aca4f148618a44d285d910aa1862035ca4901ea0c040b980f514962924180806b061e0512035c0f514962924180830f149203d450180130d46236411c80f906c6307c2c1857f0b3629042c383010aa61d440e682e900d60d8c2cd839d08820e240678ab50fba2cec38a825105e229fc1c78405162101ae26a86cd0e221c2c03580eb056101ae4e1859b0aa61d445218629019a2ccc287871505e20f64518806b11920a5a0b9ca4f061d051607a80f906c6292450186a30b0615fc520830100261d4411c88d9028a0ba4223817302520ffc27183070f860d9c54d41738b36290c31480cd1666143c59d871504a20bc40c08173084a01aa0a2ca4901ea280c00986a311b208e44e180f906c6160c2bf859b1482161c18085530ea21c6c4698349076e235c26e82f109a618e406682f50bea290c4a183ff046608dc1d18144884b196c2028bb0861f239c22a8a9a856304a4271429791a2251a0e6c9c31406154c38d844f06ee234c1a4846d192a0edc36686dd0c8221645b88943046608dc0a2c611052e2492098c247016103d6654875100260c042a98a490472280c06388d901ea004c5248a0311b20c0411c8a4b0562) (ReplayFast.packedGroup 6 0x11b450483b9023a10341a0828f05220c621a8c75d0b66142c4fd81670b9e0d444b34281888a1b8c1238280883b111435b4417939a1154664441189ba1a344374067949e0ffc1b1812908161b8c3d780670cb9102e09480eb09c506c659b843c835b06b40d840ad943202b21fbc13509950fc65238bb902fa2dc444a875b0ec21dc427e43d995362c621eaca43149a26944f8820a832b065452242498a1e09ca105ca4d0aa610d410584de811b092404643a7952a0a1a1d1c96706d50a6614c8794871b09ec40d437b917a232c3ef89671169036e46580da869f290c3ae834e80d72c7c035436b89f222421b0c7d705e10d6e13886d48067291409380d700650d3e3158b42815b2344056433f93e2185219ec5ef1406252c4e188e1128509362a68a8c81a70fc409a87a901a609341f389a90de90c565228c5306290cb60b385a70eb616d4082432588de182c361431593be2a92158c9c300c1085e2a98216817f2efc05f82b1082d041652686fb02090c0e2a686ca858b0b1452242ff843e2a5c0f540d3865a07fc1ad40bf882e1e1405f8c3f01a50bf6524855b0e1e153a171ca030bee1dac53c4159824e0562170c21f116d0b1609b8ab0857f04d41f8802707cd04160e18790800b2dac34d800502090ac65f18be1163e16c428a428593ee27f452e424b850a092a035cb6b00d50abe17282e7152e2ac2154ca1b06c10a8e175850f0e290a5e4698349038d0a0e4928a310cbd09fe123836b0fd100fe520877d069200fa126c345049906560ca84c2811f1df40bb808e80a7049c1378053141509b601e84f084d7170c5ff8c7884c30a241e9424d864a0c8a125c14702922ae20fdcc5103f6291208bcc51148a290c61f8071022d09061d083a7071908b656582f0822f205c52b8116842b291462283cd0b3508065b382f083f7290c61e8785154907461ec8da6839b29144e6861f0eb106fe5b28334822f2efc40b83bb0d2a24e408b869a836706cc2d441b59aae123a0cdc50d04e5063e59587d906061bdc3a3417f940e126200bc01714a105de520821f125905660ca821f084904e65d78a7c813f0634213809f085504264208a4a81b7161456840d7843e29d2018c8250061008e50980228063280c01840d5934a1e72069c17717b901b603682d48193391c35c40ab8fbe263a054ce3f098d012e232822c80770ccc53e8322802f129c00b402391761d7c59c40179496012c0118a41043e005c011817f148204ec25b401783ea07ac0dc8a4100aa087c1a4801709c600ec59280ab0201029623284cd06ed008e2538022808f102c0cd4031919621da011c04b1482087c011891f148600c4276814112ca07d40d487631492024c5258a030e5220944e187df121d00c6011804b1482247c10f8a43138600c44e1804b1482247c5218143027604fc052813f0276138c02340a5949e238431f8a4b0f0209f4272403183ea07ac3b18a490352280c066833f012603240188a4a81271c341ea40318372255401884e2808f011c0258a41123e008c5258a49140606a452189c30c4225545e58501033e20940c4890f123a174c3ae83f2808f292c0258a41043e07c45fa891f0046024c0258a41043e07c40fd8745123e188409d89c30046119422e804717961404412890f00ae2b3418683950a2e135c06b80a5015202ac44e824b04fe01bc06d8a9716ba09d415140938e8a188409f813b13860ddc2288b511662079404980c9904a243a049c71b008e234c10a83e8808f080438d8c1d11a613ac53e8b8300ae145c037807d0ae1008e023804b1482087c27684a512ca06ec0498022815f18f417840a79312260449b4093808e012c25281410126290448f8a43134a17644b281bb043e13b41418a4912ea10740fa8763149a280c5258411067a0afc1d18245099a17fc12082c5015e238449b893b11122cfc4c0846a8127012c0238a41094a25940dd821f09da024c011ca4f06d229342328a4b08220cf426c87cf099a008a04ac1af0369024e0238a41149a012c10f84ed094a25940dd88df028229240b981a903ea247c52189c3134a292c20886e3099a17fc000809316660aa4570409391961f7c252862b0c4a26043798aeb101a28c42ae8a3f10d62474273864c808f129c5208047149a07345254047808e293c470804b1482247c5248a43134a04e410f89c313921c0c3c0862b03ea1d8c4e187df1486033447089a50bb2280c5e588cb15d6015c58881c7131a0a5c2b9408d84d60bf417f8a5a808f292c0258a41043e024c0fa8047011a05fc02a8a4d05b62934127833d08ca290421f81bf005a168c51a80a7086615a41a7808f0902025424440939482011c526833d0276074413684ac811b0154526824f067a247c521821f08420c5456181f503a21d8c53a81090ee6187c0c780cf0d0619640ac884d186a179a023ca4d05b6093409c8bcb00ae2934127833d08ca012c520891f1486087c21f81bf005a011c46589c30fbe28c45e58057028604fc31f85a31662024c06d808c808f07d451a85690a2e29243b181391196270c3ef8a311796015c526824f067a11940258a41123e290c10f80cd1406011c4198afd0ac62bac2df86f305f20aa453b83db16621fca049ca051482087c06480c501a6145c43682af0b7d0236053824f08ca290424084870126023c44e8571011a)) (q (ReplayFast.packedGroup 6 0xf4c5698ccf127e10f43aa86990192116c1db89611baa2d4c26284a705d206e40dd8a7d130a32340d48829104e0f1c57c8a4914061c6c3bb85f719462f4c4e285530c22094401e8005140617dc4e288e108de250c47b89dc800b293c25a83ff165636dc0e88c0f0d2a045c5f084a90252049c50680bb166208345b880b110a62c7c002428d9b4229445208a4b149a084c1668db3140e30fc16a8a5307a62b4c667893f087a1d5434c80c908b60edc4b08dd516a6131452482e9094e1c6c46988e9105217dc6b58bd30446087c1f88c8d187e0b5422d8a490eee328c6678223043e06f408b817d181e0a321f8c4171b6e0ed659584b4819329341098a511482290c16688291b4236cc5038c3f05aa294c1e98ad3199e24fc21e87550d3229242538dd50eee17dc6518bd3066e22dc10f8417149e385c58d8d5701910b36417882d114222ac211896a8427290c5208a51149217dc25389c5149a154c525821314060b340d481b9037629f4027898511a60b942718577138e2c1c094883b12ee2cec441883d0aca23c2166ca4d148629045288a49042622f46d08755140e30fc16a8a5307a62b4c667893f087a36cc34c8a031aae37543bb85f71946129c5e98337116e1bf410f855d082e293c70b8b1b019330fc62880711ad6323405f8117076e278c607896107fa2d4c6db8b2b0191084e5218a41149217dc4e28a4d0aa6280c1668dd502e61f7c55b84971876243c43c887d0b361c344a1821312a2241457483f303520aea166ca4d148629045288a490cce36843aa8bbf140e30fc16a8a5307a62b4c667893f087a36cc34c8a030eee17dc65184a717a6271452582cd08da27c45278e1716360aec0dd845b076e32344b08b5301922cac6db81d1181e1a5408b84a90252019c3718b3104ae091c53f42cd949a294452486671b421d545038c3f05aa294c1e98ad3199e24fc21e8db30d32280c2fb84a71ad627142a982530f2208c443e8689095a06a422d83f1076e25845a984c5076a29045288253149a2924333855304621a2425682cd035229342a987911492280c2fb89c50446087c5b181bd10ba2e840e387dd12690b363c8887d140606a41f88c3f05aa116c2fd84871b4229343aa8bbf140e30fc16a8a5307a629445698ccf127e10f46d98699076e25845a984c5191a29243bb8ca3094e35ac5e985530952142c34a8c0f0d7a1abc6db8b2b096a24045748a0d0bee27143b187610eb607d431b89790ce61dc4166448789be247424343b59286238425a8b2b1b6e1abc6ab89e283a335ac0e842bb94a2292450185f7094e271419b88b70dfa087c2ae849914a2129c19b89f1149e11b450185f7138a292c6228943090a0d8c1bb83c1076a0b9c1728a7f03c60aec583825105f225dc59d8502896b293c70b80c8895b36845268755140e30fc16a8a5307a6290c5208a5115a6333c49f843d1b661a645248a030eee17dc65184a717a6271419b88b70dfa0844110821f0aba314420b8071149e385c2e58b1b17ba0edc4b08b5301922cac6db8499149e280c2fb8a511ad6290c4e28ccf188a250c1b183c1191a29fc08b846108ba303c557828c893323ac621859a892f233c2904493949622f45bb84a7186511c66d08a4d165612d40c7cd6b031d10be56a85c68437293c238821b085d123e5268a4f13e2238417884bd0f422a1c4468610891b20843d243bf8b9a0efa064c41509460e5c23e837508ee03242978e2713a50f2623788e10e0e143c44583c683630ffc71b8e390c8a15d41e481b08913284c568896f092d121e10986ca890b27c42b384d4836328240d844299486269421443ed93da0fb214dc75d0bb20a6a214ca4310e2175417844259c7612021cdca470a9a09340d48424866b29340d182a716990a6e42a821c802b0e6c19a8d6105350046008801513b1035e522813b01ad01b6503806d02fd0ef61f184290779119e72084668193390406444819c82131a1c4ce3f071111de71f80c888e7386c3cb446b9ac229621cbce47072d074e0e987ea88d321cc550440b8fc2102a192cb4506490b8e35182e28547166c151404b80962942052c0a514a10d9e591836687db284c1f6435b894a0d6a126c24d148d10fe1a38a46866f1dac2344093894e0cda007c093148d0036007800c8857285c215438d871a292a011c9a70045016e02d8a4a861f2704187443d8962124a219ca4f088a0ffc29e82ba82b30564522442b9396121207fc60b148617643ae89a51496291410f8421152e1e8c27884270d820df432884ff0d3e1a5c07f442591ca2ba207ac37711ca119407a440d837206ec53e82de88171b0c17582f10ab6158a019cac300650fb645f89a30d91021e5df82d500e221cc6568a4b01820edc5b280868773161438b437b904a2fe2012c751149a154c4f8802506c23214572816686c329344f88ac0859713dc28382ca845b293445e819f104a08b452640db8fbe0dec06d8aea86b70dcc1ad42a7949a27c441682a6867f11545a64291949a13744f88b670b26101a147ca470aa6230c4dd40bf991a30fc16a8c97148602fc5234161917a291c2a98ae90b4a059c28f40198032155208eca4d018e291c3a886a30aa6123419f845513e22a3c5b381611536143c1b082ea81d7290c10f81270e4607fc1d5836307fe03ac20581e907da0ddc1a58345034a) (ReplayFast.packedGroup 6 0x29245018005019a129c5208a4d0eaa1d745e989c50aa6368403788e111d601f461e8353002a07046ab80b9055e26141a684eb138e26da05cc7771b66129c6ea8785199e31446468084802b281c5208005149201bc03e835314a60f4c4708e17149a199c6b58db3094e37543aa875d0aa636846678d57002a14a40d4845b07261d9c06f83b713c605f434c818e802b00145268a491482292c037807d1aae281c1a98a5307a630f44708e1711de280c06687771b66129c6ea87550eba187c3c28bd30aa636846678ca315a624fc21e86991636021c62882af0e36114446984d108da271c2bb820b15d2143c6458014810b385c5df8a0714a60f4c0388469127e10f434c8b1b1ad6292c5908bdd076e278c4b08b53096a2cac6db81d1037e1aba03eca4d1496199c50180cd0bee129c3ae89c50aa602640d481b903821d9c471872d0b3615744e3870111a61aec0f481cc80df29345248a411496199c5018005019a1ddc6d984a71baa1d543ae878517a627142a98da1199e281c6228d5700de070404c8c3d06a603045298a4f1c2e0f4c042893f087a1a6458d8ca3010e314410f82af0b86115c09d817506ee26141a6839508c229f403e886680df001430f8d57138a29242fb8a03128631145268a410cce35ac6d984a71baa1d543ae85531b42333c503810106a60f545298e1707a6021449f843d0d322c6c03781a908b61d9c1db89e302fa04c2037c0050eba187c5208a49149a292c3338c45138a17dc501894302020f5470b8dd51b421d546d98a0706a6294c1e98a4f010a333c49f843d0d322c6c61e8d570eee129c3c28bd31946021c628821f055e170c22b81750e360ddc5fa839508c20ecc05c807d002201bc17f41c1949606a40dc81bb0ece29f402781ab91a60a5c4e3850e8133280c06685f70c3e22dc19b821f16c618c4241855d0a1a0a8a043cd6b17ee292c5df8071010e172c4b08bdd16a6278c25a8b2b1b6e1abc04c83fc8203129c3ae8a4d0aa6292c08081a906b21d9c527836307820ffc05882510f3e2cd426e80670399040630f8a4d0aa622dc15d8337043e08c424140c98a1e2d1a060c8c311821d7430f89c5149619841d48725018209f426e867d0d02013c469828510e903062ec8692817f23ac1d1859a802b1d742e98647039e0bc2002ca51094e29345218a4b0192293c1ff80bf148229440028493088a04040d481bb0dc629245988001048e280c2a382fd078e005423689ef13ca0e3c06780c114a2293c1408a4a818303042c289670b3613ca060c42b0a8e00045268825140617dc4e28a4d0aa61c7c389825712a613dc1964015835629045288a4d000a124c05f88250202290c52584450dc600045248547078e005452685530f22292450185f704462d8c51081bd10ba2e8200ac1a914060bf42a982310d1236843aa8db3177e281c6678c3f05aa10b422d8a5315a624fc06f86990192293c12387770bee32340dc81bb0a222cc465183ff1c2e0b1c5e984e3048625cc38f8695181e11ac0608961094200546288a4f125a283429d4015949e292c1638bbf048625cc00a86af1b6e1c8425a84410e8e06d20d5ca4114a200140808a43149603241408a4e8203290c08088b682631abc0984101841a02fc5268a431496032452783ff148229440028493088a27142a98223043e29242fb8a030a8e2d8c080846d13de27a41098251043624dc2718b508203290452485f714062d8c2ad80bf0856151c10f8223149a20945288005092627142a98791046221e443e885d038229345208a490bee02fc4128a51000a124c129803d04420844111820d0192290c5258445138a2944527836314960ffc137834909c604045fa8c41064e0cc41d9839d15ba0b0415e834100ae06aa0e0cbe9126e07041e384890dfd086e2368a4f090a0d8c1ce838e8427156c2158a4d104a27143cf887b10f21bfc31a862f0b362d845fe420d817e29345218a4b0192293c1ff8a4114a20014249837103c603bc45b837d149a20944e285531496088c10f8a491406151c2158b630ab6084c23689ef13d2279412081f704a22fa4429879f078e0832109ca4906fa280c5b1855b138a094c1c283a104ae2fa41e38a20841b21e437f41c1844629342a982310b0a16042cd85f712ce0f1c02f83bf14420704178418f8d5e2c6c098c9611b6e2d4c1da40c9817e29345208a51000a124c2a988e113e20a9c52485f708de259c41285470856308c19a887910fa289c1e38b05091a1e944de8a1311ee241410d816709bd02fe5268a4114a200142498a4b058e281c61f82d514a6290c5e989c50aa636846678dd5094e09bc1a48db31492328c2168ad3083a31e41bd8755140617dc3bb893f060e06e409782af066e07b46288c8d0dfa01c408b855d017e303c06f846b0d3203044b08b53098a03241b08b4d1602220c08d87b0819312d45958db70d5e355c10340bb88e204540c7400594a22efc5038c3f05aa294c1e98a4317a629044e28a4d0aa636846678a4b094e29246518ad30bee1ddc49f843d04260ba41668dd50e3636cc4698755140623a434c80c9035206ec22d83b7191a25845a984c5051a001423689f1149e12d41ff8b2b1b6e07446078695022e12a40948a0d00ce1b8c5988257026100161468da114a229045258a4d1486084c1668db3177e281c61f82d514a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d844f380aa8173292c0028a4914a2293c12783ff0157293c2fb89c5140631141eb89428123232c184408f8a8e2d1423788e10bee27145288a031796129c4a1850b0a1a2ff44a4884911ee23f4480891d0a9a04b4043cae903b21b2a042c58506d501b652785d9134a270c3ae82ef0f161534424809516222022031c9c3149e0b244708be317c212a434d85b90b7616c4248405380ba2992008ca5114822924501800514960cac20682db094e0b7c0498019063a09f44698925138625fc5188053094e280c45b821f148a17dc2868b630ab615742cd8c45152221240088a4e80a7290c0298a4f08ca2d44008831680a7238433082c50c7d004623284a705b6292c18f87410766004200ec1e511ad006613d8318800b006400285850b02166c00e89c30fbe22cc5714005803229344128005148a290410f801d00461d7445e855306d62b1c0b38a49019a280c2a3859b00822d8438a866705e217bc0298055072a16e42dd8063142e04144dc89511285018e41288bd14c1014e5b08825179614044e18ab70676250c02b839510fa285c2dc8264803b2944253801c807f29342a989f1054e069a00eca51000a29145218a4d149600744708a4f007e014c520821f080201b40dc86e30a22291402a821f1486049c271817700c501b65218005148a049c494405394961114520403f949a001400c801d11d623b44b38a49148a05cc5e58a410b36087c08d8a0d042d00765288005148a290c0938a4d003222f42a98a4b007e09bc0298a41043e01542e18401125a283452481a903721b8c271800100c6293c4f8824d003a0e0415b843f121a22a445587110e1603840b3848f13822642031ca43148a2cc412182470f6e09b2022c75503a500fe5288005148a290c0938019149a154c52589c30fbe290410f81290b8610045068a490dc606a4000803f13e20adc00e890d01c222ac055403f85ca22f42a98a4b149e0ffc5988247002205ec058839f00c2256c48e8a31114e059a00eca4d117a154c4f885fd046224340b04019800a29145268553149600743ae801914a22924253826f148200fc6198c79017209ac172844d088e06e404787a306b2024414a8495052603f42fc80f6803300743ae8a4d0eaa37545df8a07000a314c0368a5307a629146d08ccf14a2129c0608c3d00e229045e98db314921ddc06680df008a238470b8ca315a624fc21e86991636018c0d4845b001e32341db89610031018e5268da1000a29146298755003a1d740608c3d14921ddc0668a51094e290452580df008a23ac4708db3043e2f4c4e18dd500da154c66782af0e362fd45a888d3192a11b46468ae9138e23a428b89930b36143c4018d5700ae0484042856909360374076404594a229046d98bd3177e01c42538dd5140e01b452983d3199e328c569893f087a1a6402281a908b6003c0898c8d076e385c4b08b1b003101165288a4b148236cc503806d14a60f4c5698ccf127e10f434c8ca3043e2f4c25389c31baa2ac415781f1028604fc38d8bf511a60d141a58c951aae271c474851713ba143c4d288031c2e015c58d8569010e018c59380ed141201143fb401996a612d45958db703a2303c34a8019102d037e5518a4e8183294425389c3003a1d740028a45149a154c5258127148204a44d485c1156229241ac815702ba06a40dc86e31406293c0f484e3048e00441b788d3068a0d2c1c2817b070e2e0c1cf86dd14120f0c4fc40bf938606aa00ec005148a292c521801d14a2129c52080b984de049c55881b908390076667800518a630fc038806d140e294c5228a4313be11a449f8127149a1d546ea83d30aa63684525843d1386292452887771406129c520821f156204a45068db3194606a40dc801d0dc6323434c831503d20edc0008c0f11a625840e889c717062d4c2628db7165612d447089f1034e28441c087e30dae1b744928a31128608dc53c400594a2129c002406f949e2fa450189c50aa6292c29387ab152209441e0821b0a81010606688bd12ce0dac599401580822932002ca4d002a209445e80050eba271403781a91492003c0668a030a8e0bf405f80b880df293400a88bd000a29240668547017e03342a38b6101aa293c45e8a510eba187c4e2855314962fbc571852711660dac4488b3317fa191c5f4806e817303345b088bd0eba154c57188b306d6059c3078b3280d303342a38b61149e209445e8a510eba187c4e28553149600c430e835105462ccc2cd82f117d201a429385d300df094410d8ae8802b29445208005138a293452584a71492033400a82e91052134c38d88d30692032200aca4914061ddc5208a4b1b66129c6ea8a4d0eaa00143ae861f17a6154c6d08ccf177e281c00a82c7092609bc63c82e505ce01bc61e835307aa385c05c81a908b60e4c3b38ca3085a323406f86991aae2c6c0c3896116a612d45958db70d5e081c607869503f612a420840b9800a1e145208a49002a129c525826f18f20b94173806f06a6281c5298c3d055e3144038846907a6333c49f84b10eba187c526849307aa385c16387771b6637543aa8da11aae328c4eb85cb0d322f7458d818712c22d4c25a8b2b1b6e1abc1038c0f0cc901be5268493094e1d7430f89c50aa6292c2228b070dc60d640f681eb15620cdc527815702ba288421b8b310083137c26e8040802b) (ReplayFast.packedGroup 6 0x292c4e28633000e0cac16d82b5122e1c6c13e88d3003e00244bf8925146214340128a491406244450a85df0d41009615c8310800f00144e284a70ea229342a98a490ed61a8c2fb8a03018e00944158af9104e00a42c18749003e08a4572859b06ce09f45858a4f130a101400389430bc61c141e086c500dd00a652584a7149a20ac38d88d3061e280c2fb86a30ed6154c31987511222285401486330ea22444526882715f220ac0638a030aa6292c13e8983130a2b240b3811f09a60d9c5a683df019e293c1718b6915220d8c1e082330c9e07da014ca410abe00b449285df0e0900960028a4d1492271401285830e92007c4e280050c66031c2cd8999080a280c2fb86a30aa61d4452580090fba001c4a183c906ce097c52780cf03f20f041c581f704a211b40328b34804b00145268a49018e17dc3b585530c662714253875114962904014802d00e609bc2498c79004a2b2417382e5149e1b0401e8a970f460c1c0dc80590306046c52182a5085e059201ec0050c661d444888a151432031c01e4073800a1d44526855314922904014802d0c66244450a8a19018e280c2fb86a30ed627145258839007a014c396850d033633542ef867914861b040cc82a5024e148a037c4ef01610196366870b051d01662cd806f05d5014e00280c714061a8c2a984a70ea2292c2cd88b11612250c2028849149e0d8c1e080b104a22cec1b38b3305d617345218307052e07a201eca030bee1dac31989c50cea0f342cd88b11286098c10c884b119205ba016c16709261472014ca4d148218cc3a8891114321a8c3b58553138a00a401680c71406129c52587dd0fc6143c599830707be290c17184d103d100b63a889c50c6629342a9876b0d46244450c80291306280c2fb892f0cea250c3fc844a805317dc58181670cf21a3c345828e80232384008401f8b0615fc2cd82b2802329344f88c7509bd001e2b7850e800b270c520801114a2292450180051496007c003883111d61f9c49b85ef0126280c487400794a200145258a41012600445288005000e293c2328a490a8e00a452186f30eba2ccc27c8a4b049e00b447787f3019a2d844b38041003e280c1ed8a4f08ca292c12782db06560bdc1f0890f11361682016c0111492151c0148a43019a2d8459989670de613e41e8875d003e29440028a4114962b8c3688093005900ce0dd81ea805b285c5098a030a02232c0f28509128208dc178854d039216a444c85ad12b100a652880051496290404980051496001c527824f00222944232802911de29fc1ff853d1492151c2cd82f9099a116405186f9019e23b45b080b9148a049c11a801f1482087c5018bcb0a02142402b812307b600b450e8a13142e25b441f84010bbe06a4019837d031a053c5228a4b084e063406c803d033a027c19c8431010601fa016ca4f14960ffc232824f01b60cac016805305f500ce42980ae805300145258007149e093c0088a5108ca0ffc05c801f148229242a38093148a049c527821f14062f2c3ef88cb03ca2eb42808a310e260ac41be81d705f208dc0ca899105e228741858401079627fa00fc007149e290405c8a45043e00445288a490a8e280c0028029148603345b0805901e2000441888eb0f562b8c50e803300aa035c1ca801f027e1b8c052403394062f2c28088cb100e06245178843006501660088a490a8e00145208a510172001c0148a43019a2d843ae8a4f06c61194525824f148a087c3798b3305f213e41dc87f300ae0e741d08399084e04ec2668458803f035c522842100aa293c1b184651496093c10f805904aa15cc0f7801f074201941fd80fb03ed00ce22184490456144a014ca4f06c61194525824f148a087c09383ff006629fc00f8bcb073230da003c9c3002229242a38029148603345b0834f15d62ccc08188e10f561d741f685d9134a290405c8a45043e280c002899b0c7e1e0450e8a17000e290c2a3834f166600043ae8a45043e2944039805501ae0a841d28557147206ec12680fe80e7151c52180cd16c20d3c5758a0311960cf40e3400794ee250457f894512060d9447e837d010e27ac03982f1123a0a6c2a6855b0dca15f4003852a810f290c2a3834f140603345758b6114ee243a039ca43012a2c4427d85308053290452880051496024c0144033948a01545258445024e08d410f82f301ae00cc16c8159075e09542b982e1099a01cc17683a10326065c24f808c805302e4522812711c200445288a490a8e280c5e589c30fbe232c2808a31010e270c00887df119628c4524833d11c2151c5018029020e03c420540298172291409380111796015c520821f05420e944e187df119628c42808a4911c2151c5018005018228745098a170aae177c0d4802903ae250c6498700805302e40088a51000a2904522821f024e2f2c02b83a5054229240608a1d0aae292c1d7854708260bac17c80290dc5021e0c0816d0592318c48e854d01ba048c5fe88fd1202129c04340dd97de0c0447c88f5143a021a060c9c300221f7c4658a31179629244708a510a8e280c002892105b6048c0eb845905d6017c4a1846d0ba22524424891d060502e6524801114a2151c5208005149602e42cd8093012102e6524801114a2151c0028a4b0172004452480d5149629440028a411486024c04740b9949e093c05c8a43019a)) (q (ReplayFast.packedGroup 6 0x291c3ae8a4d000612942a98009117a1f7c1ea8501149200c4034802511c500265038c8d04c20a240bf8793148e314400a8c3d00e229145218785164200dc21e8a4d17a61d546d08dd51b661a645248ca314061ddc55181cd107207ec70b80090ad61f1458d8ccf076e303c4b081d116a636dc21d8b2b082a292c0018a4d14862a8c70b8a470eee30f43aa8da1191a2efc1c4811106ea02a471d847308fe1d1c6ab88f2804b06a40074015800604d452583f5149a290452289c5094a291c2a982791492280c00a8af9104e20ac4148985059e23a402889c5149a154c012846f067a2d3428782f10a12200a028ca4f001201541b483e70fd2094430882bb110e1b8c1d682f90e2500565248a4b000609e409a8a45094a29045268a47002a22f40478bcb02f2293c4bb805506d21fa437182bb04a500565248a03000629345208a45138a129452385531072017400480150eba01f40668099188a2a440e08100802b37545268755000612945208a4b04f236cc6d08c8d02fe328c48a8a0705121e4c5238a490eee0c845e981170f8a0edc4b08b53187e291402e8a4f06d204d43f482511676098421e86991c2e2c6c02a8a03107202842fb89c5199e26a460781d11b6e2cac20a84a3002a11b415d89ef0dc60be4505897700a2385c5278d6b18a2291452687551b42000c5258bbf0a5e01ac1c4811106ea02a471d847308fe1d1c0da83bb036d01464fc80a70e26068402886730aba1dc413385c910dd00560018a4d06d204d45258279094a1fa41288c51148a29043aa8a470aa636846468bbf04a61e546ab8cb710f60d2c34481b111e60e243a3811108fe0dd42398424801329142fb89c50c6600241e6876b12f2005421c405d9406292c0018279149a2904523855313e2136c237833d06e602fc1fb804f0b5d0156001827f1495014e45e8084800b36840e88db7000900a6523864b0f6600a2024ca47149e23843ef806c808f293c4708a470bb20bbc42a878b0a9a211a01ec00306f21294525804d118900a648e82f1004315343d6401f877a0b5a009ca4b000609e41f580468007000c52340059b4202ea001ca4b000a000c5288a490a361a8c2a38a45003e033453d8a4100262f2c0498028803f294400f8a4b148600f40ed401f949a292c521803d000a000c00f8a490fbe286c2c3826f14822b4446987510aa6100c28d8a45024e293c1ff8177164a0084040403d803e293c52583ff000a000c52487df0a3629145288bcb0a020aa40bc80f9149a0d8c1278465065601740244029800a18a40018a1b16c2253c4d0844f0b0e1d4452685530a6622f441285a515a213e446988cd118e297c0828a450b722c9200fc0291482007c5288093149500a60148a4511c200140018a1b0ea22f2c4e187df11962a140738013161e28c45758a490d46165c19e85e510c2241c485821c805300140018a1b1531007e00282dd0007000c5284015949e2934063859b14061a8c2a9875114962c244a18363078208641338a7909ba08cc59d8367019e07dc23680650c21001e3c181ad0ce5000e00287511496129c0038a4500060cac16d82b50032245c38d827d04ea1b8c46989c31462200c492805701f2004c52486a3140602b4520821f06960d1411c88d90c860bc451d82371026157400a8145142a0ddc1fc816f08be118c1be89330cee03d200aca0305b6129c3a8859b12860df41fc818501e9000e0038a45094e00143a88a4b149a154c52486a31482005413783490926015463c8bf905ea0b9c17280030b06060c564816714860a4426e84df0f3e11b412884328007291454b8a4d09260d2400280c70aa601cc527801f149609bc0028751000605dc59285b70b3e1b0427d8080803f293424985531496137426f879f08da09442198a4316661e640414015949600145268a491482280c3518553000e29142538751138602b400a882b0e36234c5c188e90a2e007c17c85830fc6049401e8925100609d402b80f90026051408d87410ae208e450a85a908da16ec17885df0b7208dc4098342803f292c253882b0e36234c47489c3018e280c269859b00ce0f7c2fa8283128500564e18007148a00145268a491482087c50186a3094e199c00f80e905f21f8c092806f149e00a417382e509c62a5c59886e3002a014c46980bf00fe200a029ca4d11862304002863b015a270c50186a300a61c341ae82f50472145c02b87650e7a025c401825d047a2174573835e80a72934333812500de293c05689c314061a8c17884dd10de145c062809700ae177c511881304e62b9c521872b0e090056527858314061a8c5268553094e1d4452581830f12290c0758b2f054a03bc0fb83db002900a62c180e91386280c35185530ea2292c38d803d11a602fc03f897e803f270c0028a4d149229042a98007148a1d44033801f00a62c0c014880880a700140038a45149a292452080670cce270c06380530bde17d415182f08107199c178407f802608e2037ca4d13e20cf41004067818e166c4e184a7149601bc28781b903ce078406688e70c7213cc0b68a43149e033c0f480670fa2118422e81a480e7239c1b082ea80df031c50186a30aa6129c52587dd0a1e29c459988e701d6293a01eca4b01120b3c23a401d859e2d4400e402d96062014014c1af0365009652689f10965001e25380050ea2) (ReplayFast.packedGroup 6 0x1d6406685f714061374025804900a20ba44318829104e2d7c5b1836d016607c2028c017148a290c30f89cd0036293452480cd14061d6426e804b0092234446485f7001220e443782f10aba0a8c3968813045e070c3de404d94062734401852d1476143411b855d0b362a42025c7e30a1e134c2ae886e8093200c2a4884a8037294400b8a45139a290c30f832f05b6185c5af88030a1a29240668a03038e2bac2698a4b05b60cbc00d80190c7e293c161804a808f067c1998c1d06360ba44698bba808b234c46587ee808320944f88921149a137444f84df0af61544535403f894a0e9a01ec825143629143b586a3109e16242c5861b12fa03342ac82e316662d8438a4013948a04bc0094037948a273404d8adb01c500ce03a83e9016e02d2018ca450c3e19ec5768203173500b64658cc0805718dc4c583c680531114614402788021e3a012c7690c3e003c21a86e70dd226844574021940606a4371854f00020b4a00eca430ba6195a00ac6e3155a00aa009c1e301de0df40b586830ce9001e4ea80068023005c52281fd026a15144ea81bc80170454086856b002e29141dd8bf718a2002c667852913ae172c5ee89e3030e011458d87fb072e11f41ba847718262d4c6d98960801329143b48534800f06f40f64005802e29145208a490e1e156c17e840f12ad000e00184ab14a2001452581db000e292c0018011002605043ef8a49000a12ec0048a4b000609e400388cb1496000c00880130282270c3ef88031462292452380050976276c07c801d035206ec0dc8a41009a133400a800306d2292c12783ef11c2310406940158042004c5238a4100290086001836914960fbc52382b103ca30141c8891d05e2033c010400984f2291c52580031486122c3ae88cb138628c42a389db003a06a401289710012166a012c00306d2292c1f78061161200a460281cb11fe302a00ec00305b6150a009ca49148e001c00880050976291404885471496093c00183ef0b362a44055890308de1272008c0051496076c0038a49002200145238a4b0006122c00e800306e623bc5238547149e26944e180cd00260604004804911fa127200ec005148e292c001801109161d740038a490a8e293c00e8141026e04d40a48147148a1a4c1a784cd09b60c941cd8870803b293c0038a49148e00443ae8003019a29044d288cb0fbe270c5188047083e23842a3801d149e001c5248a470022033452089a511961f7c4e18a31008e2f2c02b833d11c2151c50181c7081620d4443830916920a8200ec4db03022eb45448a4511fa0df4126821f17fa062c0d481f302a60d3a008ca471492001c5278a430022004e001837309b629145e580f9007a2902008c0071196000c52181351496270c5208011148a1f7c4018057009a087c5248a4f000a004c13b83dd0dc606142ab837d05422142009c0071196000c521813514960fd44e18a41002229143ef880d1462293c52488e1143e2a24185821f100621440a581910c1a2c4c0028013148629040088a45148e005610f8a0c802709342ed81a902a207b2008c007148e29240478a4e8013077c0918a68800f00140018963149500165288a41148e29342a98003149612940038141043e29245018005129a124c4ba8a4f13e22a8c52183b106b6238401e8b3f0ea205343518986800b29245208007000612945238a4d0aa600143ae89c3001222f441288cb00621f7c40688e30412003c0d489648013000c0038141094a292c5268a49000a2a8c52783691386280c523827901961fa406682511676002407c80c7049229c2004ca49000a291c0038a4d1546293c52580cd00060504252827900aa0da43f48a411406087c2a98ab1006613b40d486e3027a2bbc17c829309a602fc30040059492001c5208a47148600145268031119620940018a4b009a087c0a084a50fbe270c0bc8a3112ca1004276806f0dc6136402a8a4e800b001c00184a5148e290410f8a0d149609e40508a43138604ac02683f51492280c0a08a4d0aa600141b4805507ce004c371841b0e4625941d581ff029a282437a80090bba114c00e811d04762aca002ca49149a292c5e98755177e281c64682610512291c5418777194630fc16a8915064210f46d08db30d32001c52180030256389c6ea89df149e385403185e109b62c6c34a8d5718a61fec3e2856d076e00144b089d316a638ec609848108ce0dd4088400982ce1fb40164007948a0044521861f148e1d745268a410012124c525800304e212941a4837b07aa293c00380531492151c066804116c200045f48059155a0a1a003c00314861d74522861f149a124c2528a4b04e20d241bd83d5149e0da44e2855304961fa412882530f3e0f3c4f4887910f621c452485f7000e19d426e858d086900460048a4b00060d6c5208445026a29342498271148a1294523855306920dec5248a030bee00542a3802517d2291c2a383c70a3629342a989f1007e004448682ca804b293c15f805504a2094c37189ef13d20cdc10986fc802b293400184a5149609c41a4837b088a04d41fa84931232180c20e82e705ca13d40dc86b508120eac20c8027166e13a41298a4f09aa03bc5594011938a29342a98010801300545218a4d148a271400184a5148e292c13c8009104e20ac41482cf149203340648b328013291400a8a430c3e))) (q (q (ReplayFast.packedGroup 6 0xba4525800b13e2293c006804705c5002e0fe8a4b149a00e42a984dd002e29143b58633139a1ef4128800b0d46005c522847b0f421cc45b8400b949e0ffc5c2800b125500361ff803903fa04e4005c01314f900265258a510002001c00b8a49148a27343b5863301360b6c52684dd05d201142bb40079496005c52289cd0c420004319800700122934524876b013602b43518333003223ec60e827516be154c0078751018e08543a0846d06aa2dc43668bbb182e07542ef8a150efd00265258017148a00043198621065e2d7c004800503fa29445208a49006e02b435188b90072255400c84cf0e4602f40198751016a236c1f08a4f08f60e0450a85df182d002645c8a5104b2000400281fd025e079c525832f007229f452083e900ea0552003c001002e291428d8a488003294400281fd002e29140008637111e07d40dc81bb000e138c0048017148a18dc4e687df062628ac02b8b588013292c1998a7d001a002a003ca4b14a2005c5228001111e06ec0dc800503fa18dc0fa8a490076255452080c3001a151c0154001802e29245288a45000a07f400082e905b60b9c172878f137e2c1c37581b9000e00245258a4f000a00bc1118a4d14a2005c1998a7d12ee00341ff8553008e004452289cd0ce2293404d880909ba101c178826904b60a6411381c51402070a004c2f914a206e40d48a4d002e291422a89f1147a15742a58a4b044629345288005002e0ccc53e8977001a011c00480118fbe002e156831a801329144e68671149a026c40484dd09be2dc4203826904b621bc15582250a6d000600086211492294400281fd002e2914525833312aa30745af833714de07c453e830500122934007800b11de31141b1833f149d002e5248621149600041998b5f002e29140028a5112aa0cdc0fe81f1183a29bc0048a4d001e00dc408800b104e017c25782fd009a0bc2005c00114a2292c4aa8451149220440028a6f183a29f418280170c420ccc5af803703fa07c438d80e5148a0cdc47d80391aae37543bb8ca3199e27346b58c51148201dc194821100662f4c5268da107c6007c3aa884b155229542f589f3127e2d2420b8c3f1362293c70b815b17d208141ff8a09136a002c60b82d106fe0d02007c017006e294452289cd0a1a077407984070b32163c1e8400994fa00e41998033148100060008825149a22ac00b86211492232c01b8a51148a2734002800f047e2484527805b183e0e3437140018012005c3108a49148a27340008a03148a12bc4874001802e188452488cb000a292c01c83331482294452289cd03fa06a435386ed03e204cc00088ef188a1efc1b18033149e29344228b4d1781000600281fd035207c452486a7002e18844658037001e292c01c8333001229045288a45139a2044228800100661f34526802d022a29542f589f3082e293c1ff880d02be246c1c18c2e800300140fe81a903e229bc52580390666232c00b8a491482188452289cd137e00ec53e800100b602f402f8a4f016a143449084db07c2227c4af8a2c801f00145258039066629245208a51026a30644fa81710bda00440dc81bb0646030c440828b048a08b45274009802e18845228a51139a001411189f5004e0024455892100b6293a004ca51002e29145248005066e06e40d482230802009c4fa8769002e18844658037148a10ac52089cd000a07f4525805b066600e453e8a4f1242284c0048a4b119601e4122829f100e203440e852b12350026526834700810016525800f000a0c3400a8a430012101400b8a4514922a74137829d006a291430f89cd13e60684520822300ae0d24021401594a2292c0078a49002e291452180050c3e293c4d2801d0b3a00540d48357148227c40498a4c802b005c5228a43000a19ec30f8a4f134a19bc52489cd0061003e5248a43019a0014525833314a2005c522861f13e6088c00d8a4f153a27340d0850d00ae2904386830d1406003c0d481b9037600841ae82f514fa2a0428b855d11a615a428780d10029003e00d8a4f000a292400b8a43148a187c4f98223153a27340d0850d0bd61c342e986df086a00940028a49002e290c522861f13e62a744e681a10a1a008c0078a4c804b2eb45f4896d00be0fcc024400f8ee2088c521861f0dbe10d400789a70d4a134c01240239486001400b8a4514922a7400d8a4f078229441b18a4b0c3e174c33d8c0b080a0f9200dc005002e290c522861f023204540868428802b183449240099486174c00b8a450cf6187c1f240058036292c02c8a4300362924525804b149a005c522861f138a17dc0048a03085600f441280231482014402a804b149a294400b8a45138a187c52089cf05ca0b9c0118825007a280c2fb8a95007e005400281eb0446288433a88d700a60bc202ac05513421bec55b4055904a280c52285f7138a290c30f805511ae043c33f810b011624c202cc5911481015645188a5129d014e2708baa80a3293452889cf05ca0b9c5018017148a290c30f8a4f11c203544d285d913e22a5400a8005124601ea025ca5103b501265258a51149a0b0c16d846511b62d444ae81088037005c52289cd1486187c528801b035206e40dd8a490eb2033450182fd0092185c52684dd00950126178804d11a6232c1e28a4d149629f4023401b94a2005c52289cd1486187c00d8a4d1492) (ReplayFast.packedGroup 3 0x944528800705b629342a982e90f3e14fc027400d800a00045258a5106b6002400b8a450c66293c5208591143628da005c017148a00243b58a4880132944000800903760014525800705ca00a4520400994a200140fe809d000f000452589cf1481000600b8a4500021dec00b8a45000229243b5800514a2001c17282e7160e0b6c52682e90c6627340fe800904fa181c3ef87dd0fc60c6c52588d30072011c2a9800b039a142c2e386710be21a44287816902c6068c0678a4f0e5e27c4574400b9492005c52286a30c8211e41ec4009801200145288001000e005c5248a45139a1dac319809b05ca0b9c58382db149a)) (q (ReplayFast.packedGroup 1 0x243bd8a4905b62934174800b0c660004525855312fa17dc50182e31482137446b8591000a225c38f82330f3d00160008a4b04de001400683ff1256) (ReplayFast.packedGroup 0 0x65238003041e29440038017148a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 992] = [0x4088000809040000000006000000000000000084000000850000004000000, 0x8000808080000000000000000000000000000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4088000809040000000006000000000000000084000000850000004000000, 0x8000808080000000000000000000000000000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 992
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088000809040000000006000000000000000084000000850000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4088000809040000000006000000000000000084000000850000004000000 (by simp)
  refine peel_all [26, 52, 54, 59, 86, 91, 157, 158, 198, 204, 207, 215, 231, 235, 242] 0x4088000809040000000006000000000000000084000000850000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 99 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000808080000000000000000000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000808080000000000000000000000000000000000000000000000000 (by simp)
  refine peel_all [199, 207, 215, 231] 0x8000808080000000000000000000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 99 ≠ false
    have hv : Q7.OrbitH7.ext p d 99 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])

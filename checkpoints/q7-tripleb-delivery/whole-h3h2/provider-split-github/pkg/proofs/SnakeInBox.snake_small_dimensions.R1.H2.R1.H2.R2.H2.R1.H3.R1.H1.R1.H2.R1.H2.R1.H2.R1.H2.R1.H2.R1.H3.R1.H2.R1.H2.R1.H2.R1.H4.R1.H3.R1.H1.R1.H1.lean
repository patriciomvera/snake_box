import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10ea1b)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe25bd24e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6565234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x132834)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12e8ac)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xffdf825e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10d1ef)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf05d9256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x124898)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10960b414)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023f460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106605262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x130830)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da394718a5)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf45e1258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11b806)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd65a5348)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10216d) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619430))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5588f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1005f925e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda1ac32863)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da39452865)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102175) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x112a23)) (.fork (leaf 0x1422744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5563234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x85)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x101dfc260)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ce12266)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45282d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1922a444809) (leaf 0x126645488))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10f1fb)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1ac1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x13583a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1328b4)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfadee25c)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105603262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12681c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239452865)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd0d9a244)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf0dda256)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106e06262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x104169) (leaf 0x1308b0)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b45588d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x1101a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019812) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b8a6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10960b264)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 9, 57, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e42c839) (leaf 0x138840))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xea1cc32863)) (.fork (leaf 0x1131ab) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x133836)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31452865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12e82c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4778e9)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202384688a1)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd8daa248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb5d64234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1be2844f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x14224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf5de4258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10ce12422)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f52123ca0b0aed09164b384e912d908ee4b8835107e2089211ac80d12d908261a28208846725c41a8823187e60892117c5e90b56168a115c971078627d41e34225878625c208ecdd1023a374a111cd2b05da34b2110c10b0eb6203210fc8fd1472240a10ec30d13ce0c22109ccff1a25046e6b3811b1ad1082e6f9820a84230a24184420f86a2103a106c9e90829047e08f8dfc8417047c6fd4203840625b2104c423082d032e4b1860b01961822103c51909a9080e15d89d5057907fe6d083a91b4507f63d38a410f49047e6fb811f1bf107ee37c8a390dfd07e64f5830a82d705ac4b240b18162034408541f78f9a1f3c4bf41f38f8229043df41f18ec2244444940e381c625b20f7c39b13b20e720f6c10b03be1da43e341eb92ca03d41f9814c83a3097c0e841e992d224a435741e7822a19dc2d485a283cb03d41ca41e385d60b9c084416582ca25920f0c6c703bf1f443e5810a83bb127c3e887aa83b70d1420c41d986a2075e220840e83a720c40e941d585260a5408240e381c620240e9c8350215074612c810480df25a4220806f0365073e4b4844500e606ca0e6c445081d072e3ee87e1020d038e4b6880501c620220e4c4250d21071e13f827b0209056612d815883830a141418104837b3864714415382a631c20dcc15318dd06c60a98c6c835f054c63541a982a631a208cc11916fd069e08c8b7c834b04645bd41a382322de20d0c11916ed04ae0958b70833704ac5b7419982562db20cbc12b16d506560958b68826304c45a9419382622d420c8c131169d063e0988b4c831b04c45a5418b80162d0a0c4c14715e1061e0a38aee830b051c5764161828e2baa0afc083159d05060a08abe82bb050455e414382862ac20a4c143155d04ce550814902662a4a0adc149151d056618c830a82af0a2c08241558b12162c4bf415398ca0004633414d82c225920a2c05f00b104f64b1860f140a183209dcac7159204d6275896680ef140403b896882632d1c08a8b4882572d945b380f792ca03dc4b7412996aa26dc5ab411996e604645ba40b9966a2ccc4d88b0a810b02e458f400b80162cbc58f8127001604e40a38b2f010a2b845788b030016051c0418b2f010a2cc458b8b1916162bfc577814d15bd049e57a89af15ed021658f8ad713422b62005c153010a051c579813915ca051456a8141158a04ac0948131026a04ec093800b1c4e389452a400b8016298a093c12714e104ee09d8a7a826b04d4544413182622a62094c129155104ae09e8ab6810b051c09c80830282050c5838b0915ee2bc45708ae315b22b4455f8ab102aa04cc0958a9115262a34540808514fd055655085671539054e0a3813901062c6c58e8b0b02962c0c5788ae3029b2b3c563899b1591052e5858af513522bda0a4c14914fa043453f414982562a020a3cae7022e2ba209cc083028a2b4a041c147029204e4099812b15462a9454e8a9115262a34540808314fd05260a18ab2828f05045604145828a050c09e8ab4828b050456141439556000c55641419572043c55d413d825204e45534129826204a454b4131826a04c45434135827604d453c413b827604f47128e2314a504f60058a608277049c5374139825204cc54a4129826204a45424131826a04c453b4135826a04e47118e2114a104e60058a5e826b049c5364133825204ac5414129826204a453a4131826204cc7108e1f149d04ce0058a5c8263049c535412b825229cc09581311c3a386c525413180162962095c12714cd04a6094812b1c3e3874526412b8016296a094ca69024f257c532400b92b6295a004c0091406002a091c0091402002a08fc00913fe002a08ec00913fa002a08dc00913e2002a003c00913a6002a002c005131e001a08cc005131a001a08bc0051316001a001c0051312001a000c001130e000a08ac001130a000a087c0011306000a086c0011302000a085c96112ba25ea084c95f12b625e2083c95d12c225da082c95b12be25d2081c95100150406498800a81ff234400540fd919e002a07dc789000d03e63c3800681cf1e1400340e58f06001a071c781000d037e3bf800681bb1df400340d98bbe001a06bc5dd000d03562ed800681a7176400340d18bae001a065c5d5000d031e2e98006818b174400340c18b9e001a05bc59b000502d62cc80028167144c00340b18a22001a057c50f000d02b628680068157142c00340a98a0a001a053c503000d029626480068147131c003409f8986001a04dc4c1000d026625f8006812b12f400340918976001a045c4b9000d02262448002810b121c0014083890a000a040c0070906001203fc0070902001203ec00708fe001203dc00708fa001203cc00708f60012034c00708f20012032c00308ee0002030c00308ea000202dc00308e2000202bc00308da000202ac4530011014e128800480a30934002404f84920012026c2470009012e12280048093042c002404782120012022c1070009010e07f800480830364000403b8106001201ac07d000900ce03d8004805f0154000402980a60002013c0510001009602780008047012c0004021808a001200fc023000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x36d415441b99ab206e20d8cd570361046e6aa811b0596358208dc11b1ad90c0e66482d1856632d20d2cc850349068e64081a2833331f40cc42cd98f2065a159c007059a0b4463b82b319190b461688c9a859b0b346544153988e054a0c7cc45031d05866218160835330fc0ae400787c606a40038c3d06063132003c00718b50f8e61383e198220f6e5fd83d197ca0f365e983cb977a06865d3819582422e4a0c6cb39029104861648121034206545ac8b37031904860908b8485932c8415acaf9161904ee546813a837b2a2c09d4189837a062415a8e0e8313062470b41bd837a0b2415a8e0c8593062470a411d823a373c1648dc4823b04746ec42d385a637341648dc285a704746eb42a98552372c1648dc0855304746ea41b983720b2c6b241b9823635c20d8c1b10596358a0d8c11b1add06be0d782cb1abd06be08d8d6a834b06940d782b3192906be1688ca2834b0b3465841a3834606941598c92834b0b4465041a3859a32ba0ccc19903460acc64841a385a2327a0ccc2cd1959065e0cb81990566323a0ccc2d11939065e1668caa82a7054c0cb830318a9065e0038c62831f06e40c7830318a5063e0038c6082c306c40b0830318a105860038c5e82bb06bc0ae8303189d05760038c5c82b7056c0d2808f16ba06620adc121171105260a481a3032e063c5ad414982422e1a09dc161055204ec0ae814902b60b4a1e4c5b712cd0d5e1ab896e878f371c16c8dc886ff21cc2d6867706fd036e08a812501de036a1e2c10f09b613521a4c869061d038608a834901c2036a02cc10f00e6016213cc10f00be09e402c41d983b225ca0c5c18b12e10f0e16e89d905bd0f06170899f05b50eee2a88a110aad07ee0fd896a810f045c04343b9882a25ca1d8c40f12e50ebe20b8972872b0e544b743ab8d6e25a21d3c69512cd0e96349896687471ad44b443a18c22258a15bc2b712d90e7e000874c8247048c232439d8df625aa1cdc6f712d50e6608b8516872f201c4b642278002089a1c9c80912d90e4608a80da85730ae44b642bb857625b215fc2bf12d90af615e896c821b043c02c402b821a00aa0b3c16712c90e3e1cb896e871b0e7c4b7438b873a25ba1c3c39b12dd058e0b18964829f053c4b1415182a2258a1c2c3cb12e10e0e1e2897087030f1c4b8437f822a168a0dbc1b712d106d60da8968837706ec4b44379879a25c21bbc60712c50dd6307896286e718244b1436f8246252a1b5c8fd12e50d96480897286c723e44b943618dfa25aa1aec69112cd0d3e47f8972865b23ec4b94191882225ca0c2c10f09a9050e37f896a824f1bd44b540098012119a047c191011e2cf459985831669023e1968185163e049c0c28b1f065a023c0a18b1115f20584154813b02ba0524169815b1516264c546412796162c3c0938142811f2bd40478af6849b34ac1268d2c826325bc225896f01ea04c21a6c0a1013a04121a2c965024a03bc0a643419086212c4bf433d879625c2169c2d3153d06160c28b26858f0b1c6f64337858e37aa196c185165104ee09d8aca85530aa456d432992d201d410a81b2864b259c273832192ce1b0434a4317981a1b1460743079a5620dc6964305800a0422181cc4b02963122180cc1b183a30346078c0113a22fe217eccdb0fa6337217cc6af12d10bce18489a706210b661fa896e85ab03d41ce42a787e6062a145c4e710b207a60ef82a7021505a60b4896483af09cc187418b879627741e1418783ae25ca0afc96909fe07a20a5c73312d5051e27f856c82730bf441b896c82630ffc145412b821a123a094c9670d32289434a411992ce244c042c5ad0d21020e17482e512f9002e09482d5023204ac0a08b630262061c0af800b010604e40a38b4316662d1457a814b010a2bdc59a852d159102165678ae3010a2bdc59a855b15b102165788adf15de2c1458b80851655057e0af8aff031602e45894187831602e40c38b17165a002c5a242d582422e32094cba1173e0b545c7812917210b560a08b5f0336069c0c9c121171505060c982d5030a2cb40a0818716310b565a08185164e2c7c59f8b3513662cca0c2c141162a2c4c0a5814382662bea0a0c13302be2c02099c18505aa0b640a0814305a604ca16cc13b15990b561548adc85a72a6c25b8a9c800f315c0038c5885a3325c0028c98859b32943c88ca68597356c4348d5c859336fc45c8dbc858f37a413f8de6856b38240918e0a831338440048e12830f057c5828189055204e4570415f830e0ad409d815e856b0aa456f4121970204845c0896b0bda2e0a090c963170604844b842b3991625bc1218c88836706cc4b442b192ce244c157c5b50d210ab6075816f02d10aae4b28173006e0592154cad700ee2b62153c75b0f5d0a9613f88d7082d0a8e36086bf03bd03763e487c301ba12ac08542a189c61a6a14fc69712cd0a762da869685330a4436481f6852b200c4b642938d1e259a148c6cd0da2077a143c06d0211055e1438156851f104c4b9428b84820e52142c60b12c50a0e2f6896a84ff24744b3427b8ae202a4138c57d021509be1af835d0209098e1e983dd12f909863ec87db021502a62b880a90ad9097e402896c84bb2124427810a84af0e7c4dd839884a7164c2ca897e84a325ac394867f0df5093e38686f6849b20fc41d810a849726e40b34249977e)) (q (ReplayFast.packedGroup 6 0x35ea224c5210a46041a1f7c85d06dd086622483ef06760864004455581e60e420ddc0f50375152e4b681070a861d5412f454986022f845f545478da61b3c085454592ce199c1cbc6c10251090e121896e87270e5c51d83928a871f943f381068a830fcc078814c850b258c1d08a23050914f64b883fb025a089229bc2f105ee25f21b1c9730cfe24a41b141d7863a075a299c96d063a080a297cb350b062cca28fcaf50a3e2bda099c96d1a06088c099425192d619fc4b582510e5228ac37a452d9b5636446ca45258e2a0dca28ccda10a0e368a28bc13b078e06845d24383870627e41c0451581ea05a2289c11f07ca082c0c4451190d20d24188809308a914263c6878f020d0c7e1db896e861b096c18f81f983f20c321f6c70512cd002e1e383ed0a222e8c2878509001514460ad800a8a1f13345c7450d92e235cc1ab8d74878f2d541e48b56837b0f1c4b8413b8276128c0de450b9aa2217c6a741899c0e0622284c141011d08264b9843f0411141e45688ab02150f0611c82e707810c4e18e83128a0b1d5c449450384820cc41704491892225a2048c573012215b2280c13509d20af2278c9670b660e9406c8894891b15f424e848d141e154224ac96909e61252277c57f0b0225fa232c4d7141e1192276c10b095609ea275c57b09e615ca26dc96700f201f42d9846701b20a7a26cc3f3079d11964b386bf08c9135e4b386bf0b660a7a068c35d01a20e9a26ac5870b0a25fa269c26506620bca259c1df0966042a023c395071608e402381088987077c26144af99f6344469184ae89a3077c085875d0f5d095e220841881570b0c1608256814f02ac053856e82932ee40c18bba8267342c68f8d32817304cc05c8148899f36844568da2899b2ee40bb8bba874734ac17d8d2c85f32f8c5f5425d9a56097469640c58746031417c40af846a02bc12f44cb90fe0d72264c96f1b2207fc2148d991b5212a2263cc730eca31d2262c7611139057e49484ff02be03141d144af8836113c20f8d47084a06c425744bb8d7a12ea261c10b03d21d6c50487ac8983138408344bf81a60a7a25ec28312c512ee361897e89730fc41bc403d807a00aa25ac31d061512ce3ae87aa81370dcc04d8374895f10a46bd84a91b0e12b66cc8da8827304e408444a985a60b2c08f83e50326082c0cd44a78d82042a113c22712e112963d48a3b0f55126e2708184892b1b041d144918d8213dc1d1448f89ba06121d5c0d9018e0eaa110c761013f1e9c04f87ae81c725b407181d309ce0882246c49d0afa1552245c57b09ea15ca244c96d0ec2246c12f4487894222dc3d3448390ae128424144858afa02c2241c4e90e2a153a240c969089603d419440df821603e406f8890815b0d74056829e88ff15ec2718552835b0f7c4b185b5117622620d5c1ab035a053223ec3b1088a25a204bc093012e041223dc19f033a115223cc11102d111de2d988ad112111d60898230824f049c515839c88e7125c095439f8ea61d9c1cf447184662592237c5eb0bd2041a236c499025511ae0788390880325bc07a844b02621f1c3e1824308020e52234c4e50af6154a233c89b11321d742d9810a81cb2264072889288cb16cc1d244638eae0e7a230c11312c61c14141814282ff0f5c113417982f205fc0f143c589de0f12127c11312c60a0c127424b86ae0d44489832c8453052c1ce416592ca092c0b242278706271c1bc41118402085c4be402d8452089a015c02d012e04440154209841225ca22fc19f033a0412116c22d044d11760b7817303c50d661ad83590209116e0b7817302111166211841884af095c4b744578a4e061222ac26b04da0412229c87110e6041a228c8710eda0e7a227cd371a72088c68f8d011a15111e6c08d96835f35dc6a981ae888734bc6a0443d9a0e348221bcd071a3510d66708cf687c732dc66542cd996e33420d4c1a905990f866098c2887b7304c61743d1858e2ff21e6cbe717f90c0e5f38c02834306845ea412182422eba168cb95175d0ace0908ba8832f2e545d4415d800e0c0c6714007800e0b446664007856605740cb800718f50ace1598cb882bb0f340ae83e318810f361e583e118550f2e16483db18290b2616383d117fd0b1e16383cd17d10b1e0d083cb17ad06860ca81a117810656090819517550516087801103820512090c18d02422e5a103c7ed09ba043c33c84fb040d08be08a88730d0a08ba15ac8cd0bed069e4a08664826704cc0d3414982662c8c0a482c916750636099818d056a2c9208ec11d058d0f9e08e83e685a70b4c1f344319b3e36ba216cd9d1b5d10ae6cf8dac885336746d644279afa3632212cd7d1b15107e6a581b8883734a469e44179a4e34f220acd291a75104e6938d3a882333fc68a440f99ae33b2206ccd919d9102e66c8cee880f06946614153986a054a201cc3702a50ff66058c1e87f3302460f43f7981630821facbdd17e5002e0058bcc87db002c5e541a796460632099c1a702662bf20d3caf9162106267008188833737fc0c441939bfe3812047c08f1765056e0478bb08017023c0058bb68283056c5cc408f87da064c0d3819b011e05045b043ed82b62e721f4c15b173506267018188823f37d408f42c79bca0b1a1f3cde3058d0cde6f0833687cb377c19b411d9b760472169cdb902390b2e6db82d28553) (ReplayFast.packedGroup 6 0x13b2003c5fd0b76147c003843508860572289c60907ce144a307c31f022e141a306cc1917c60f32305c44b0b110f6e2d6842486fb0f6c06f437b86f60df415b44438886331a304c96f1bde11346f84607980e0c02302c9670f961f440ef860389c602c6058860082f7052c1ce417982f205ec04146018aa6281c2ab44bf81b212fa035c07700d615da0e2c6c5038a25a2058c35d01620e9a2ffc96d0eb617b22fecbcf0b622f422a4c96917f230142a445e390ae178a2fdc58b1b310f861f081a885bf0b7c4d182e08bf330340e18c0e8bef22e41c045f392e20d2c0bf45f190be0c420cac51f163e14bc0ca418d8a3e06322e4cbed180217222d8c5b112d517be2a08cd28bdb25b442b84e90529179e046830e85af041403982d68bcb19bc3388106831b14bc0c645e3892e1eb22f0c3df0701177e092812d03a90bee03582fa8a17112c28545d985d601ac1e1447981be305c61642fb85f60f0a022c0450211063e0f183c105ba01ac08441619b060cdc6ca8da5055103ce4b684e90bb1038607980e081bf037c0b0415381be0fdc60381531836101c618840f031e084c2a0841319a60fa4674842919fa11e420f41a981be06a22eec0df031d100e06f84028bb7037c0a9400781be001a0aec0df02b917664b6891504bd175e16e82db10d2090c3e4448792ce13a424345d5883a10842ad41238842048a2e9c5b701ca03640854027804e00bc0d945d18942258a2e7c973122a1f7c1b543b584ca0fec11541899a16349420d83e908520b4c08f818904160f941658da91b32162c0d883079a6e113c1838d1685f3306c180831705f10c7e1da831f02110d5e1ab89708b9b151c4b345cb9772197c5dd45c998322f841e645c79afe360a2b7c31f0add035e04d80d706e912e64b884b9138608ea2e2c3a114120dd22e1c14b0ad917064b384e10cf20d722b7c3b50add16264b780f50b1116fe33b8679020d098666d826119b916f64b783ff03c9037e61d80df1871023e0478ba5175916ee679828d19e112d62918472812309f425a404d89fe0242025c04b009a0af2028c05300a20af22dcc6670ce619d44b48973088209f410741e592de11040f244b986a212e22dbc895147a22622d8c67512cd167e2938529020d156e0ba817112f9061626f8184898f1e44185448792ce245438a86770b3d11e66878da91a46366469b81b10b15109e394851d0ae50ff66998d35060e345c21b41818eae121a0bdc17b0302078a1fbc3fd07ee30346078c0517f227445fb44259226224a174c967122602b2172c96505d20b9422e8478837306e42134199837210920b0c1610331056e0ad8bc6811f023c5e444278ab6109a0d2c55b1b11068e0d184c7034a33122d0c1a3198115060d18cbe81bf1c6c4b34047808e25ba052c96712c616d445d80ad06ea0a7c05280d501bd118e030846288fb215c2d04475824a1502232c46512cd057e0af896888e30a0c238445788ea25c20d6c3d70359114633989730cea199c23e43478fd6114216ac67109c2115a116c347047e08b20bfc97104b605fa0a2c96f08820b52006c00d028900b612c8353005911ae1aa846a87270e4c4b64127824e25aa168c3cb05a10d3e48a834e8b4f24a41a745a586a60d5408245a189d216822d1c49d0f5916863b0891b101d167e2d4835c8b3b259c2748715056106c66a381b08b3712843d3429392ce0a4c1ae45998ec2121a1f4c3e908491576699811b8aba350c08d45979146368a2cac3f312dd035e06b810a8a5b35fc6c18d9b08620b4c08f818904160f9429682ca8887336c4f18cdc835f110c0d7459382960e721dcc973032227b41dc448f8cd213f42474293945e0a4a2c8c96917ee0c5c6008c168a4b258c2508524870f25bc1f9838713b2161a156c2ad12c90e561ca804f07150c0660e830117ee30022c7cc0d0a8e303a2c6c0710219162e2ad8d8686df1c2445a836e8b1325bc1f983948b0f25bc1f9838a876b0ed44b7446b824a11aa2c2c70506b90afe16e89d705b50ae64b682bf13320ae22b5c05b00ae15ac4b545838e0e13a42a7456f8a0e000c084456b8e0a11bc1cd4569922a0d720b3c96502ce26540b4414f829e02b22b3c0ad0a0d141608384530a09158e2b189668acb0f240a8414f8e0a1c2c0a745638ce60ac2073c2fd19c9027e3d7809f01ce042a286c85710be25b413983108a1701d416b42718af609c2016c275047e00b213cc07304f112a60e384b488db14a42f584b108d9118e2298462837b06f46cd84310a5a12a2257c51d02850f1e0de850b0a1a33ac67e8ce5095d05061e38ba512ca258c5c884cd02822eb45e144c9837a132220fc1bd09510fa6285841e835f143428581ae855306f4154411b8a16046a1e5c3c707d106a626381a88333131c0cc413b878e04ec1e58c2e8347131c0d14407898e101a0adc3c702b515861e38140824304ec1e38120811f0f1c0474007878e131c09d800687a30f1c09d83d085930f1c09d82c882bb04ec1e384c702ba33da159c13b078e0aca2afc13b078e0f2c61441a1878e04ec0d04195878e04ec0ca418d878e04ec0c640b9878e04ec05c42c7878e04ec1638c0287eb002c1fa42d3837a0b4a08ec1bd02390f9e0de83e6859706f416544278a1a109a212c50d084906c628581b08373142c6a681b88abb14346bc455b8a1a))) (q (q (ReplayFast.packedGroup 6 0x168a059c4e50166154a348c96312ca25c408983d90d0e25ba347c2730bcd01ee03d849d0ab11a364b189651722158404784cd174a2eb416b8bf117c22fac60383010c6a308a06fc2c901bd157e5fc855e8d1724544b342e19a2e0b82344c33b065e156a343c97106860fcc1c243e79966194a0bec3e707ca047a0a4c35112e101265dc8bbb12ca05240be40438092010c0da430b812e0c74139830a807305cc01c816488e73644239896e8d0b11bc332454d90ae12842a64683843600220b6c11308b605b2340c09706150dd638285b506e9038e48a80e28b33215c2cc467f91720de233ec4e9055d19ee42b84a103f90e6e386839a8b4f25cc33f85a68cf325bc07a8586873711241cd417d82fa04221d9c14b0ced0eb61d983ad12f90d3e4b98673069d19de386851d03f513ee141822a8397072c27d466b825a19aa33ac50f05ad165e2cb8da0807f12dc01f856c8bc3044c2f0467192d2110407a81b2837725a422081ba828f1ca40a3466f91760de2082c12d020919b614182248cd7049408246658ce61c141b0430397c22fac181896686c30e6c50f836085270a4c4b34661982e1772150cda30a3221dc36082a08c7f150431f465f99a6195232ec0790b66066a17dc2fb08b5196e24e857d0aa1195668b86548c8f148c32342d985b225c22f6ca430bd9196667484108caf0f8418b896687a3259c1e8831707c1195665982fd197633a420882e08ca7331c17e83e28ca3215c24b81fc84bb0974699459197d61642327c335011a0c3a079c85701e509e62d88673076107d60fa8966841716cc44840df86fa082c06f42358e0e04a2057c09704f2115204fc0af013e08d22c6c26b0b1a1152326c5a119a507d6274870701a1048e0fa812284a72cd41298b3281df25a4222819d01dd0a4e274870705250c0e181813a8c9706740ec44a7833e07620cdc667094e1a6a08fc11f0335137e26f825e8c931644318464790ae125c2c1419193f60642042c9670cde1c1c04246458172065a31fccd30c7b33a430c461784fa0c4618c83108bb70a242ed41d583aa061a2edc43f0761020e13b808305b914866928d368a370b3417e863280df067c4b4821500dd061629081848a2736842b78da288e706942968d9903fe36a42188512880f1e3c28d84728347176c0d144038806101a0c9c5db080d047e08f81928823185c208461b8c2e344230cc6171a1d056e0ad861a811f023c30d45dd98661772304cbc50c311136226896e8baf18244b942bf857e175a275c4eb12d51836306896c8c17182c4b745c787be22e43b081fc876b0ed44b8446380b6118a27ec34302260f6426c44898c7a25aa23ac48912d905ee295817a83df07bc4b7446d8f1e11b213ac47512c908b613a822c85230a4409940e181c2171c2aa41a98c7e06a224dc4fd0935190e394815c8abf157c0d44641984618c230ecc1706f904ee30e85c881bf04ec06f460988460704308427b84e2182413d44ad885212b2124c249060518fe5f0855e8283050430c463d8a3a1ca4275463b997618e230ec20b182d001e4b28ba5099a001a2e3c3c9113113b612185c685ab13e416a420b862e2fe20b0c11b02c2082a0e1cc0d181e070c27640b5816a0d722f3c3350bcd153e0d28d98813302642a744a59722258c4b28ba5099a1292073c0e70c3918e666786328c6f09cc04183c285c3331c17e82e084230d3410846359862177218fcda1063e368a275c6670e0e0e72123c4eb04e2091a16bcbc30c31055e0ab82d68c67339430e44a5832e0922194c857094902ce059880e81df03bc194458d869a1632311c24917d9187e12483cc846f078c11b44f389e6187a19bc337041518364888622878f345c60282f9186217742a08c01182e10346698c2d19d2037c30b8cbb08220b8666783c6850f2fb45fb85911802183211bc2e105ba08dc1434631985a037a289c2cb0a2512b6256841e894b077c25245bb893a1ea2223cda10c1e368a1fec4471b490a466868d1f07fa16ec699412b8b3e041c258812a83c30a440f044fb820e10d627d82d487c70f8c21a42af92ce246c157462f981a0714607462d90ca13fc2b941cd851207320c2c67d030918ae2da8292813302642a9462992ce13a408c408589d2246c042418589fa0612313c869066a13aa244c4e90911189642b87610f4d13b60e2810885eb0e8c0848d2b05ea34b2275c4eb09d9188e3b0825e8c431d641a3461f80fe01f41388577141613aa304ca170aed1296252849d03d117f642b854a8b8f1f1450587c888e712c423945bb844634021f2c3e50415132614484d2831318240c441bd8c1206940de84c90b8d054e2dd860902a514b6304852c8a3f18240de43c78b7618241e345178bfa147c28b441f8c12107a21ac5bb086904ee28f85fd027510462dd8410842716ec10941218a3e04821e8c51f0bfa0f42164c51f0bfa0b22159c51f0565157e28f85fd0abd068628f85fd034102e628f80b8849317f412442c78bfa147c16343f58bfa0fd2005c5fd00162f745fa411f8c12047a105c609041518762dd8cfa8c3717f45ed46198bfa2f6230bc5bb19f9128e42b84a30a9d122642b84888c2b1ca41388299848e15ca0f0c29903c207da308c973075e273c0c845598a3a09c42ac4311861626b418844a78d7e129a108c3350421057628e88650916) (ReplayFast.packedGroup 6 0xfb6040865c877b0fb41de415f87b2057a285c66512d513d633b896a864f17844b84123864e048a24dc7e10935129e253897289db192c4b943658bb625ca079c0f312d90d6e16c88c6865b0d6c0ce8554841b25cc10683b084cf25cc1b28a470659087e10f8972807b099c01e436186c225aa0c2c7e1030910d63f084348693217c1a44139827234aa024c25b0c2d006600c8015009113064b586730e0e0d820a4c96f029205120d9c14b0e5206ca029c96f04720e3c02982e28977259c2d985bf094b114c25f85b6893b25c411289c306f10a9622682a4846325c4196896f06ae08c224bc66b046501160b480210089124e18d83150ab504e669683a30271035e1e280d688fb09c408584f50ae911a6339891306c911964b3891308c90c861908966884b258c2d48524881312340854183940e1eaa09ec10908b6060c09e432189c60c821f5c765057900860b480210299058e4df816286c70d8c4b943c58b6a244c07243638b4e29241b1436b8ce6244c1b5435f92e204941af818a85d3259c33989670b6a1c1417443bd826a158a1ddcda91b32162c0d882231a6d0e7e13f89130c210e361dd85570aa204d442f82b686fb113449483b0868307ac0b48021008d0c0e09d8630860315a44b342b18562259a17cc96508b604240758166837f03d410a81be85c316d421242d58072259416a81e2856319cc38282b085ab03a4172403992ca044c1fd8038859f02b425f810a858f259c48d85c108a50ad65f58549180e0be2145c9670e2a18aa143c4e910ae203a09dc18d07962eb416b8bed058e04ec4b341f786aa0d4c04b417d92de08fc1a9860a82bf22e40f840fb847e142a06ecda9059605f206dc4a1116e184a069c96502d20e5422d40b392d21ca40af40af92e203ec12d86910ec21a2c4b18965022628e4057835710e221cc475896f07e60cf445c89670166167c1e2865108a502ce4b1897106ae2594089896f07e60cf445c825b0f221d84059835712c625944b8811312de0fcc19e88b910e621c412d87910ec2135c0ef87ab05aa167c3948453011207ea059c969089603d42c38477065102be057897101f61a2c51c893d1276259c3c8825b09d21f9c3f287610c520e9c08381e10bc502be07d80b30d221a2c51c893d127602bc069847512cd034e69f831d04e6179c0fb8b1f017212941b58ddb12e2096c3c887611afe036c069897104ca331c17e825b19662e442b0808f0016258c4b284cd174a2eb416b8bf107ee2fb460383010806103c61186350a82334c67484110446376c4428da301ba25c412d82651b6624a46c8865f060618c206ecbf90b9218c465d8d9112e2099417e8ce9198e333c319861b082a0fa46ed825b19661e443b08db305c210a41a388231052107c6d48d990b1606c469b8d2512ce2f8468685ad079a194c0e583e10962303c0f087c681a7226c06980dd0d4e0c941d381df10021eba06dc97104ca331c17e825b19662e442b0808f0016258c4b284cd174a2eb416b8bf107ee02e42528bed180e0c04201840f1afe36cc4b48bf7050e24a42ee8d910516221406983251b2224a4132825b0f221d840ef87af10a2200406d428b9b46197c3188c2283ef259c274835c820313bc21340fd859e0e3a06ec10112e2099412d8ddb0f221d8406e8347104620a441680fd12cd03766598c2312c625942668b910ac22e945d682d7163e02e42528bf90b9218c46c880d30202331c17e808f00162fc41fb8bed180e0c04201840f0c6a11343b08971022636cc32f892b0b2e24bc4b382b50b5a147423e865106520d042fa80dc81fb16b40e5859f09621f1c2b6872103ed037639081fa81b7259c5f083a7062e0f3425d837d0b2e197a057c97101f6099412d879101661a443b0868b147224f449d89650512036c45c83bf077a224c44d83c901a60a2c1cf80af12d20374192896881bb077c3d78851100203742048967074e12ec45180fd09da0e3206ec96901a60f244b383a7097603f44b780dd08d614421cfc7610f2225c412d80d310ae027a06dc97112c62594089825f12dd02be135847b01b602ba145c859063a027a12fc97107e60d4419e40fb92c6259407d845712dd07e64b8811307d60f4c1c040fb94721a2c34880b30ec2258c4b28971022624f449d835712de0fcc2d183550bc20e041858097117207e4449889b10b2034c2e381f910b21d8412f81f910b21d843f389670b5a150c28484930f5e0a2c07d425f84be027c3c7878d12ce16b426040fb83c20e9a059c51d0d161a442348a39092e02cc4b1896512e2096c3b088570f221394089896f07e61a4c34a88b9067a0d5422a810f03ea077c08585e3073e18a408340b3892e02cc3458a3912ca258c34b868b0d2225944b18971022611a424b876111ba03ec42b8971022612742e3838107e625ba07dc0fb12ca0fcc4b740fb870222e4449889b01a6042c07d847d12cd1a5e1b583570b051a56449889b01a607a2349c97112de0fcc3b088570f22096c272811306ae0cf445c81f503d1160e22b896e892f28e42c184970c52150a2c1c8570b06259a32fccc70b42197a2d1c97106a6115a234c8570a3a11a22a9c26b069902ce42b87610d1623bc2a9851d0165154e47686910d16258c4b28971022625bc3b0897104660fcc1a8879104b60cf445c88931136034c19444e58fa2)) (q (ReplayFast.packedGroup 6 0x4e608d81391a650ace58f852f05650b5e16b850f01710e4630f850f0721131645b84c486bf25c41f9835e82f325940bc8166847f0ebc4b3827f0b6a16120e6c23f03990dd61ba89628a930f2c2a442f1832e187a177c96502ce004c17782f108b516a60d8858b02360072145c96709d2246c145416d87e605b22d3cc010cc11136226844106d516862fe896c817302e43048ba50c8915de2bb896c8ab30b443118559171d15de3b0891b0bda11d2243c3f5090d130600583cb07ee152426040b5816a25aa090c39b024115ae67586188a8333ac30d441199d6104228bcce90c3514562d08cd488171504205440d983217721e6cc190c61023e0478bee8797023c5f8400b811e002a1c8c51707990b4628b8bec831b06341684341831a0f2a05cc0b905a101661398058827710344b44035806a259206fc13b01bd061e039834081db061c4b9405780ae0e42021c96912de010c07643d78686169a164c2c912d50cfe33e896680130cfc00441fd87ae07f2273c4e712e109be13789708a1b0184286446988d225ca27bc2770b510dbe48c836e893714544b8436b86d625ca1ccc4f70731005e00b89648187052c03b80c30aed101e334849a871701e42e642c98a4615aa0d1c9630e0a0e2a0adcba502b605041648c23034618d424484068a87081c083448f8fda123a243c3f7090d130631a81a2890f184c0d1440797e215221cdc0b907950c164b48bf7062e179200cc62f0032172c18242c980162fc41fb4089859223cc044896f12ca25c41e7815f0b5a259a044c96f12e20b242a18407011225941e788570b8d02d64b384c109d21c1c05a430192ce13a418042c98592121c4b142c992c623dc47787e70fca25ac237839a84370b2410d455f998e333c07345318b8a258a08cc1190a62134221dc47b04ad086e32b855e8013086c21d8008883f077c20f84d083fb22e41ec85d103f9192e19a81d68c830c7434741278296049a31cc9730fbe24a410f46179a2e04ca2b2c61712e5076e14481da89cf0f64089833c829f259c2b2814e8733139c3608835073116f61ab818a8ad30a0c1c04559899a2592137c3f30ad1004e4b2855b0226059a008c70709d21562007c013001e00444b9826f0399147e1a88418847b25bc11e85bc86c725cc3f6836280b309ac22a809700be0162272c85709c906464898190879f25c40898556803b35fc6c1851e8037096c1e740178226007400d801707e60be2116c26b045912664b1805b00ae22dc24c853c8c5725944b4896f07e610322e6c0810b990a764b38715053918a64b987df069d058e0b1814c8c2f0d4410640dd8b1603722c1c3570b05184e15a86348bf325a44b783510819061e22f8186877309fc48983b8807700ec4b2440d92ca25bc0a281e5009e00d2205c40b081a110c66945f592de17d44b18971022625920cbc18d032d15e627f88650af117d64b28971046609340a045bb8e0e13a448d83ec854b0a9426b424d84d609b412644d183be16ec26842f388aa0bca126c64108be09320b4cbad05ad011e010804702d1161e4b2809312de112c1a183f302fa03d42c3866b06da0cf20e6c97308be07322f2cc051835178e45088a712fd15c666382fd0c7108264b982770411143602b89670e0e179426e85b306b901160228964846b259c3398234864f1c4449d83ee836706cc4b8425584e2178a107c2650a1906ce1fd8255064d05be2b8857500ee06ca074c20f12e500ee074816f00750e4638689670bca16d426e835c808b03c40b48137072100d64b480f5004206ec33880350089178e38385c081f303e40c145e18eba060a1b9c37312c5176e4b883f10bb508ee4b882650475176e1328224818b25a439484ff018908364b98441041917264b38673053d07560ea89728b031d7408545738b0221842b9458f8b6a184a06fcbe101bd0c162fc83050b1d170627186008b7f258c2378525916e16d429245a98846076a2d3c3d709b111162118277088a1062286c3310a1910964b185e908490dce2508372897b22dc44844738362046c0dc84728153127425e8224814702a42b880a3021505860998160871716d429e40ed81da0e2a2cec967180212245fc416b8c5e05aa2c8c68512d515a61a1833c81bb366421580dc868325944b780f507e605f4036866b0681158e434830e828f21940a341db887e076a107c43f041d116613e84588a8b15144b5454d89061c542748a1b0a991516339859c82d70c5c2c78969000617e4084403b92ca05a44cb816a806700cc01d81b4849b259c5f085908273093400181388997259c48a84e9074d011602280eb02110b6645c82d90709019e0338972878321f4265410d887e09dc1e0406788a6244c133405d80ba019c08644b983be1f1a170c7910465097e45c825e83a322dc17041a187be07440d0441f947a1eb2197c3d90d0d0c561978315061d106e4b384e30a890e7e13e839e877725c413284b8836f01dc27f81b6851f342c692841b07d210a41dd841e832325cc0c8828e8a7b258c237837284d325c4134853c8aaf25c41f98351070915563398707045115464b883550449145612d83268a2325941f985148307060c3d74333866600220d0c11309b1056e0ad8bb9011e15845c88b8f13922eea06fc0df12cd04ee0d0813a86070684181407b80f201ea1cdc39b12d5) (ReplayFast.packedGroup 6 0x5e41e1402784e60cc401c803b046d007e07b8012801324f427540058e0e25c44b982890a3a25bc1a88451000a091412d896308e2050c0a5872912d20cfc4b681590406007c013400592e225cc144896f01d21c1c0048b0b0682001458f812105760f2c611897112de2f8424382b50c6a32cc205807d12e60a24043827f06a21144074851d1a7e1ca46d984610aae08cc2ed88b90f220934663864d19760bf432c8ccf062218cc1ef81b1037207d4142400992d211ec12a8232800b25c44b98289066a25bc074800512e225cc1a88289087e09e4024824512da258c274823e800b002428e8004801325a407780fb042100166118b0b0682002c4b8896f17c2023c1fb8cb303260bf44b98351051210fc13c8707010e09fc19083f3001203a419a8d3f1a2e0fbc4b8808704fe25cc1a8843f04f21c1c104896d09d2120c2518857052602640588963079200142ff811307b20bec0a843ef9afe09541b984d705c2077c26883290306083c42f85f112da340c3b28cc7061e09ac23d82230842103c1a68305042603c431a84130bde0fa431e8d231a6e06c41f7823f02f214021f7cc23172206340fe8db305090fb66d9838a852b1d7c14a41cb8466376a03ec51d00fa072a1efcd1707bd055e198803d02ad0f7e22780e71a450c4668b84170826348c1118d010621039e28b84430a81037668b80e71afe1474274870705fa037442b807b08fe1462035cda11b46165c26785130a3222ac45484ef05d612ac313806b07850e2e66385ef1a06345c1ef8cbb1a46333c69b847302660bf4319418f8a3a1552064c0c9031d039e65e8ccf01cd0b16607838b1819024e162809285e725b418e83bd0a660faa049c1d701260bca0f8c8b703e225ba13ac34302fd07c626281f107520d0c33c408b92de044c2e689630e0a022c25881b38896044c4b185b50e0a1734489867302fa19ac087845303660ba414f88b70a620d0c06a867902160ea413a43eb877a0fac0e843df85fa18f2118c973122619cc11843d186f61a1a1e7c18b03ee0c321d7c4530c710d8e1ef825b061a07dc26c430792e619cc1b1806685ff25c41f9834309cd0aee33a818c856f25b42ad85d508b6018c17f82ba850b37744b68617023606944b78209003909766d08da30b2e146445484d4847b364468583071a3e097204ac23d08bd022e04a808b050909161f9801b86a2006a0d9c705116e16d417640e39b6613345fb89691a0625b41e88cbd0a2a0adc07182450366157a1c9c46f0b1d0dde219841886e722e42ab43458a0e119a0cdc4e1068a20c40cd434589c21f841c942ed8b6e0394167401b8226006a12ec1b10b1606f4256811b099e0972143c971050e07a42d886670ce6177c0ec8968850f25c423081e884eb1d7444e40518492014212ac5cd0226076a0e5c07f04a9021604281ca83132fe40c44019831a2fe44b482ed0031093e311828683ab12dc0a5824f0b62199c339896912e225bc13a81eb025a25cc1a881d48033300400c405b84ca016a0fac1f506510cee383893b121e0fba068c96d0fbe0342143cbf918020a1c206432588720cec341401988f20064028431199760ada176c52f05a10b3625881ca8313188c0c442bf812a022c1bb424f829612dc4b88729049e1b9415f402792d20fcc07a844b005a009a15fc9690e0e25bc0f5811303b50ade28a85c4849f052c394896912e212dc12781eb12dd0a9e2da8913116e0fb4259807f03350a6e23d8444851f09cc188428797c2187a122c96d1a060a3a101c27706a200b407641db83b6258a0fec70717c2106c5f582610c9218ea0f4c97106a20a9a0edc5b506e505362da80da810f25cc21f8351075d00ce4b4806d038a00cc04341058f1a0d1a013c96512d20d140a6802702090486585852f024104e609c8d828313300402840dd9b22145c0c48d230446105469b83e903620372079cc2312ca258c26681410c46167402840e399660b3428d856b051d0346071896c81570c145f182b480b725c41fd849c805f108c30840298cce259a012c05b12de25942ca81db005225bc0ed85b112ca0fcc2ca835101a203cc0cf8025005e25a40f4896712d625bc1a882890f1a02ac2ee851d0e521182055c76512da25bc101829b0a3a0c3c05583690e52166a0f4c4e712c503ce4b789650002091424b40d192de1654144896b01a225941ec83ce81a3258c06889630f1a217c0c040d1856e04d415840298eaa25bc21f82890f1a0d44000885703fa17942728857011216c4014819f12d6259c4b48707122a03cc2748287064a132c06882ed03d20a8c26181d3057e258c08982d88bcb19ac2ab459b88c21a1a122c96f12ca0fcc1a8866b08aa03c42ab836903dd080e101885f0b35019622a849680b7016c030806504fe108c12285a08bbb22e434345958be62592180c9670ce60c02275c72b09d512160f18500842311ec108404d8e5201321d3c357031616544b8419184fe06421aec3a706ba121430043478eae0d1a2e8c0970619173609789648b97215c30645c79b4222a46d1401b87be006a208c65908861042127c51d049e25922e2c63d0ad6110e2218cce89bf25b43f384de86e7258c45b83728b0b25c422a8232831b06343048ba5032d0626680896d1b2206220b1c16312c901465f0896708f20f3418b8bf90c3d012e028804b071d)))) (q (q (q (ReplayFast.packedGroup 6 0x25c44b7800f004e00e44b68005077a25a4139831d0e5219cc1e8851d08c1000e0728899075615bc0858003021203ac0f740bd84a2142c29385290506164422983d10eae0742035c2c10a6501966598cc705fa18fa01cc00f0a8a009e4b7897112c6044c0078039065e35fc69f80bd12da088c68b8d03000a019401382fd198e32cc6118b910ac202c458f80b907960c1431a85ef0c7a348c69b81b10b1625a418b8bf700160fe40c9840f0426104c1f48db3127624f46c88d99086225b413989690e5219cc68b851d09e601ac6d482cb023a119408f81fd02c102f600780390e0e02ba05dc7290a3a16ec279832880cb044c1b14039891225a2013c2730bb60cc413281f70625003e4b8800f12e625bc14484ed094e05f4032400f801e25a44b78973000a25c4394830d0a560a1a007c973051232cc4b48667062e2fdc4b8897312de003c38280051846345c043827f17c20fd41fc8193004e25b46818223041235fc2da84d7015a098469f84c90162331c58f840f0736084c0478413060a0fa431a85ef0c7a348c69b81b11b660a142b88cbb0c922fac16b8bad1749009e4b48667001e1c1419f401d997615c2007c96312e225cc4b783f3003625cc4b7897112c6044c00e8289001e129c2c2401d996625c44b9896f06a22e442b0800b184625a45fb831707f2064c0138cc705fa103c01c8d7f1a7e0d945f085f5011e32ec18285710c6a17bc32c83df062206640d880bb007235fc69f8cb312e625c44b7835106ca17d465d80270ae2331c6118b910ac22f8404783050c6a17bc1ef81b10b16345c0738d2305fa002c5fb8969062e0fe40c9840f0cb20c440cc896302260dcc17084cd1bba00146d9801d02360a441f383e10c3e02f469f8d7f1bba345c42b808d0442192c680823c817b2c7c3228ba4817736cc14240b58b760ca2058c08d0c9500e64b7897112c6044c197402792e225cc2648004803312dc0f5400987ba048a002c00912da1534002800912da245442b80190ec2137a00cc005001225b448a84e90ce61c1c32385a1015e02d2004c0050012006426e82b080330014004896f0e0e25c405880090a9a2c2c4b78d3f0e0e308c4b8827500320014004897112de09d42a682730a3a0fcc33987070e5207ec230846f09f617743c88026803309541118d171a060d040058ba5175a0aec1e583f71966064c2a486350816084c209896905fe2e3c0cb8971068636cc1f9826f04560ed41ea829b198e00e46ed82fd0bde2c7c31e80191a4632ec69b8571036204cc0dc811b037902c607789130b6a095401d84f5029a052c39481770a2225a201dc8b70bd217ac282402789421c1c3ab80b107a2077409a82a6801325bc004896901ea112c4b8896302261334139822307e6001469f87071616308c01382ff093632cc05d897112de0fcc002802712c6126c65982ff001225a4489807d01ea044c2668273044614743398d3f0e0e2c2c611879104ca00ec6ed88ed06e6155c26d83dd07a6077c26882e50306217c3b2875d0a020d7205dc1f9070208cc1ee8ddb00760b94281403b9afe345c17e8b91031a0d0426085490c6a102c66385ef0cb2104c1f48db3174a02bc0cb8d03031218f465d8d230ae234dc09985a8804f258c004896918462c2c1a08b91031a152431a896f01ea112c2608bf912e2044c2668273044614bc1f980051a7e345c0c78ba5055a058c0108027032e03246638189163e0bf4207864d0352196465e855f08260f7c0d881b9007625c44b789690896044c002818f004e03d41f98d3f1a2e096c136826b07ce0a4408d81a501760bfc4b740bb9b6614b46ed83510aae117c0e7804508a900ee01d82ff12dd00ee6bf803b0b1609146ed8db30a5a046c06e81328077345c1f38291023606946d981cb0a590026585834100162e440c683cb07ee25c44b18113099a09cc297851d12de0fcc0028d3f184612243948009127636cc17f849b1afe32cc03e819300762c7c16886070c6a102c05d82331bb602f4198806b1b22197c1818ba4817b258c4b88113091225bc05d838307ba08cc6ed83f303f200146118b0b0682002c5c8818d07960fdc24d8cb3032614bc01d8b1f05a2181c31a840b00fa0bfc6bf8db3099a09cc28e8d3f0e0e17c432d85191b222e9405783031a06197c109824101c60b5416f40bb8912001438380af1a7e25bc4b182ff1afe088c68b897107e6122424d826505fa308c585834100162e440c683cb07ee32cc0c9852f00762c7c16886070c6a102c66385ef0cb2104c1f4800512761474139807d00121ca40358db3099a340c31e8d231a6e06c42c5842b174a0c0c65d85710266046c6c18d9b1b520b2c5f0811d0436047c3298337086e0aa40d783fc807725c44b1811304e625bc1f9833501f609cc19a896f0bb2258c4b8826b017625c438380050ce625bc4b182ff1226122428e803b1bb624ec13983f3093601f4004872900d60bf46598d7f1b660c5c69f8b0b1846258c18d8265198e0d040058b91031a0f2c1fb8193022613345d28039032e2fdc3118d91078d02ee18780bf017a02ec1a683c301e20b9c0b640fb8612168c2a8834c81df16d44898707116e126421285048163217c18c878d030100ee13983350bb20fcc24d8113021a0dcc170832108ca134450384b300060be201cc273066a0fcc07a821900ea) (ReplayFast.packedGroup 6 0x169a00ac969088203d422f8671027600d41ac80230095001e5d280070352303460782c507c61b4c130400f92e609f4017400981ae06b2002c8b90709000e4b88005000600544b6896f003207dc0eb834306ae0024007827301ea112c1f9801b05820e3c1748026803725b418e83ea8033000c002801512da0c7413980090e0a25c40be800f122616d400c8125025e025c2858563127a24ec263808b0062172200cc009001e00544b6800500360ef46bf80030262331c4b8896f089619e43208b1f0736002c6d9831d04e6088c6818d9107e6308c68b833d0316089445c8cb30f220bf400c8d3f17c20ba404783f70326103c109841307d22e945d682d7056a18d40328d231a6e06c42c5802711da376c01684ac80630784200402d9b46146443a81dc804f16d4489896d04e60bcc2db82eb0add006e001897112de112c33c8589000a00544b6831d04e605f42c3801b0cd6017c035830e803725b418e82730d0e0da41b382b905820c3a00cc50b050616d4489896d0e0a03d42258673017a00ec2938127008e0bac01985c8802b003c00485b5000625c44b7844b002a24543828499058e07c200ac00f122a0024001896f089625c400a83570b6a07c200ac97102260024007870512de0fcc2da833d02be11b41634009800625c40be8d9112de112c0078673000a308c68b89631722044c2b0800b122634fc6d982ff06c603346bf8cb3198e0bf400c896d1a06088c13980b1163e02e41e583f70326103c109841307d200241a883551bb60c2c22a83bf00e62f8415a863500ca348c69b81b10b1612b46d08da307120edc16d845d05d6078c2b78031029d0026007800912de258c00c8971000a000c6118b91122634fc17f8d7f12da088c68b8d03019a044c1b182fd198e32cc2b0800b01622c7c05c83cb07ee064c207821308260fa41f9849d17c20ad431a80651a4634dc0d88beb0896005433c833d07ba0f4c45c8589048609cc03d8db3099a2e943228051197615c4099811b037a376c47688ef08f610ec231805900aa0454196804501c203242cf8137040222b4455832b02ca020c13884b70185006600780090e0e02ba00ac217066500260ad8ba517221584007867302820f2c4b88005000625bc4b180cd198e34fc08984cd1846345c17e840f00120d441258ddb051a00b400789710ce625bc004824b051a0d446ed800503ee0d541a183570006258c0668ba5028234fc4898113099a2e440be8d9101ea112c1f98c230ec20d8c05f8db3004e00541d1862f00da0064680801b163e086419a85e705ba0c8c17b82ee803732cc6bf82fd0ac20f2c663800b1a2e191431181530036111a013c00f12e219cc4b7800904960a344b18113000603d422583f3000a00e458f821500ea009c19a805305f100e64b88005000625bc4b180cd05fa056c663840f02260d8c6118b910ac2003c0a083cb099a2e9432286230c0e18d400483431b660d446ed8d7f1a7e364407a83f301e6197c0c78021063d00b64b68d0304460c74109864f08262c7c32286230c0e18d4079836319660fb200dc70700590066036811708960c7418587ff05d6158c3c882db09e2090c25c4009801e063c001896f089625c42c4824301ea0fcc1ca8679000a258c06682fd001e244c089802100320ab42888187008e070c17a81170012006c146807b007200144b8896f07e6258c0078003019a0bf422583330226144407a8047072a00840e182ad05ea061c08b800900360a3403d817502e200642c482430cf2244c3b082ff067a22e41ee84770a6e077c04f83c2807325b401c831d03c6018c1e182bd10d21d940f987c705b211dc0ef409f90d21f1a03dc7910939006e002897112c6044c4b783631966376c08b815b00060334663840f028234fc6c883f31846345c1188db305fe0cf43c88d7f11722f843468beb0bde167432c8479082619541c584cf065100264b88963022625bc0018005019a00641f9844b0666162412180f5072a19e40078913001225b4044896312e20014001896f001e244c066844b0cf203d41f983950b12090c1998113003200244b6876105c2006c1b9817d0aae0a241ec813708ee0cb40ef809f012e0d243e3400982260b84144837302ea05c418e807b001218dc434832b0f8e0adc1d681df0ec2082a066c17d08960904098835502ad032608981110ab6144205fc971022625bc001800f031e006203dc22d063a09cc1a1829b09ee0674340403985fe258a01bc93b0f3e0dba016c4e910ae01ea013c075019e00dc04683350199000e002897112de0fcc01c896d000600b42e88125079d000e0018ddb004e003c01c896d000a0ef42da891312d225c418e82730c9e088c681896f07e6345c45b80bd127a24ec269846d017e009c01c896d001e1c14139800512e225bc18e83bd04aa0f4205fc0bf0a56149c0eb84530a0a0bcc44c822f05d60b0c16080f7071e0ba42b740bf984625a418b8bf7163e0e6c00583f91966064c66382fd081e084c20987051a7e35fc1f485b5122636cc39481fb174a00ec5d684f905ae0a641e583050c6a01946918d370362162c6c884ad0b2e171c0aa825c817b16d448982510a16149c141803b06f609ba001c00f0ce625a4394897112de009c01c896d000a0c7413983bd017a238424a88ed06a216d448983f3116e0bcc17382eb0006)) (q (ReplayFast.packedGroup 6 0x25ba02bc223009501564b989290b9d011e023818c80a70bf428b404d9b2225bc6d48dab1b42368c2678d95076e04e2025c4150a42012a023c50f02d100de2168046806b00dc01a404b87d206c421485fb008f00dc6d48035823e0b2c01a403d834a366a005c00b07f100e600583f6806f376c16940359bb60f92019c85f061d005600a896a8063044c197402f8b9625b2015c06100ad00762e685bc8037063416840118e52147400d400d801a25c2007ccb300390036007891b001a0d5c0088003005625cc33982670e0e00c4057402b801a0d444b7400f92da0034001896f06a20d541a181f712e600ac13284a9007a003a015c00d12de25b41aa8353061625bc006835112e6244c4b685b906860d541ab80030f2211541a3810f005600bc25884ab0e0e041c2d682ec805f00344b7835106ae00bc0018973122600e2017c00d12de0d444b980030f220d1c017886500661f443e580350b5a16cc2cf847c806b000c4b6896f0b7200341a889730f2200bc1ab83430066244c01a826680570044006896f005609b44b6831d03ee000c1a88355038e0c3c22a810f12e61e441a3811312260d0c07a83f306ae00dc25b84b10956059408381730b5a16dc307844b01f900de001896f001a0d444b9879106ae244c023800312da25bc2dc800d06a225cc3c8834706aa1154087802f10ca0d5c489826706861f2c3d180370069011e0198039903e20a410f40378b5a16cc2cf812b0dca028a01ac93d127607843e88003068e219448983570b6e00d450f859f0dbe1bc434d837f014e031c0f64035800624f449d81e10f9a244c01a85e30e06172201ac7cb10ca028c0ef86d7015900ae001800d12de0d444b98343001f258c10380ee801b003c02d800f12de115c0068003005600bc007896f02260fcc002876100221e4431082ff006e10d42588035059900de01b82430c1500de00184350ec2044c4b783f3000a188401c80f5123600dc23b8386807314a42cf803588a60f6a015c00f12de0fcc008897303ca115c13681cc801b1c1c015800f12de000c006845712e61e441a385ad0b66167c01c84b10a8500ae008800f12de003422b805b02260fcc00280350056090c305402b80061e444b782ff12e6244c4b685b900661f441768003068e25b44b785b910e6167c00a802a80730044007896f0006115c017805b0f22044c1f980f5006e090c305403790ca25bc01987cb0146077c0a581170896034a01ac00f12de000c006897302260fcc17f8913000a25b42dc84b10956081c22982ec80571f2c3e88913053e0b3c0f080371121005649e8731073900364b7896d001e0044220800d006a13f2006c00f002a25bc1f9801103ca090c4b68441073e003c08980050b7203d401780030f22099423d820d068e0034383802a806b11ec22c401592de044c119400d80062194135826d002211ec4b6827d12de0fcc18e83c90b5a0cb42cf8455012e043c006810700ee12c42b6814702960052015c003006a12c42558207005500d614f8003068e219401987d10f960a8c176854710e606dc0dd859f0b8500ae22982ec801f00440078003086a258c38285b5093200e44b783f3000610d448d89630e0a16d424c814900560dc41d4836d098a114c01a86108057000c0158576807325cc2298030806b177c343400f802200d44b6800f04e6000c4b68963077a25bc18e853307a20494049403592da25bc1f989630e0a16d424c88b7002200ac4b9803512da00ac3c8897300060d1c4b18039040e11ba01cc9630e0a076a01ac66d044a026c0d9402b92de16e41f98963116e16d4382839f053e02b401a896f073e258c2da87050b7209f4056829f0882000c3c8847b07620d1c02b802a806b19b4298809b01aa16044b783f30b6a0e7c0a28567097900ce43287c6806325bc00187df0b6a246c22681f0805f000c3208576805712644b188b70a7a114c24f85d28023000c4b48011005600cc017896f07e60d440188113048a001417080ba806725cc4948628805f02c42bb8002805700444b48003005600cc015896f12da0d440188113048a0b8412f851d04fa000c43289690e52199c026862d0af614ec383802f096500ce18384b10a52051a018c969002214744b187050e52199c1ce402b816225b2008c969006200444b480310e5225bc1f98667000600d43c8878d0f1e00ac3c8831d0a56149c0488033098d00ae230814705c208942a884b712e607dc254802b040e16fa01ac96f006200d44b48729000613fc43286670e0e1474213848b0a7214ec29f841f0d7e04a2008c51d12da246c394800309fe219402682990a7214ec29f85bb0022074c14a403592d21ca400184ff07e6199c12d80350a56149c2948159012200ca01ac46107ae0a1c4b9849b01660e9c2fb8963078a1852019c28112e624a4229836a806325bc1f989690cce000c0468031006625cc4948913006a173c1ab88730072000c3c88509093a19fc11280a9080e258c09681250dbe16d4254809b033500e63838599015d00d6058896c806700c44b7803302260b8412f8969000600d405a86250a760e6201ac0b112d900ce019803112c622dc3b0867a806702c44b64031811a0c32017c969054a0312016c0ff06b5009e4b9897112de0d442b282690129008e4b480f500dd006e255857d0af100664b48bf7062e) (ReplayFast.packedGroup 6 0x17bc6118649001e32ec073896b009625a44b98929003e340c68582fd062e2fdc0058403081e196469f8db31afe014c6c8805680a725a4025896b12ce01f40088518809b259c4b5897312d2012c28e8105091e11bc02d404b92ce25ac0018964808b138c1cb403f92ca2e9401f403b807625c201ec51d045100ee01e803b12ce01ac2e6823b12dd00f601d83bb12dd00ee4b2896f12ce25ac383825512e6244c00385b1076a1474017803b12d2012c07a83fb12ce112c022403b92ce00ec00183fb000e01ec01e403b800600ec4b1404b800600ec4b1403f899a0bc201ec96512e624a42d889710a3a1ca427f886504ca044c0a3803f03561ed43dd80c50c861d742fb8182800f001c4b840379a06088c00d403581ce25b4111804a800f25ac003896700062592009c90b116a0c9a003c96f002625ac0368963000e00dc03d82fd198e25cc19a8b0b06822e440c683cb007234fc6598965174a044c26683f3032e188c3038403081e00f44b68d03044609cc4b382130e0e244c18b8db305fe01c403f8d7f17c20194124806107d2014c362804d17ee187c30e800f1a16018c0d88035087a0f9c1f08c2280a708d42e48135079211ac2c6404d80ea112c0df403d8ec2022c041804c806f001c4b2848112dd006e21e8036800f25bc036896312ca044c4b580070e52147427f8573002625cc1f989671226123c17f8105028e219431684b10afe0c1c2298107127a24ec02f85ad0f2216dc2f18059048e22bc4528100800f25bc6598b1f00da2e44585852f12c625942668bf912d22e9406f8cbb031a0d041e5801b0c0e065412785150072100c205841112d6147469f801312e6112c1f980f512ce15dc03e8db305fe088c6bf8045198e003c082805300c20fa45f08c23000e00f403181b1006a10f4681864701090116489811304ca083c2c185f7091a0d14022404d92e60614026407b92e609941f8807b093a25b41ab8088811725cc044c9110c71020e1ab80050ca1007e4b987df003e0d3a03fc66117c2092202fc4ff0e520a642bf8573028e12c4008805f12e624a408285f712ce244c24784690676119c083893d0bc616b4072815c80f70ce413283f100e101b64b5896500da000c4b34071843a127404e80a10b4901b64b5870d002625cc28e810500da1ca40fd846f040e259a036c01312e625ac236810500da25a44b9896f00d2041c103896680db004c4b9805d12d500de0318061036206e401b40678592019a01dc70d12e6244c2da825500d6081c1da803a80d32594089870d0bd216ac1d980db02ee144202ec96705621374038404592de09041ff838e804b09cc242401f8e0e120c057401380d2259c4b58965008a007c383801312de25c403d83f3147223b4012805d09ce258c25085af08de032c1d0867f01821e440f38107089212d40ea814280d301141a58970808b259c4b5801f00260a24022897106a225ba022c3b908a225c402288ed01150116074896e803f25bc00f896712d61c1c022806900fe13dc036407f8a3a25aa036c96d011213a442b809880d325c400f834b06ca25ba022c00312c900be034807f0c05007e4b3801312d625c400f802f01062364476851d011a2594047896f12ca085438382550aee09f403682570aae0fcc119805d04321444210826b00e21a242498045069a0c3a047c96712d61c1c12a896f00fa219422080f506e60b84037857d095605ba046c35112dd020e00f896712e200bc2bb827d03b225ba039c07d081100be4b3896b0006259200fc96f12d2004c017827d011e25c41a8837d12ce0644041808d12d6199c383896504aa155c1b983f304660b841358059064a01cc476848f00e204141ee801f12ce25a44b5866700261b94248801100dd007e0a1814b03aa011425a834d020e0c5400f837e80e725c4039808f92ce25ac0018964811b14744b5402f92ce25c40178475052e03a44b7408b8b6616dc06c84bf141e0e92037c46702161d7407c401380de259c4b5896500ba004c0018071820a16fa02ec2070005005e28684a4802725bc00b896512e2044c037896712d6004c1a8896507e6110400186730e0e244c017810508b2119428684bb0bf2148c2c9401392e201bc4b5896700ba259c037802f002e25c41a8827d04ae108403689650226097c17080f507e625ac0018059042a0864009855704660c54022855280bb0d444b281130a3a1554315401792de01bc4b3896b12d219cc383891309ae25c44b3806f12ca25ac017827d0106000c089823304d6155c45c835105c20fcc4b486730e0e016400b832500ba08140bd808a80bb0aac0228585069a0174084827d087e0cd40f1807104720b8a045c31504c5016638386430a3a01642f0408992da215c0684083883a10bc28f40598f96077c13885c0807b25942668b0b06822e940238b1f00b214bc2ac8c0107220f340078cc71966342c6868d03007a001a017c96d09d200ba03dc34b06c901ce4b3857704fa03a44b7406f92e20a24074896e80db10741bb406b8a4a258a031c2230a4101861118414805f25b4044802e807b00f45c8405f8a3a1ca4279404b9a06342c69f804a80670d34019405b8e5213d202ccb0b0565013648883ae807b1d8445b867a806b157401a40378aba00d42a78d7f00b200da01acd83007a016c026803480b73644216405983fe))) (q (q (ReplayFast.packedGroup 5 0x126a005c34302fd001e4b2896b0006259a002c007001600144b5896712ca25c44b7819d033e1c1c12a8584800b25c44b58973000a259c38380070b620044025896b12e625bc4b28031001d004600885b312261e3c00b401192d614744b2800712ce25ac025800b12e6004c48980050b66020403c87070b6221942e482cf002e00542db84b103c20d5c200400592ca25ac002897112de002c003819d033e259c38382550b09001602589670aee0014025896b12e6003e02e8962800b25cc4b2896f05fe25c408983f3000a1e442fb8583002100164b78971000a0d4c003804112e600644b3896b0e0e00ec025800b003e02bc68182fd198e32cc585834112ca2e9402383cb007213345c881970c46181c201840f042624f417f80131afe34fc6d98d91184618d42f7806517c2014465d800f1a16088c1398035003636846d185c70b2e0f9c455825304362c7c28e8073066a00ca008c9671226012c4b5851d040e14242d683db01ca1e4c039400592e600644b3896b0e0e001c01d804b001625bc00f80af1a060bf46638cb316160d044b28ba5008e0f2c01c84cd1722065c31186070806103c10982ff122635fc4b8811307e603d469f8db31b2216c40028c2317c218d402885ef00ca32ec0078d0b044600d422583870036368c1ca83e7115605ac1f0803f17f201f400882a100dd007e4b282ff122604144b8811307e603d438384a1116e007c1ab83c50042059c015817707250086250810502ba081c03486e50255007e4b2897102260fcc2d88385027e1444015814b08de12ba00cc97312ce2594025896b12de244c082897102260fcc00580f50e0e001c2d88267007a0d5c4398021055a00142248605005e060c26887650782217c012400b8096259c2bb897112ce25a4003800b12de25ac38380190b62011413b801f09ae09fc043401f92ca002c4b7896712d61c1c12a82e106e625a402584d1140e0044259401992ca25bc025896b000e002c4b489670e0e16c4082825506e60b8400c844908ca011408c4019800e259c4b58969001609dc4b7870712ca09541b982e1122610142d88465008a18142688183140e1d943ae82710719002e4b4804b12ce25ac38380070b6225cc005896d10ae13a402a8647030a24542a580b70601002e4b8896b0a3a25a4025896b0076259c4b2804d12c6014c0188d8f174a2c2c5c881970682011c26686231846192400789731252007c6818d0b1b6632cc66383cb015600642f78cbb01ce0bf418b8bf70016100c20786591a7e00dc1f383e117c200fa029ccb30076331c585834112ca2e9402383cb0156259c0268b91032e258c26686230032) (ReplayFast.packedGroup 3 0xe00189668023259c00889630a9a25b2008c00512de25c4003824512c9003e4b2800512de25c4003824512c6096c4b587290a3a1c3423880290285002e002800b000e01244b8400b92ca25c44b78005000e07a4005896d02260a2c4b1400b92d6259c4b7800712ca008c4b4896d000a1c1c274800f033a25c41a881a10016258a007c965090225ba005c5b1055d001e4b3800b0aee001a005c00512e2096c147896512de00144b8800b000a25c44b2825b12e625bc003896b001e258c1f982070ce6019c03589630b6a244c4b8851d0e0e19cc00286e5050600742b485f7035a0f1425f82cf057e09ea007c97107e6)) (q (ReplayFast.packedGroup 2 0x13c2e68113025a1474001896303821c344b382790b6a0d840a1814b02061c840ea800112ce05fc12d88d911da02b40044001804e175c07686110002096445b827f0392219414e802b044e068c1ba809b014a14d406a87c10aea03fc0168077119206d402181a7038a04f4331400992c60de4054866f0011) (ReplayFast.packedGroup 1 0x12ce2594000800d12d50006008896f000e25c41a8800f12d21104005800512ca0fcc2c480f5028a07a41af896b0486)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4600400a00000004000a000000004000000088000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4600400a00000004000a000000004000000088000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600400a00000004000a000000004000000088000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 91, 122, 157, 159, 174, 205, 207, 218, 229, 230, 234] 0x4600400a00000004000a000000004000000088000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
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

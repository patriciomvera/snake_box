import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1c5)) (.fork (leaf 0x1aa1642a853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629c51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219431825) (leaf 0x105603262))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xba1542681d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x6a054)) (.fork (leaf 0x10f18d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ce1dc33827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdfdb824c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1922a444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb9d6c236)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x133836))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xce19431823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc9d8c240)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1aa1742a815) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5d64234)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1a432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f821) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe25bd24e)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21642a819) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1131e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1131ed)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e1dd)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe75c738c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1aa15429815) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438841) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11a804)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xda1a432845) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14227c1081f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x13e25c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21642a819) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbcd722e2)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1a433863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21a432849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19231c62889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x124898)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x12620c09803)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c436869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c658c7)) (.fork (leaf 0x104159) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5602c)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe619c31823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x122814)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x108153) (leaf 0x1298a2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xaa14c22815) (leaf 0x12a824))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61b435863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xca18c22825) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xe618c29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc35867) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101d9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107131) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19623445883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbbd702de)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c2344678c9)) (.fork (leaf 0xd619431843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x19222424809)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x104147) (leaf 0xcad8e240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb6d66234)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b432825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11518f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd219c32849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe2dbe37a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea1942a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1181dd)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c678cb)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe7dc838e)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215422815) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15a29416825)) (.fork (leaf 0x13e2644b893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea39452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13583a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12781e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbdd742e6)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678c7)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43d86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232462889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021c436831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742681d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce19c31827) (leaf 0x110619268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235462895)) (.fork (leaf 0xe61ac31823) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x104169) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb0d5a2b2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f871) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe9dcc252)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xba15429815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c871) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb255d2b8)) (leaf 0x1662ac51883)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea19431845) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd259d338)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x72064)) (.fork (leaf 0x11318d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdfdb836e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba56d236)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66851)) (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101147) (leaf 0xca58d240)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea15422815) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x116a2b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6565234)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4346)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e859) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11218f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe2dbe24e)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdcdb2362)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde13c1780f)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1141dd)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1642a815) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d416825)) (.fork (leaf 0x117195) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de33c6584f)) (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da39462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc4d82302)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0x1962ac45883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbd5732e4)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219c31847) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xe619431843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c63867)) (.fork (leaf 0xf61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212423809) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c678c7)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x104151) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb8569236)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14620c11803)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc8589310)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678cb)) (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x5702e)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea394718c5)) (.fork (leaf 0xe21bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x102169) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438861) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239462865)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141d9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe05b9370)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15623c45883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbc5712e0)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619431823) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1aa15422815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124818)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x11620c05803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437851) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a3144684d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe619c31843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcf597242)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x103153) (leaf 0x129822)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd55a3246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e43b839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12789e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15a2444688b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0xfa1b43584d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11d80a)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xf21d42a835) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xce19431843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x120890)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5d03a)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1bc33827) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x1c61cc35863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x107169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0xea5cd252)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec12d442d893a129405884d504d5109e51d81850a860ca21e1c383078510560c284c2882727bc4e94411947a05e4148440f8eb61d7c1e4440d844e0b52205c811114110264548aef114d101e50688a0880b07ec51d4401801226d45048a2887ff275452443fb925624b412f43f990c2217c13843f7941a29221fac6b914690fce2e2858c87e323dc47f8a54879b171c51e43c991620f221e5c8df11b229521e4c8b504e10f1635e8a3487870e0412d43c1947a17140568286874f0494093826a874b2aac3c443a1947a0a4454a828c873f02b451e439b87de0fb412d4399889e23421cac3cf07aa09aa1c8cec91db10cae1958d20871b0cac68f438b865634721c4c32b1a350e1e1958d1885c30b84617437985c230b21bbc2e118550dd61708c2886e70b846134315862a30821b8c315183d0dbe18a8c1c86db0c5460d436b862a306218bc31718050da618b8c0086cf0c5c5ff4365862e2ff21b1c31717f50d860058bf286470c8c5d0435f86462e7a1aec32317390d5e1918b9a86230c445c0431986322dc21a8c31916dd0c6e18d8b6285f70c6c5b042f796a60bdc17d8b44869f0bdc5a0434d946619321a5ca2f0c7d01265168048868f233457a88d0866f23a447e88d0866b2914506881312e90cc647e88ca865f1b9c3748a54865b0a0c33e8670823b047451b432b9a2a000468b432983ee28ea193c09501150c961d5804f07650c765bc8b7b014b1a1c0528a40862f2fdc1428bf8862b305460b81879476061c51e430f980a2a3460342f9986230cc0ddc1bb14750b8661182a318490b6e5f18be1176e2a1c5dc400b974a002c190832317ba0b6c5c88ba11762002c191831117ba0b6c5ef8bc5178e2edc5dc8bad173e0c945c742db979e2f345c38a7f1711002e193832906462e8c1908b95063a2e1418c8b77062e0b8417c830f062a0b6c0058ed71daa2c1a005c00b16290b6e16d8b22862b0c54596430f861e2cea17cc2f916950b861708b5a862f0c5c5b44329974a2ed2193c32306420c445e48bcb176e2ee45d28bb117422e4c192cb8116f229e45bd42f785ee2cbc1408b3085ef0bdc5994323972e0a7c5cc432186220c745c1431186420c8c18882fb05ee2d545ab8b4f16862d1459f8b33032e2cc2191c31b16c90c8618c8b72863b0c7418d831716cd0c7618c8b7486372d740018b5e86332dac1418b6c862f0b841888b5885c30be41708b4885f30c3c17c8b38861f0c541878b2a862b0c5418b8ed51da62c1218bc00b16250c5616d8b2086230b8417d8b4685c30be41708b3685f30c3c17c8b28861f0c3c1888ed31da22c0a188c00b16210c3e16d8b1e85f70b8417b8b3485c30be41708b2685f30be417d8ed11d9e2c0217dc00b161d0be616d8b1c85ef0b8459282f705f23b347658afc85f3002c58542f785b62c62170c2e105ee3b3c7668afe85ef002c58642e196360b6e5188b16801728b4584400980122b4400542d980122b3c00542c380122b3400542bf80122b2c00542bb80122afc005400780122abc0054005800a299400342a3800a298c003429f800a29840034003800a297c00340018002297400142858002296c00142838002296400142818002295c0014271946628bc528426b946228b4527425f945e28cc526425b945a28c45254257801628ac0044255944e002a129ca2500150926510800a848f26fc005423d922a002a11dc7eb000508963f4800284471f9c00142218fba002a10fc7db001508663ec800a84071cc400341f58e4e001a0f9c705000507c6381800283d71c0400141e98dfe000a0f3c6fd00050756350800683a31a6c00341cf8d32001a0e6c66f0005072e33680028393199c00341c78cc6001a0e2c65d000d06de32d8006834f1964003419b8cae001a0ccc6270005065e3118002832b001c31080048327001c30f80048323001c30e8004831f001c30d8004831b001c30c80048317001c30b80048313000c30a80008307000c309800082fb000c308800082ef000c307800082e3000c306800082df000c305800082d70024303800a82bf0024302800a82ab0024301800a82a30024300800a829f00242fe800a829b17bc004414b8ba60022098c5cd001104862af80088227156c004411188aa0022087c379000904361bb800482130dd4002410786e6001207bc3710009039e1b7800481c30db400240cb86d60012064c3690009031e1b38004818b0cac00040c386520002060c325000102fe1908000817b0c6c00440bb862e002205cc315001102de0cd8004816b066400240b3832e0012058c1950009028e0c980048113063c0024087831a0012042c18b0009020e0c480048103032c002407f8192001203ec0c7000901ee062800480f3030c00240778182001203ac0bf000901ce05e800480e302ec002406f81720012036c089000101ae043800080d30214000406781060002032c07f0001018e03c800480ab01dc002405180ea0012027c073000901360378004806301b4002402f80d60012016c069000900ae0178000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x28e2356c74f14711a9e3a88a388d4b0b6451146a393b22922350c00914511a7e4e88a488d3b1eac51f469b93b6292234cc9d714911a5e4e98a488237046c51b4119823228da2c7c58f14911a561688a3e85a70b4c51f46878da628da341c2830ce11a063678a368cff1b5451b467b8f5a28fa337c6d1146d0d9e3d38a3e86bb1e8c51f431b86ce0d745f58bed17c62f8416d866f06ba2fac16d8be117c62fb43718bcf17a62ef45d2831a8cdf28d40968bcd17a62ef45d2831a86bb0d74337867b06ba2e9418d8bbf174e0d5c30882f906a20bec311834f167a29ac59f467b86ba2ee45de8ba5063519be5db8bbd174a0c6a336cce50bee338a335cdd90aea376a334ca3f0f7616220edc1db1471199e4708346880f0d6c1ac8407148919963b283c88cc7204c2034661947606d40bf83288cbf232c57988d08c5f291c317851c8cbb28ec0bc82050401196e233825a823f047c51b465980aa09aa311c62316a10d7e1af8e9c8caf0d7c74d435d86ba2f6217cc2f916f918463088b8a8ca7010403183ac8bff0a6414b826b068217fc1d9464f84f22a3c13e43d79b120f5c6c5464d9bb222dc6ed464b920228da322c3ab01ce0eb2321c00504d518fe67d830719f118f66638ca3195518ee6c488631b1518d651a80fb150203e2319c8e311ba0df41d546318f6a1e92317c835119515164db8545148918b60c284ca8c570ecc53483ae8c530d1420d4627868a2902030c0610c9628da312ca4708e6145e2a183f283ff07fc51d43f38a3e2adc28b43618796234218ec3450b6a127218bc8b3115e295218ac3f314910c4e1a084d509410c4651a810314d203fa183c30706220c4c51d43118f9a28da183ca3f060e28f2187c42f116e2902170c4630a521272005c30f0c4a0b8418a831918260c5c0058ba506222eb41b082db1781002e1b082db063a2f145ed800b17e918960d88c3c861f31446278625187e0c3c62046258632303c1b8837906d306c461d431986d218941ae8bdb06320c745e3462597e20d745eb8bcd179e2fbc5f18a8917c10d7618c8bc3174a0c6e17b8ba886330bdc1888bae85ef0d74312862706320c6c31182f68c4f0be45bf46258c222e32311c623146e2d343258b4e8c472d340308b4e8c43341c0038d088c3f35140028d468c3b354c41a8d548b4f382c4818e08892739b42668e6e86bf0d7c74c85a71d2d0d7e2498a4886473ae416c8eba86433b040048ec2863b0c445d983230c220c845c8431186be0c7417c8310863b18445c742f996f20c7451a80a116f506c661881b118620be451f873b186506c651c8c330362291a30dcd37102a34e230cc29904f2185e04e80991482238451a4287850e28f230ac25f1062232a309c45b08590ae665b82b9197118465c380af17110b8e5f08be30de61bc413841fb9b06365c6cc8d891b1635f455d8d7483ef338c1718ce4810b28ec0fb808503f5183e138860d853e09aa275ce5109d6394a305c187015e0a1a304c3e707ba09aa303c04107ce0eb2302c9d114910a461488a3c8c07020403d82768b27164c52446018ea628e20ddc1bb0e7628fa2ffc295052e0a6c13583d90bca294a2fec2290456096a2fcc3b3064a129424e810d0bf117ee4f4891d13b517e6058826a8bef1efc1788a388193032413545f58a4a14bc52945f1902622aa2f7ca7b04f517b651c8163040a07822f5c29702c609f22f3c3a704d600fc08245e58a4a0f6c1d9406180c228ea2ecc52b08ca12722ebc4d509ae09aa2eac0d501ae096a2e9c47d08f6096a2e8ca410ff623744f485cc839f28dc36881cf0d9d173e1ca83ac8b9b224c52045c9852e0a3a043c287051a021c2dfc29904d516ce16f82f50f4916be72889891ca516ae45e88bf04e114b613b8a7504f513362968a46898f133454984c68b3f23e44828a54855332dc1548cb88b2336bc43c8db08b171d843b38a548b1328fc39b87730f49161e5068a45084e28f22c2c82d04bd124e74b8e99092627c45204579948a150428e45778f761e922bac8bb117209c22b3c5b50835159654881fc8ac3262c4c78a548abf31b4641455d996e0a7465c455b91562b7445245598d2610222abc46308a1154e2a185368983239426042cd859a28fa278c4f114a5153e4bc8aed12f9153639b870f0e0d14e652385171586146a29bc517148d143674082bf1d05137647284dc8a1720a446945079ca2394c4ca899704e114164098a0d1141140651b81238616048a27ec123146d13ee4808408815f02bc34a8a3689ef36ac6e044e39c2a0aec70b44bd9d4612f2270cabd0b29137e231858e89bb20a446944db8f5228fa260c829119d0b0e1618eac897b0b0c75544bb9306260452a44b79412280c52a44ab88ba12aa257c97b14890b3e51f82cf154a0b2a256ca090f9628a2244ca0d091112ae52485c508a112a672884d91ca5124e74b85b71d31122640988a085873a9c1618ea888ff1dd43b9825e88ef28d43dd86b488eb20a4226445991fa22a2100c2011475115e5028a0b14a91156406885288a329241168450854332dc1508cb888a721545788852886f28d43dd843688a316942ca444f948a0fec19a42cb859628fa226c8fd11a9112e16185d8815f02bc51e42d5947e0c2416a4447923a0cd221fc2d5147d10e62c88a48886f28d447286b486ff116c28e437b86fe)) (q (ReplayFast.packedGroup 6 0xe40de86b68eb7027c5204759924a249c12f472391c6110c520472191c623744708a350a62010c1d64103946a040c53b80fc86df14a41be851c86af1bfc3958cc30e060cac66b83570c3a1cc4657836f1ad61c1439d8cc50c42365438384f719b6369c6dd836506ea35b46c08d971b5236f43a08dd30e9237943a58df50e9e0e2c3ab8e29058638dc1b88e490642396425e86110e311c567188e428713389470083888e2737746f747119b6a373a385cdb51b911c1e6c78da286a30d446bc47059aca35e2310cd651afd0dbe310836e8c3b188430e4703997a334a380ccbd19b1183e3078ca68dff324465346fd992232b21b9c373190506c60d88c5e8df7311462f46f983623162345cc4518b119c633887151bbd19c630d87131b95186e30d87111b6d186e1c3870b1b490e1e1b687071b210db61a887051af50d4630d835106da0e1c695461b8c36359a1a8c67106a21c0c67546718caa1c0466a46558c621bfc65f46318c1e1bf4654460f8c1e1bec649460f86e61be4642437386d60dcc637436b83620dac62d43278506004c1cd832683630d8c0d88c4680b706e451f81a5037e18c451c4033801e0034140805b06f600ca1f3c3e710d221c41ee860e8ca319e414187710d2619c22a6c285124e1dcc2a645e98fae1a2a2aac9130ca914364dc872289ff26e44d84493943a19421f5c55509fd0e462f483ea85ef0bdc39042fb85ee2f4c17d850d17d10d8e17b836307222f521afc49306bd188e311835e8e3b124c38e47578c461c723aace4f1cbd1d4e7268e5e8ea3393c72e474f9c9a39723a6ce2b1c791d2e7158e3a8e9337e41c647479bae37aa3a2cdd51bd51d066eb8de88e7f37546f4473d9b56370a39dcd851b351cd66c38d9a8e67361c6ce473186ee35c2195ccdf06551cbe670832a8e5b32d4664472b99663322394ccb519951c9e6458c9c8017002c63d4725801631e2390cbd306c50bde39082f717551c865d38bbe86433ac419043799d5e0c821b8ceb11d690da67578eb486330c64631434f86323182005c3190016319218dc34f18910c66390836906f20dc418d831918211c861a78c4c8e3f0d3c62543219d660c82161cea505850d7e74a835e8e3b3a4c1af46579d22195a38cce8f0cad124e73584928c4739a424946119cca188a2d3ce630c210e36703838c871738141c544e39c06138c2d38e0e89c7138c70d47159b8e1c4e6d987119b421c2e6c687079aee1c1630d8d6286ef34cc1bb43759a620dd21b7cd2f06dd187e696836e8c3b34a41b6461b870e187430f8d270c3634ea30fc61f1a91187630e8d56865733d4195436599e20d921abccef06ad18fe67683568c4333a41a843878e060e1c3108ce70c7e33f2310c6211a151c0e668870199761bfe65286fd991e1bee64086f998d60dce62b836b8362310a1b1cbe705f506c628681b106e60dac6048be506c506c60d88c348a1b2f441c8cba717750be659f82f886472cf417c432187220c841918ebe86430c847634391872214341918ebc8a1b0c8476244938a1a39fc2498e748a1b143474446238c4639f42498e728c47143474346118c2239ec2498e708c231434742438d871a169c709438d89c6387a1c5c38b0b4e38421c5c4e31c390e261c485a71c190e262718e1886ef0ddc1c4861b1a850e2630f8d5086ef18746af437586ea0ddc30d8d4086ef187c6a743758c3a35721b7c36f06ea186c69f43758c3e35321b7c61d1ab50db61b6836f0c3634f21b7c61f1a950db630e8d5886570cac1b6863f1a090db63108d1286cb0e341b2863f1a050d963108d1086af0e2c1ab863f1a010d5e3108d0e86a30e241a8863f19fd0d463108d0c869f0d3c1bb831b181a0dba1a7c1b118710bee17d837506da0d9460542fb836230da17cc3570c220be41a882fb069e188a31cc639008a28d2379ce770a8a39e2199cdff1bfa0ccc6fe84431bfd0cce4718a40819300041d9832501920cca374c5a50b72275a2e3c5c50b8e17c45224087810e28f20a9c285036a05fc0a946e785ba05a413d46e1800220c440787ec8cef0a0c33b86708c4f27ac4f989ef0c4e1292045c283019e02b404545ef852e058c2f785ea8bf717ec52445c9947a05e42e446df850a06cc0c081528dbb0a0c33844ad941a291450784151479002600484ac870b0e1419846db860e1f3a206ca3f05be10321f9c3f3148d0b463b5832c83bf28fc1668a9b05a1077651c81dd1516077a066c29f019916562ca8a488b1b163452445978b2e2922261c4c314891b663ac8a388837106c52046d780021fb236ac97714891b4e4bf8a448da3001441246cf92ea29122f9c97d14890b6616c85f281ff03fc51a46b58d6a28d2366c7a9147d1b263d28a3e8d8b22545204401920a1002361c18714661c7235fc00106651af6142815288331064520441d883a290220fc41f1481108e2118a408843108452046bb85461cd235cc283011503e607c8a348207040c51a40fb81f628d207ec0fd146904060808a348d6f0a0401941fd83fa28ea262c4c51489132e2658a4489931324522419d854606720fcc1f9147507660ec8a388d67077c51c41e183c228e228fc51f148d146628c8a468a3b1474523451b8a36291a18fc2850e0d0a2e1458a3c851b0a3451e4289851228f2003c007063d0a3e1478a3c8a43148452346b18eaa) (q (ReplayFast.packedGroup 6 0x1d6c49e49559562107a4a9c54b06dd254652285430985253e522854309951396272898914892516017826a82330464540811a928302bc450493d8e46237420f493791fa228249ac831107524c614a829b0e4623741e582bf0a52294c2ff83df126515de51f87b90aed1e8e0bb816f126228fa050c0a10f45076e51c853103b524ce3d6803f0bfd24c63da87b90d91235e46b8a3a925f150c51d41db8086076a2e7c37d0b9d24a601f8882924b000c1384923868a17e2408c8110dad246e19888fd123320cc30a4917947a0a3c53e828a83fb28ec0fe8a6f03fd24560ad891385da09d2482c8e51199240e22087da91ff058424e47f386921fcc20d48f9946a00fc220810091ef110446048f383761472478c2f504e923b601f83ac8f7f1efc3dd80f9007e28d2089c1110226294a475c30b147923a647e85f091af014c467c30b065110de51a8637086d232648e88c7941a2772462cd751b26365431d8d610e09230e52488050d3103ee07d807701f923061a28529075522fe41488e5119d22f613a80a304f104a6094812b14a5137e52485a309bd22ee294831c917301f403b8272835728e40b4803b0356076a432c2db06c6215c5e643a987522adc1d8483b920e232a415c2a304e10c8e191883a8feb1bcc415474986461fd2311c3230c450cce19987488713219419983888b4f0c8c2d344e38666138a38fc6f30e3d18763fd861c8c3f1fec30f43758ff60dd2398c7fb0e610d3e379834e86371bcc18d41b185f21bcc0d843198de60c6230dc2f90ff61bcc30d8dc886db1bcc3fd82f906d90d4617c86f30ff60d42307c6f305f2183a318c6f305f218c21c3c2f90de61fec1c38da28df30be437986f88cab0be4379865519a50dae37982f906d50d8e37982f906c50b6e37982f905b50d5e43287fb06460ccc1ab472780161c9a3abc3230ead0d7e191835e8e3b0c8c38e4611864618423a6c8650e991d2e432874a87170ccc1c5438d866637ec1c648af90ca389a452c8651c51103651f83050819228e52281c3830a0a3a0e0c1c10386096a44ec51d153e14823c7c55d19891e363c7878d04e103fe0808a6701fd180651c86d915be1802100c1f9153a08020ecca3900860bb40ec43e79b120f9c6c5468591c21a1244dc0390f59226665b82b71971225e1ea803f07612256520809f0b6a10620efca3f05be077a449cbe30dc62f82447ca3f03720c0c1694695947e0c14069869486e70be43798c5506e5221e39188d28b9b0f441e98a52882f23f446b40a58692105c05285cc910b20bc46e88cc910728d407e8a75020122065238531034a147243ec16910f921fe0c281fe90fb010c29a81e284831db451e8241087f0c0c21f476198ce20843b08a3890db0c8c72588370eaa1c74308886b85861c6425e886090bf29142a78813097626d436744e79312139c52247258f76027c51a400b8de61c944358c5310ce217c005486b869e002a433c821187d21965238e2108d2388a379cc0502da301a191c6f3148d0be643282f90c720c8a432ca390646011c17c48619d6e0c8242fc31b063115062a084c290b726944d1827090af2f8c0968be0806f00dc35b46818d0e069c34046858d0a1732428c5430a45213e51f81b906120b3a221c44311da2902423c03b0d6d2106087883f886a09aa3fcca3f06061fe241dce4b0eaa1fd441bce591cb612a471f8e448437319c10d8c6885f731cc17bcc550d150b6e17b82db05f520b624884ca905731541a78a3b18ea31dc4108c5d187e0c6a413cd691af92096633875d18d1208e72889a51ca5013607f804d01f52086633820d18d1207e349825e903b22d434888a6903738cc72245ab9bb216ac6ed481982d2128a40bc2310466096a407c0ab0199202602981f8900b28342e58a4489a3134c26841d19156074445048038e120c7a0a2cbe317c204fc0a2826a90030c7c12f47ff9ba237923fecde51be91fee69183491a491fe60dc82ca86b70d6c35f47f79c6e392472c430f861e09aa3fac7570c220b0c38c8369097a0de2268c4d114a51fc664a8caa8f2f1e5c52347ef879209c440388aa8fdb19e434147eb949208d43f4c5a90b1d1f9e34986828fcb061c36747e390de21b452a47e18a8a146a3efc5450a96214a3eec7f50dc11f6e298804307551f661458a9105191e6e2d1879a828f05240a38a5286bb0d7457186cc8faf28e429881690fae06bc0ed47d7947214c40b4833b0f86076a3e7c5f705ba1b323e6c79714751f0e0d4825a8a9f153c52247c186060b5a3dcc7390e6e097a22fc46108be096a3d8c15b033e1af23d6c3ad15660ec23d5c91f1242097a33dc1b9034a28e43da81bb0cf51e6648f87988b6f16dc2d186988f53096c2fe81528f4f26144c382708d1b1a3433b47a58372069451c81bb0aed1e8e0528a348f430c1c18186cc8f3f28e4104804103b9159651d856508091e762d4879b8b6e1a5a3ccc7f30dc11e5e28c8a9d0a41196e232865a8f2b0bf41868a528f2705a429a8345063a2b0424d479186721afa3c5ca410b52025c20d4789848a090c12d4787946a0bb404980fa8f0b00ec3b14783867a1afa3c0c30706060d723bfc7c90f621b323bec33b04b6057423682430ef705fc35e41d9947214d40b481d9152e076a3bcc205041209aa3bbc09f08351d8e1a285350755131e2638a448ebf) (ReplayFast.packedGroup 6 0x2a2c1a38619147904fe09f864d148112fe48088d087fb238446842fb946e047c53884fc849301bc0398278848f28d404c8310843b37840fbc8af1be2138a0f6c02100320d9c1838087015628f20a6c021003228f42df80ab0fb104ce633858b18d103c6633821d18d100a6014834681d704cc3718a3681831f6451e40bd80f6020413c407780ee01f413c4029948e185c391898f0ae215a42bf857b0bbe176c06081bb147600a403f807d022609e451a80bd01da049409e8a3701d6240432f40eb8a52241c41d899b106a294c1d5848d089500a62b4857f01e2178c060898f0b023a342b8857f0af603ac4c785e3199a05a461f88fd194600a2075c251199a07dc44c8c7d191a1c9c3fa8c8919321cb41958169187e0c6c62a8c5d147606ec30b8ba51bda29046d788e111ba28d45dc8d6110ca14a439882fb190e3254658863d19b60d941ba864d1b8a39845d280b91132007c0fb8c8d1b3e3a7c63e8a3d19461f640578075015603d451b8bcd0c5e152c2a18d75148a257407584fa81e3186451e40eb98ce31a441286648183178c66685db0bbe185c4c78169187e0c6c5d281f7191a15fc63e8ded0b023a342b885690af612fc33680c111fa18e42bf85690ae2185c2f1866d097e333451f898f02d230fc0b680eb0bee1a9c65182490052290451f816d04a217dc06683670db228f405780ab060e091c10f8a37051e1f2c51d8317030a03c2075c5690afe186451e40c1822628d45dc88650fea1bec17d8a3d1946322464380f519323254465865f005232bc31e88351b5e030466d89768183185c3368a3f148e14a47308dd902d205845dc8a351ac231f4646872711321cac0fb832b0e621c8c5d280b9003e367c74f80f902020eac07582510bee01b40608d7506ce096c492830700562f341478dc50c5e28ec62a81ed18ce2572089c72311c229041a2841881eb008400c85bf019a02ac32540f188122912075ca350f5a0eac07c848d04a20bac22585cc805339842bf85690c2e07dc01480f117722edc1f683ef119615c40758bb9176e232c41a865f0c2e1c8c2b4857f010210c41fe8279029a0bac07a83b10756291c2ef811281d7185c35788350042006451e85bf0c320efc06680eb015e1a1c33f830714760a3c030817f04b61d7c52344bf947e020403a84be8cdb28fc03e8071097f09e42fb882e81e32edc5dc807d01e209e21dfc021003e006425f41f78cda07dc51f40298cbe02e409f80291b62238451a83ed07de232c391898f077d12fe2df880e892b02bc4b743bf906a291c0b088c10072096a09fcdd9086a376a05cc021003e2f8c5f08145026628d44498a368053371432f8d6106362e9444c8c8d1b3e15fc63e8ded06c61fd437d82fb1912321c64c8c95195e18f46558cdb19820d9466b83750c7e35b430f8d690d0a0fb41f7865f119620d4391898f0af602e46ba8a47068a14a41df8028817337b432f857f07da0fbc4658835131e15c42c08e8d0ad215ec24a8d8b07c20f9441e8839148e177c2ed86170e4602e425f86170042007c43c866712e628d403e8071074e04fc4cf828c897f10641a244959ac222646468c7d06362e941b186fb05f6321c64a8cab1982335c31f861f1ad235f46e28d9f0fea322464c8caf0c7a336c1b283751ada1c9c395832b0e62360c39984f70e7e0ccc3a687231d3e364c6d38db91b9a37846f884e3115e38e44ab83890e261c2c38387050c3a1c0c37f8373179a05841a2886d04b638cc7178491092a39441d587510eae0b0c43084bd0e32184472c8e491c7e39044d086170e46238420c808104f21f1c03a84be934300e451a43bf877e0eca014ca4702c223041b7802904b5267e183866e8173020403a843104f2294c05c828c897f28f4146828b060a12fc479882e931f263c51e499d91fa197a4c7c5690afe008400c85bf04ee185c1a3495d987e0c6c62e82db05f6321c64a8cab1982335c31f861f1ada360439984f70e7e2574199836d0e161c4c1c48d691afa07ec6ca8da91b4e36f46dc8dd11b9a37946f08df51be20e2c4c7499b8a4a14f431747fd8ffa0e2a1f2cd8907ca362a1f0cd8b07c236224cccd891576362a4c8c7130711263e45284e30e9a22bc71c895692bb30fc51c83730dfe1c0c30e8705070e1c1c41283e692af38d4436482f86ce0c1c1464585905e161227cca4512ba13e2378ca3b0372255a096c12d0de228d207fc0ff1469262e268813d0286175a4c2c10904d525fe13a807904f525f66ec88411bb525ee6558cc092f328d45dc88648fef184445287f692ef0d941ba4685914a0e2c6fa8de51ba236f40fd8da8841300f410481e2855327bc34242a185520a84529480f874e203a2dfc2970b7d25d651a804305da03e24b9c8a9015e25be06682991479132e26180e1099525b601c83aa92d716d41a1861292d30b4c54182ca92cf240432f4965941a17ea4b0c72311ca0ea248cc15b03c513c67288e5309d613c23c6ccb70f1a32e2281c91911950ebe1d78ab10759101628485030809231e1fd88c68b9f14a42e749338a5224ca02ac04f00aa03e2314c72311c218a45204925819e034412d457d8b0615f44b044d989b213cc522826b132a24924b1c43d14a525860b08a3b02a628f2329c6450ca609aa4afc72311a125664528e36835328e40d481da92af152c194475b91ba)))) (q (q (ReplayFast.packedGroup 6 0x23f446946f38e3212f22a3c5470b9919c6480880e871316e44f4849c8647295c19142f99b3e2e94527880107121fec17c86f30ce237ba436ca5710d90dce5278ba506e51c1e6cf87068e7b367c39e44f79b3e13da0d8cba50361186e6cf8ba5149e200430d4351974a293c1a8460f974a293c3074631974a293c31846f9974a1be232acba5149e19521b5cba506d50b6e5d282da86af295c6cf83568abf293c2af4727949e1c9a005ca4f0016322c64f42c394ae0b0a25eca57097929ee6cf8da694f3293c6444a77949e321a539cd9f1b5129c60b485a5094d29be485864910a529ae40986d28b2f29242cb8aa90b1d29a650988a08887110c1d5438782d2169424e417582ea1af21b6ca4f1b3e2e941b6870714b20e1a435ca570e3a21aa42dc55d194102ce059827a89cb139414f885a94cb27a404f8a40855f0abc52947018e02187a531c907138d29860b089d294bf043c05b826a94bb1f645244a5b82d2274a52cc9991ae9295e52b8a451d3e284c7504a579d3e0bd4750463d996218f23cdc5a3149216e43cd8afb0d310ade1fa8ad507890a9e1538a3c85670adc159826a94a305743bd4a4f98fa08bc63f4a4d948e14c43cb478f947a328c657878e845f08bc51e4a4b867612862528a8f0941290e2df864e93f337844fc47f79bca1fda519c9591c9128c6418883304bd28be02383aa92db11044b64a25888228923e1c34505c117be0d787c284fb17bc13e4a2d8e061872515c6190b9f09ac01f85ce94530d1451440478c72011c51c4a298b461292513c3450765289601f83b484fb16fc135809d04f90a9665b82a519712066646855d192a25ea0d6c305035a0b9406985e305ad1bbe23185a510311bb65f18be10dde1bb452a4a23974a28dc5e7885706d52886299851a92f305840a94363974a0d8c4bc4a1f8b9636023fbc6af0fed20662958818943b1da43b5825e94370e5415685cc86c70d8c16d8893179d286632d882e942f1eec1b34a158a62146a507c1b90f8117ce2578aef0be50aa61a4834505510c4e1a08313151e1292504c26b068610b2501cd890c12362a500c61f1982335a415cd891056362a4ffc723068d27ee059826a93f307dc71949f780fa09aa154c2a9148127d60ae849c93e70444211407b883601ec211461f9002187a30ec8010c390d9640083648e5f2004397432b90020caa1b6c80106d90d464008350870f20041c3435790020d5a4f8c529148d1d2632d85290a450c8e71f8a4506ee392419187551c661d2471785af1cb10b2e51f83030595040e51f85e30ff100f651a803d020527b6523846f0a392766523845b00d714ac28e406780ce01ac14344cf830a133a26ec90709b914e62a585388827104c52449d782d20b7440b809704e927560b384d70945274e2da827489cb1394273826a88d311a452349d1879a171436a47f9947e223c54187f88ecb319c3b28c68939b36244388d8a8b43168416c49c9948a1b3c57b86d4938f237441488d4896338fc2588e4089b33944729899709b127164f488c8937f2374285481d903a1fba4dec7b30f7a29524ddc72311ba1f6a4dcc17102de246a077c00504e103b607680ef075526de1708529134926c614b827a934b02c425249a388fe23221dfc099077d15062a08a44934329140c289508a1723f4285499f85360a5452942fb81560bea375c1870dd519de347867693371dbc3b8825e848f28d4092824692c711244b1480199ca0bc467143198632315462e44d99ca2136472946eb8eb22002372c6e50dd609c205dc275017609da4c7caa304e524f646e8723127a03dc20d49778a520cec1d54415948a171420a47e994920e6c3f44973946a11040218634864f249419345578aae2922105c20b040e294a03bc26b0b7e0274028c077017a0924066402d805a01440fc47c1844e1f024b7c1f712d319346f0495d947e0b7c2ea82cc92af291422d480b879209c440588aa92a72404465491f9482108453d8422914b28fc1668a8505a51ca63948ca3195d1d3616f823505ad10fe51f81b9087d1b7e0b086de8e9707240e2867e86670ccc3a6438d871a1d3231fc38d0e95187e31f861e869f0d3c63a4319863231da3a6c8a50e990dde4528e3886eb0dd43fd83771ae51f1e1ba8d6e8b970dd46b6438b9bee0e2a17ac5cb14790bc61788a3905ea1f1c51a48c3946a049c4928100915f19f43f348a392a6291a44eca410b6a1dda44cc5c5118521f651e8a0d100a228a432c2ed10f91f7648f87dc8f9b1f34523477f8efe28fa430c76b0cfa1a0a1b7c36f148d1d7e1c1875e8c5b29142e2862c864f0034193403780b200da415c8690c1221c441544d989ea136241cc969147d08061008a3a905f2274523435d86ba28fa386c7690e1a1cdc18f4689814228bc34447618ec231a237dc71f0df5203e47088d0823f28dc055811e8feb283434d47d993de1a62239c47108e6096a3c1c76d0d2d17c614683a1148a284c2f8472d9492178c2c7471393d22922371c3c30d7d0ffe50683fe8db3291c1e185198a521462357cdf50715088e12f822311551a1e34984088d0b28d401c81008cdb1e0c12d46658c6e18e41d5446b88d611b412d464b91c223422fbc0d901b6096a2bdc3330e95068e21d8a52806f03440d180368ad316bc52244e387c20f9452940298afe15a44c780291472) (q (ReplayFast.packedGroup 6 0x1b3e1be854b0d9e23cc55946cf8d9e152c5598520892b22842ad88b709291b3e480865f11a21c8c3678019003600742e746cf868224042f188d111960e6449a883315fe21144258a3d045a16fc0e185a512f20cec451852d037a059c12d826b0506264c30c8a31079a16cc0f981e90d9d2c1651e85c51603061414341c3947a17140e14aff8f6a2874364497b845a28f2297cc9512f6187a224c52f08910bde37d82f714ed28ae1078006932710e4034808687330e64231481187f62042484c5e301a62bfa47dc1670a5a02dc2514181836a08dc0c089928e9302bc40a88a085f728dc09282fa87332c0448488fb146e23ac02f8a3d045a0e64092829901560efc08d88b7121a17c21ccc3410a9623ec51b837d11d628ac1cc88fb146e16841be854b019e1d22580c667146928ae51e822d0b420a5c20880ad0e9126b64d68520873328dc02f83a704d6047401f88fd0732192c391888290070a5c580471b8e36200a484c8fb0b06160451e857d145628dc56889089457199c51a49098676168412d48fb91f606ec45148fb91f62c142f185830ada15cc51548fb8ce228d225bc6cd13ba1f2425b46a59302260c46888fb121212ec4de86a4945728f42a58967120223441b7833b06821c8c0de81b504b6024c515876d160e0bc41b383070b92173c00c80a9010d2c1e3918619117a173a515c723147a1e042d9805b14552c161be854b0a422aca581c8fb06c128ae2e48a2a8e930cec3a489a9836a096a352c9a90d492c060b3852c95ff06e4184874c95fb118c2904af7841e08541354af38eda1ed43644af18d322bec34b44ef8f6e1b221b2ccc106c904d65f18be1026a13ba157c3e1055d2bbe137824f087113be05c84ef026d124e249834c95db02f413545458a8a291a511ca351772288a575cd970e7918ee31d8d6095d328e417681da92bb118c36c45ab831616aa2c7c5a5046a163a40bc81712b90c8629581690b6a129a161c2c306412b96057811895c3165c2d24137826e2f8a1c5cde1071524e649c86d2833f034c0cf4adf8f8e3602535c43d133d022e122808a934726e44d1437991fa232a1b4ca45141a29aa172c36906f1067e17281a1033d2b7616d868a95b7365c53c4ad99b8a1c2a56ac5a9013e09e20a3cbe3028e2f82554c03704b527365578a51139a1c143c68a2c94e70e2c1c6496f8e2225ba42dc8fd138d1aee35d82708cab374c6f24631991a18c4516885b0ca9286e12282b893af02ac08c43df933e0f7c55442ab94360aac2e643c1804202ac04342b9947a0c2c1e042af996e32e415c82ae8e5f17dc2ea8a370ce228d20f5c1e9149207ac30588050d3d1b7e00a800d13ad0c9e0098015064d118623082310dbd0dd6397837486570cac1ba47318e5e1cc21b8c32b0e610b0e161837086d30b0c1b4473d94e61cf253eca731b7d29e65398dbc869f0d3c53c4319863229e21b2ccdd06c929de6398a7686af1c9c1ab4a5f94fa29222cec59d149106b611f81ac92d7008400e896a896312c471f403381a200ca2f9c5f314891ace0408a5e8c3b1acc30e47f79ba21fda569c8dd082d2b46049808a8dcb2f8c5f086e5028926364c68e52959f29144c3871b0be52b362d2858e959737946e28dd086a70d4c35f4ac785e20b94364408f814e023a32ac6550c3913be27784ed04d519063208e50950f15ec6f28a86958b0a1c039828e8e03330438047fd9ba61ff2554caa90b7d2afe6e28dcc94fb168c1cd85968dab1e9c369420384061b5253dc55f0df90c8e6e68de50645299e05784588e07064453e46b38c1e157438141e183c2299c3594a519b2a29ea4ccc3df04d521b65f1813517c1067e18482d68273067c528413797c204dc09c486b93321872306ce511ca6141c27a84f30c191b9600286e48543187415087028eab392443687551c6638bc2d7886a957b0ddc72446b5808e1ad21a6c0610699266632b87028ff736246c589cd0ff5231653d8999118905265f1814917c105060a0898a9577336c1b244b19c8212c425c84a0957311742eb8a70956f018c4c24ab598e229da557cd9314f52ab604c8394955723741a3432f865e1e9a554c3d9133d2a9e11b823904b52a9646e88cc881b28fc069840c95372a8c14446418c82394a191c6af1bc20c8a545c277151609e254cc55f192d2a5e05780c0864707dc19146578abe1bfa25ec65709791c1e382882b0e0d2a566c98a7b1b7106ae51c82dd03552a4e00282e2950b25647468a849523373410e461f99ae187a547c55f192e32aa047c08f0d712a362df827e95132edc51a8a37179a224c3074a878d5e1d3c4ac8a859c9221ae72c861110d504e609c8a5294db0ecc53683b0950716940b4853508d612723afc535070d190627984f504d5139672884e51ca5168602c80d10ebd124e2498640806700e4019444985e611242d048ff8b4a23fa540c25f10c31a4c430459d8b7a16742ca4a7f8e0a1c1a53ec18b07921a4427d4119823228da3c1ca4913de1e0a52bc0e50c310a9e65b82a71971293e0c382909327058435e481d9b121f8c6c543e9921620721c8c3a1015e2282025c04b07220fa2487ca3f044e223a350c90f0d41110e14a8290856732dc1598cb887eb0a7c138438982d20e2215bc2b708860fd21a8c3510e0d26364c6899314a9200642c8ad710b91fee43482708e33) (ReplayFast.packedGroup 6 0x15e0768057044628dc47583bd08d2119422d84671586291424b8a3d146e292449289bf05f6283431583950c0a1a6c0b38297045e0ac224bc66714690ef61de866714690ef624b80ed1492088c51b88eb00be015c4df85290c5623f41de8ae50cc5125e51e8223146e23ac02f80570a96291442d83470cce1c8c51a89f1064a0ecc1de83bb0232132405585d6879b059c26b849e872329244f483cc844703b452480570a9619c44a98901146a2344294863300720e4439c873711e611a422d865b148a0a0c506869b10ea088a1c8c0ed0722116c24b8a44872303b424b80ed00ae29141d185290ce228d431583cf07aa28f42df8a4912022344319803912a6152c1c887810ee61dd448d43918a4220541ac85fd10fa0e42290c4ad126a26e4422855b08fe21d434c44979202292449a89b90cc611fc34982aa892b20a45694407900601421e8c16912250f363ac8696855729241fd849683cb371432681fa81db03b451a88e1068d03b607684630a960dba094c1610a5903b615580ed0ed21dac30c40ed81da28dc02b885b0a5218ac155822f0b4a28f4185898310060e5417d80e501d20eaa076c0ed10b6015c155854b02521da43b588f0825314a4315822f08c6169451e8803072a00a429040ed90b6015c155812910b6015c15581bb01da1da43b588f0825304a43b587690c3104a651b805f0a5218ac0da81bd045e118c2d28449147a04a41858803011e275c35f40ed8a5218ac1e783d507a214940dc822f08c616942248a1105e229d40768367147a0c1c2df8803072a0794480839906b6101c24a80af079a021a508c5a5045e260c51e49a5934a1272047c08f04b5101e35f835b080e22841e68439045a28f2047caa7124a023a155c2ab08c606ec45142ab9422178c15587b50d912846231854b0a521482155c4630a960aac1b746b78f761b22155c6b70bc61b2435b85090bb6177c2d2805705e21eec51a8a1110b618ac155852d0c9e059c5564a118f7628d428481bd08c6015c2bf8aa70d7e28441dd862a942323f432f46b788c6152c294852081a3034435b4983900614a431583d5079e01424c0c179142925ee0e18a448797260c4c087c90f960f2a4bcc22f044e15da4abc4f70e7d1fa651e8a37061608b40a680ab0b7a046c0978a528a4b14941e9862a8893176c2244129947a0c2c11681288fb328f411685bd0fb104a61e983d5079e0e542df85c90b7a170c2e6812912f51f6614d828c85570f3c1ea82aa8f2b2a9c3f446a58b52027c220839b08491a8650886a085fb20943b2827083cb28f411680a90182170c2de8a530f2a0bac17e813b03ca001a158c5b90a590aae15882aa8cc30c2c330405786fa015a209ca490eda104a280ca490eda12fe4f78af087970f2c35240518b7e01441354497941a1812242c22912f1120e12d85fd12f1110e3dd86c883fb161c1858a3c80af07f4524844300ae1dd439b891a8887015c0dd81fd1492228c23489570c090bde5228185129d01761cc825b00ba109a02bc0570cce28d2109c21304d5031e08380c680af28f40fe8a4905ee28343ec83410676110c23484670906121434d8605045e200c29685bf00ae12fc51b85a1124a0e9c543825a888728f419d8ab30682152c24b89790a02152c0fe8a49147a0bdc50687d915660cec24b834112ce240446887230886147441783990506024c32782f10b1223c2280ca3700be0c2c2d0892504b602b42808127074e16fc2084a87815a140225fc813141a156c43a84be892f08ac5434443852e110a247c8250eca202a17bca4508b6152c51e8b0f05ee28dc2d0830b00be29140c2833b0bfa25e4492825b015a14041d3829705210bde0fe8a450a96116c5598b13068a36bc559834103fa292448088d10e4619c45dc83631bda216c6b08a3d0c9a37142a582f7148a116c0c2848f13d2125c4a7822f11310bde7178a4508b63a2c4178ca3199a0bda589ca49105e2bca24bc4970932200c29684438532173a17ec2fd08852c4609e814304d5031e06384c48fb329243b687d8950f0e6428e42118422083e1078a5285ef1574646871f063232646578cc51576172c52284a91c821c9c39583711cc2276461f82f71032187c0fdcd6903f6360c53c87331ba21cf43a38a8693b306944ec496592ca2922587c107018e13224abca0d12ad26a6529899f05d609e2264ca45030a1322478c9071462232a362c30b084d08060bc820080d70694035461994620cc21d1c9010cbd0e761e480a10d890e660de89a883fb0df41cc4089811202d40fe43998cce118c30c8a37146a0cec1cc8925036a228a1ccc619146e0cec51a85a1154e118c1a085a500be0e641d1833b0c3228dc51a85a1154e2c442b8839d15a228f21d1c439073a01a4587439d867628dc51a85a1154e118c12d897914790e5e3da88f087270e4c1cb8882856b0e741d1888285630ad4158826a9623118c2a58ab30a412c3e51b8a3d0182140409385be961b28f41858b0496170bdc584c8671569275e51b83b713ae0e52583ce610c2128ae0bd894e942b084c10046198c3219c451a4051813201424bdc2eb14551b3e34988a08c33118c1be854b15661484480837d0a962acc47983410b4a1b3c18385e306ce197c468897b05e21ed451e87230c32200c2e746cf8d9e118a197c98113060cba4c9c1a51429))) (q (ReplayFast.packedGroup 6 0x96c080803504d6053451d44c7876228d404f80c30b0215b420e43b1818600f42c0856d098e23f419b83311062107c48f809d067e0ec413544c787c600f451e84c70bc600dc51c86690afa111a263ca3b0a2215cc56480af015609ac08780cb085e131c47e84088a2323ac2b98583010e11362b98ac9021e032c21784c7141a23a2197c8d10e46197c19782830a05111e22382831235111e1a3872311ca0e1419743e3818600f401b8a390b0215b42b985830bc628fc51b8935120e20ec1a388330e4611fc1ae8307147617241d883db0142027c1efc7e70aee28d21edc41d083603dc12c826a876300dc51c85e3147e20cc23f835d060e0d1c39188350cbe15cc2be832f0506025c2bb8a310f7228d42d9831f009a061c033432f84b600d44604259803201d404340c384b2030a13cc03f0b7d09662f18a3f04b226e423f40c38cce00dc51c85e306ba0c1c2c0856d0ae6160c5648a35018628d42c0857d04f202540458a3c84f328d401e825b0b4228ea061ca3714760d1c531883b0882223441a89dd13e20d14061849103b9096640688310dae222422640b38a52248a01ec0371472178c01e833901660d7400b8011000200dc51c85810ada160c2f18a3f0bb6177c564876d0eea11fc3dc8a3d110a0d9c1c082f10f761c9435f88bd04f228d414084410d4a0ec4065803f00ed02ce56485e3147e160c2b9856d0b0200f40598307067228ec1c083470e4623742948667146a260c4ee80c30922077650682f71479030e491809b084a020443e40b3911a0d1a01ec037067216042b685730b06178c01e84410eed00f651d8a390672000451a803d0aee02cc20d8723068d02ce050868304b202bc060403d930628fa01bcac9007a14ac1c38037068a290201bc0370ada160c0598037007a1bbc564852b070e041c061856d0b06199c51a88fb013209ac04985ef03ba05a429582ed041228ea0eec667146902ce1e88667146900f61c2803c814b025c2be83c2807b0774333856d007a02942c0841b0e460d1a01ec1dd007a199c520403d814a00f429880c3012e15f412d803b07561c8c1a340a5865e0774059803d0a62030c2b985830bb6177c1ed83df067e029452043df814a290404b8ab1013a15f412d803b075a28f414083de87b700dc2b685830bb6177c54583db050228f21edc5830ada00dc54581dd0b020f6c0208a3d0b7e03dc333841c87bf245c0c38a3d147601643bc81850aca29142a28446814b27a447080a485030a5c14043db83ba00f429883af0cce2902197c1a514750a0614c83df07b60f8c13541dd8afa160c51a80b3018616040ee8a350166168451d41dd84b62b4451e40b3807a28dc3ad85110a1e02cc19780b3003215f401e8041003628dc3ad850f0a22178c51f8531006e030c2b685730b06176c2ef83470e4623841d6865314820f8c0ee8669120e28ec51e83df151603040508097015e096c14086150eea1b72197c347146a010400d80190a621c8c329886481670d1c51b875b0a1e144401e8531006e15b42c18723065e19141d680b3146e1d6c2f188e711b60aa2059ca350ebe0bb404c80b304d50cbe51b875b0bc6010c51a88e711b60aa651b89070a8a28fc51d8543148a247440982a9141a0da40e884bb0f920cba3adc953159220d44408a3a807b20a446385830ada00dc4828a3505da027c45e8ad50b0223343ad893d010200f44b38a36918f290446e84748dc3241c31742a98f9610020aec3fb0dc2097a01bc15d0bc628fc5648a3b12e628dc0d289b911fa1db4465883512ba29141548345146a290401b89ef118e0a0c3be8a3c92e726e43b68953106a25745228345148227bc45788c6807b0e9c061857d04d6249401e49038a960df444045ed8a5627d21cfc39f064d05760ae8667146a17b44dd83468bdb20d4198415d82ba20d4198415d948228ec2f18a3f0eda030c2c0856d1592057456485ec82bb29141c4852b093a057448188fd09820cdc3e74903946a240c22083a3083628dc04a8aa88f9f01ec2fc45ed9476150c440438993d62322061c38914820ce42f18a3f071229044b9809f146a02742c085730b062b243e780c3068e1c8c4728531019228ec0d289830bda0c1c2e447cf8b022b2435f883506611b8e00b80150e46247c06586e28bdb28fc1ae87cf0bd9260e3ba8773123525ce1c485810ada25cc19c8a4092e7106c391834687130e2419d475f946a0bb445e8a8b12ea01544fb43899592178c51f8973000214c41c489a315921d7a4b9ca45002e00541e18ac9147625762a1888092ab0bb42df805102c614b22ecc1690bb103b60768a489227234443c88aa8cc328ec2a5805f0cc110765208955083922b638f8a3b18aa317458548a5810201e420e47eb868a10923c1c09307311e063b58682865f28dc3d3832f0c8e19ba34dc98d1ca11a464858691115907860f08a388d2b024c1e84633946e2f3c42b86f88907196c241421b8d1e1a0a109cc6718d228ec10d82128c632924506869e8c0b204c534452592ba291a290c265049e229226bc8e50a15132652485e30fd5125e51f82df044e1a521deca35013e0bb44b942fb977228d451b8bcf10ae18c2059c1630166078a158c5ef0a62148a02bc37d00ad03b62e2843880af03b402b82b108d21e0a158c0ed1492015c3b6854b00b60dba111c7b915e5) (q (ReplayFast.packedGroup 6 0x28ec2e487c90f9620a41a38723106a01bc51e85db0bbe2b2405985e3147e000451b8037147224d441d883308fe0d7451d8307068e1c8c4838a3d0ae6160c5648071006a29144d089cb0e922c12059ca410ce228d40a68a450a8606140e184cb050202cc135850911d902ce51d8a450a860614213862d099607fc05b894480e301bc0008a370ada2b2441d8835105200d448e80b280df008401b8a390bc628fc0008a37147a16042b685730b060a64124876d0f6a1e8c1ae858914760c1c0608259038602bc038806f01ea291443e840b15021072124c5e30ada15cc2c18a3b147a0a6451f80c1015e01d4038824900de03d417889830a0a1e844bd41fd8c36264417c864d1b6100060008a3a829b28f447e8a0d0cc623a405788b312620a3207bc26b068210b2029ca35007e049c07e40018bc628fc0fe8a411592199c51a85810ada15cc2c185a1000202841a38877147a15f4045825b055203dc4e28a4513422c3440a8a668003178c51f81fd14822b242b685730b060a5415480f703fa29044f485e3052a000451f858300a61a0c0578b0d13462912029cac9006e28e42f18a3f03fa29042c185730cce28d414a856d0ba20d1c39188eb04f200043dc85b3137227a41c080010eb2097c4ee854d030e283451e85c9148a25441aa80bf00a6014207bc33b0a520e0407b83470e4605342fc42a98eea1dcc48d429583fa29043338a350b4216042c1857d04b62b4451e4053807e014c19283a900c6101213cc001147e1db43da87a313de162412f867d05a209540b687170475095605783a5018108ee19d82e083fb08ec04f82950afa08ec22085a1006a272c2c0856d159207f4141825b07860ce435f841b102a23f448941fd855215f40fe823b088200d42b685731592095413c82a90476110401a89cf006e28e42b685830bc628fc39c87a30d920bc445e8635007e1134135427987f61d645228083068a14a413c8a09070200fc46142a98476026c2b98583052a020403a80c0852b11042c0856d0fd508ee1a38a350e460d140fe85e30ada160401b8a39006a2b24333823b0ae601ec211857d078609e6294892307660c9448e8109025509562f18581006e28e401a8ac9139e199c11d8a3f0d6e1ce43d283fb148a150c294851d078615f211dc9cf050615dc11d8345119a1c8c3c541fd91fa197a0eec8fd091104ae522826b0bae28aa061c94109f9021e47e8454807b378c0fb403581860a5451b85e3147e160c2b68037147200f40b687c30e2e095438785810ae6176c2ef8ac9010e09dc05d8a3d052e0a042be80350cce136c1a383070e460f6c20d8339088d00d614b8299053628d401a81fd0116110421283c302561afc55580cb04f20ea2043ca3d0bc628fc01b8a39007a15b40b687c30e2e027c51a82950d6e160c12a84db037628dc2b98ac903ba021a14ac5e3147e160c2b68037147200f40b687c30e2e095438785810ae6176c2ef8ac9147a28ec0a980a50eea0d743648743052a028404f83c50d821a0a14ac255147628f405287750f420d1c391883b105220d4483827705020a543338a3512650a5651d85c9068e1c8c1ed841b06720cba12ac2f10e4a09d2052ca31107500f601b8a390bc628fc0528a37007a16042b685830f8628ec12a8543148a0a541a3809f146a236c47382a8852b0a541a388db11ce0aa214aca35072e28fc49a883b106611fc1ae83470e460a544f483cb11b2237c444895b134e12da14ac41b068909562f18a3f014a28dc01b8a39126a20ec419847f106a2b2412a87250d9223cc2944255807a00dc51c856d0b06178c51f825505e21ed413a42558bc628fc0528a37006e28e449a883b106611fc41a8ac90d9223cc29440f791ba0d1a052c0a5146a160c07b809f04aa28ec130ca3d061621f212ac583014a28d41cf85810bb6177c564857d078628f414a829705360a04095801106721afc35280cb0b7e289429441fd946a0ce419f892504d60e9c47c412b878628d4220892504b61a1401c812b074e17d419f83b481ef029451a84410ada00f43e18037147216042b985830bc628fc564809f018627744f4841b067215f451d85a104b626e447e8283064e02bc4508815102620344a887b90dd5030e2f18a3f0eea1dcc5188378806b28d4220841b067200d2052c5e3147e00dc51c8669014a1dd448d40a58bc600dc51c8667007a16042b685830afa0d1c39187c30186029401e80f7006e28e4564856d007a178c51f87bb09b61adc0dd87c30b0615cc0ee8a3c81ef021c51e40a5883a106c13b833901ee28f433484470b7d021e04b80a10ada178c51f803714721eec26d8307068e1f0c51d8ac90cce19a42c085730b06029402980590f52246c19c86830dc602bc04340a593ba277c2f18a3f006e28e43dd84db0d6e06ec1a388e5014a027c05088e711b61c8c51d85730b061b1451f87bb03fa08841e28639118107f618381fd04aa291442f860b0a0907f65228a55097626cc1b441dd9476270c18381fd10fa23240ee8053134203842df40c3947e1eec26d8307147627ac4ee862904c221f201ac08b083e106c12d80f704d600d446140a38e460d1a041c345136d00f62b9858307c600f404180a3122d00f61f180c3007a16042b683b1146a027c2638441083603dc51a83a70882027c2c085730b0628f42be8ad1124a) (ReplayFast.packedGroup 6 0xa9c41a88fd11950f7e2a2851e86af02e44128a930425085610a8a52862311040218762856f14a42a5852285370a6c15b42e7872a00da163c3fb0ba10a9e16482c702e90a9633c87e6851318dc35341758a32291a0acc15902e9093e0b78171049b28c447e8852849706e43d28a3e839f073c33781c904e1089618481b901a60b9c16b40df81be28b2111c6311489079622d8a4483ab2abc2d98d8a82670df429c40df854e0a9206ec223147d01fe41a883a804b08bc116822904560f0c51d81d5004a29046d780dd1bda14a47178c55069e002c51d8e8b0aba28fc6668d6106ba015c3e587c9194635d439583471076199c1b88e610e4620cc5dc8363115a0a2464d8abb0b96037c24284a908b6029c61f839900b61a2c19d8c8d07be0ecc19284a1192a187c2eb8cab03ca04fc46c88df19463a2c4f0888b02661f8c2af8d8b06ae01fc72041e5865239040f240df907620cc1a38a450652222c03f40dd83b219c451a40a78a86116c370407f8fce0aaa012c0251202257a012c02503aa0d142948a3b045208ac1e1822d147e08bc460804700fe11a432d869712da1e14446889108ee28e203fc22904560f0c46085b5068a14a4116822f076222ec2fc8a39049a0d743338307146a0d1c01c888d04b60ca434c8a4505ea06144d0827b018a1faa012c1d50b6a0d142948a3b045208ac1e1822d045e009423483b1117628e4126835d060e14442f48025138208a411583c303aa11a445d824d1bda3584666855d076228e46518c55069e093c6468c99195e331455d85cb00161cac1b8822f06ba059c1258529068a12846d885b51c5e08b474588c1006e0c942fc8419024204344be8431086a01fc6e2855b1202089445386cb0d2639845e6897905b628d418883df0072037430f80df07d613e42548971014d14462f485f908320ca434c8a4505ea061413d402583aa28ec116822f004a119445d824d0bd20c3c062869f05ea18c44d04025845e144451d822b045a17f41cc869f004a24044af4025845e0d74183822904560f0c46080250b0d17a639183468a2307542da822d045e28e43c9863114890f7e4568ca310310dfe294837e851331541a788ad19361e3a11ecae30d59075611681d5147608bc3188a450d2e27a4520890111a21c8c34f85b9045208ac1e18935047a17f41cc8a3b05120c1c2c3802511810a261ae8a39090908f62a18a4108e20ce425684c7018a28e420d80a1013e0f7a0eaca3b045208ac1e18aa3147e08bc234891d124e2be45228899098e06144d08a39102a0d741838289015e240445485110f4a06ec02d86c90f7a0d1c052823d03a9144651d85430a3a14a20eac7e703aa21dc34485110bd223d2360c723068d15e6234891d0af1176619d85d8896f28ec0de8059096d1ae62f1835c810f20c404346b782c2005c55385a512fd06be0d78383108d1a8e22e84d109451a06523852915f90a963c68a3d00060a9413546738b7216941944659845a14b203ec07d05110fd641283f5042503ee07d86590f590b6617382d8862b08bc3b6831483ff19ac001827882f707fc0bd826a8cd328e40d28ae883f70fec31840a79c8207ea048c091014e1ae2331c53d0a92294a329c835105218e629880430c89186e07f83e68c2b10d447445f582e205bc48d45ef95360a1a2e8ca0d07b62b9c34f45b3955e27344348d888b1b07dc2c1cad91bc5125e23483011195103651f8497153e10322c0c3c3011515f617a855714790ab6523854308de147a003c2ad000d15ce52384470adb015c51c4009936a002219ec5c50679002648880088acf28ec2a1887e8537011c1e2420585360812225c3830f090816276844a83c328e40b2820503c104be2da812e879b275455983cc8acb2b3452442f585ea284c52245538aba28f22a6c5a50dd2292229ac37d145d077605781dc869f0d3c63383190636310461f8aa118d114465208a35088223ba266c4cd135d012651c863900910d2e51a8045069513be5708a48867b0cf4524405d80ba28ea15bc2b71469110e2218a3e89c3060c40844c792ba291a25bc6c5147512162a189d880d701ac523447995e628fa22ac9811475114e35b8a3e889b13bc51f418188f20602223c993148d109652484e10b19102e4ed8a4880e30fbc03844059206291a1f1c467090909e613c8dd887b71fd452443cb803a006410940ff8046007c109408d946a049404680fe876305a41d8421b8ce6086a1d8c53506390e7e2948324872f29245238af10d2e29142348552828305045204379923a1fd21b4caff147d0d56151866a867b201444c8af90d3d0cbe340827083ff07fc01789fa86532bc45244327941a22aa187ca41068a159a180c83513e21e5a17cc83514990aa651f87b915fd0a5651a804d080d0a4e2da833d0bb109d604b822b04e909ee04080750511067614b8205033909e66ed813f061d09de403845310aa21a41d942598eda27ac351424994820d1444e41418672106a09dc98b028204ec2eb412f813a09da003c301025e001a0d9c22d133e09ea0a6c08100ea0a4a017c1ff005e0ca207ac907119502ce4f48696812b291c0da847d07e5022e523852908c61e5a038c095011501be47e8a0d1026074201bc529144d00d611381b302c21dea000c0371472178c51f8001146e24d441d883308fe0d7418385830ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x328c2ae886a926f169420343d787ae2b6a297c55d0a5d24ce65589318aba28022c1c58303ed16ee2e085bb14a5249e0de8a3a844711a422d8222923f118c0f241e1947214ac0f049158042007c00c82f10f6a1eec0288a34922702e4109490d906a243446548719ad221c21cec2ed02d214ac104c1a50411040651a8a41074e09ac0808003073921460dc88509223003c3c48152882f239420b49059ad61882481c1830312246a1c3c52b070d1f6e1e188ea8b071f6c2c148d38e46234a3aeca4711e62b243ae44cf8a86133a0dfc1bf14751e7e51c81a50a621e7a476caeb11da1cf222fc7a514750c7612d845f02c20c7247dcadd0cad23d61fa865691df2b6c44088ed94b235f235acdaf111a36c2091ca37015a017c1d380cf02450ebe2948037075e1c8c35a45ed84b6196c2f64819879e2062144ca3913560a22221c775088523ae14089328c6f0a642eb8636919f116c250436386c629dc62a868a89cf139c46748898b7a170c2e642bb8576267a30fca7b1402187c2ae8888919f07dc0ff8de0918f28dc5e688930df1231655a886705b51d561bb87548a83195c43386fa86b311c41ac85409187187453f4805948e150c04a411f94760c2408f45858b0a20122b6ca47080a15b245ac39b114d22b637f878e914f17141168742913b1a2c32b489191fa232a444cca10cad128e41a837d11fa071224fc4a31566127a442ca3d19461574655836485b70b6c53b8c5515b91d6e3708a990eb630fa195c72706551bc63788a48836321b40d848819b3229e23e3cd9914f91cf66cc873c8da71f1c369487f8f8e360a2e5c5cb0da521c62e58d828c3f330c30f434f869e326238fc34f1935002e1a7800a86330c6464c46ff8632326a37ec31900150dce1b986fc8df70dcc37f46e186e6325a1b1c3630df51af61b1871e85b70b6c37d442d86fa10b2039c07314750b1e1638a4882f706340bd41fb83f629222c0c581148d18c635e8a3c82af06d40ab437986f2292203bc01f00ed17463188a488b5b1b8452440b381662922153c2a71479096612c8a48897327a425c41338266291a102c5ad040913862e88a4882ef05dc27045938b26292223bc22908ed1b3e48086ce8d6f003c35b4485890a291a423c0af0dd1105e41484169023150c4174733814e3584414833086571ca4399832a814f029c62a834e814f002c43f8c8d108e28f440883710e62333c2d98c9b10e2029c5234871949221c4523487f99321ca43c7873090e3219451d486d85b61c7a053c8ad05b62f3c3b68363177228ec51e81b910ca241c46588330a52029c522865103f521960dc82df0bc6009c3e04847999a20441b845b3947a328c2ae85b290330d043154811994628f4005855d0e55203651b8bcf10ae06c2404c77d150504161d38104847b08f451c432790260c9a403c7b900d628e2402c8e5119905061168802823b050412d40c3823a2434061446d88da23fa34ac015001a2a9c34a47f5813e2452321c0b910da190c17147e3816e14b23edc71112d11f2e1e187968f8725dc12d47bd800214023d8c30706060d723c6c05714811e2e21a84188f0b008400c82df0b7e0264113864e8ef720d446946bd94760c0c11f81b90ac505ce51d830b1011055e0ab817308fa1af23bbc04500861a9a27cc4f91491160e6d887110b0507160e288528ebf06ec213475d8376146a3adc82114751d264628aae88bb027c4e940ed9492169422e822d01d91d0e2d485998b26000423785988e0b2abc5288a590e091ac63a18a408493290422082488aa328ec02f85510d7d08f611e86b0855b291c0d282ac856f0df40dc82b68de315e405945eb85da17aa375ca4908262bec52e46a180e2174a2b1ca3b147a29142a186ea884b0bd45068424825b2f8c5f080b9025a20aa216c3450a52116c4d2842d072a289214ec29d1479047e51d805f0de101f651b811f015601f2277ca471492118c27744f988de13e2210c34104d502064da87cb0d4101e603d80790ac60a3203cc08100f210823a1c44102811cd63ba86828e671e3c55d4691916a1a42397ca3d148a11bc37545938b262b2421c4725948e111c56484048a7f02bc22c453b8a7614fc52940778032008403b47199442291a1aac35504f11bae51d8a450c5a105407080728dd3204c49b46e394820fbc3c546e18b4a11742ca46d38e661cd452c8d808d170d8c34546c591fa22fa35fca3b030a233a344cc5d156919be1c086be8c63247431843f9870625b207ec27107f221c401b40fb81fa191407d4637862616fa2f4c8e10e3116ce6578cc487eb1d941fa455f86721f6a29cc72311a1111e2238a46897316e4532841a888f152c1be8446839f11a42a284b90da5063e418847e82f728dc0c78647039e2152039ca3d030a00bc0e18b0500e605ea28fc5d11491142e472850a85130a2451c41c5838a217228cc5450a86152c522892111fa204c36787ab146229ba288c8fd098113e652485c5084911de0bf87b0841b08343ae8a388283290404f85a90281104652487730c610c3e39188cc83cb11a431881e4854f0a5c2084065879e0f5403b4027804e0354036806501b228d451b89010ce22344391830e804f0a9c23b82a71202254c1d188d1106a1c8c0138a4688ef28dc06d865b148d009e23284670cb61cbc01388c114810fae0b389b0854f) (q (ReplayFast.packedGroup 6 0x291c73084470b4214c46ba82ad0e7631543198a990c7a2aec50f8aeb147a144c6b48d7d155e1f1c0cc80711b5e36e46e98ded0e8e37144a283891d1a0c8a0ccca47034a14c42e98a4d07be0d2a092ca390f6a1c5c2b98601148e14cc0cc81bb0e6e16843cc825f0506174c3cb83df069503ce025819b036e29140798a390f6a18040dd851681e7291c29882ac8097291c2318119062a1e640798649143a2b5c51e812514721ed4430804b0f561ee4386871b079213ec28786c70b6d065e33e82d1074a2a5a092c07f149903ce52384630b4e358408c81251aea2f3c51a8a3710ae2ee435e880d118a0be461f8a2303f6287c39985cb19461b846558a390e2e1ed418a83891d1a19346e28a3d1cc2291c1a681b5037e2a740dc8ccd126235a44768d7d0e7e31540cb81d50d4e1f1c4d68dd1078637946f68071015a1abc586838d01e50d3651a85a70e6635845e78a3710ae2ee435e880d118a0be461f8a2303f6172c65186e1195628e438b87b5062a0e247468119024a204c3268a3d06161e646ba8e610a2e0fcc2a2834d0f7231540cb86a71bda11e466680270e9911e66b08a1f102637146518a3d126235a44768d7d0e7e07543e38dd11bca1abc1c680f3084a24fc49c434d947a27f43b5867d05a219dc1d280af0f4e0d3217cca4708c623f451e8a47149a0be446a872307ae0e0451a8043146e0f0c4928786824b291c1be8124862b291c52285170a8611bc0df81a5037228e451e85c50c5a11e42ca848a823304640db819b062a290451a8a3d148e191c51b84fd0926291c27e81a50a6229341ef834a892728e43da87170ae6180429981bf0f9a0f7c1a54447948e066c0db84470a960df451c87b50e2e15cc30081bf0e310d2e40984a282330c545238a41146a018451e8119062a291c51e834b08c5046651b830b09fa109437480af0232243452387970a510d2e1c48a47148213e440988fd084a0d2c1f783ed073214641f9434b94820e242d48596839f073c3cb4315948e291428b8805148228f40d28a390f6a06f41cd81b9037e11bc18a86c8832f065c249834a8a33151428c860e8b6f0c0c34e45a790520cc22c3ca39187e209447d45778cf6145a2bac7051b71080e62e88c483eb07d410145558a8a152c42e40c38a16030a28dc23f0845144e651887f1479143e20485c70c15125e370886715310f5e0ad81528593118c0ba41fb90da22b41e08821187e1b8444241cf839e146a092c50f148d030e51e8a4500920f5c5248061148e1db43db84db0f5e066424b82c1059229243b686eb14820d1429487b7102607ec2e881e5141a0e1415283370f3619e449180c3024a03ac14d449787ae291447e849709c10f763b483dc89fb168435044238606009c16b43d780921edc47e83d70d9a1da41ee434d81820d3414843dd8ed628c446543898eda0e221ebca470bc623f4465883501150f0654c8884809301243b58769146223f4465434d830e2742143ccab1261096655787c68093142c024425392621b84655421f95be0f5a10cc82505c503ce51e8ca30aba36bc6b08dc501e628046e88d69064635f40ea41399ad20f72079ca3d1ac2287c47789311ad1012e3248a8080930c1c0308a47078216dc02484691592144c4b9825880930f04523830700c2161c52385b70bc60f043db88fd0c96290402485710afe232c19b8849107a210c418804b089a0664125830700c21c5c2bb8679054a1fb410d8a3d0ac602bc12a84270c160a1c4e4817f04a6227c1cd85a7069a1e9c2aa85f30faa24ec36d86d10432087c35d404b947228f422581390735012647e84fd148e16dc47e864b1482178c226824b07820c1c3db80610e2e1cdc4658337106a20f4421884d146219e410d85a9147a109c52280490cba24ca024c0490b4e1e9c5208529068a108c49986650546115413885750d5a252c3684049948214a41a2841b1182108c01b875d073e03cc0248109022214f402544fd947213f441a88ca89fb291c125806111fa192c52085a3060e0cdc27e89328b0f29244f5805b0b0e1a624b9c587149108566ec8ddb06aa10cc2158214926729041a28423006e0e7c03d898490ff2a644994869953229ea217c42f04251b5613d826a8c1f29140e886d48b6f291c2db891e8b4f191c51b85a1034f069c2d345b791fa232c1804573836e066c356450f8a9615ca1e0ca470496291c294830700c221a448f8a4511fa192c52083450b6e183c523891f11fa192c52083070bc611341e08737076228e21e0ca47123e23f43258a410a52168c1a2895f0c5e232c2878a310f9e17e415285710afe0f0451b45b79492161c1c288d112be0ca42db8327073e17e431389a51082185c0894869948e247c47e85290a8618ba307ca47123e0c0419843dd90fe23ba0eacd61179e28dc61f8a39155e07546c48d8b025a183c1ee886907e9145e523846f0a2d25c62a189ec8bdb0d1422585ec8b4f066c1e244bd897a39842d347e18fc22b2428e442394820d142d1842289fb197451e441b94820d142d1841a824b28dc055812509f925b6523800108c60c04465487d947a16fc43e43c1947a00641e0461b8df628b46b08a7f0c360db24b4c5b50fd5257651e830b160125462eb88ce928b37143268dcd1bca37845394323948236bc3268db9064514fe1e4853e927b06f451d486b947a) (ReplayFast.packedGroup 6 0x2161838ac480f713dc3a0404b809623f432f404b8096291a039ca3d030a286a025c04b148a150c039807b14921db44f58a3d03ca07540c2889906160bdc0db8079147a09ec1df407b947a012c522854308de17140c284cb0c5a01cc03d804b148a150c237841500e608b42e281850572245c1cc80c504c6166203dc079045a0c2c52285c5030a05341df407991ae022413540638a2a1424522854308de17140c284cb0c5a1054116830b0b8a06142a182b9122e2b141cc80b7017e09ac315806302e501ce51b804b148a150c03c8a371202012c522846f00e60234465407994921db44f58953070a28f40f2805b072e0cf40468185129e28e40db87b10ace00bc05a826b158a0b140124073947a28e40258a45146e06142e28073148201e42f182d080f3145c51b8a390372012c5228073148206142e282d080e7012c522854308de06142e284cb0c5a28e451b8901088201e439b81bb0c62145c46583dd05a228c43d887e700e6159c01780a10ad615fc05a86d5083d01e651c87b5148a150c03c8a45037a06d445a40798a2e178c1b3822d060e1cba025c04b07122924392804b01ce04041c48a491472015c5208a3d00e20c2c27e805f0b4211041be854b0a6e1984042839b04b60ce41a9889704d602ac03d856b00f1040607385a1009628e402b8a41071229240da839b0376110438b87b506fa28f427e807107320ce43c881011472015c520844106fa0e245248a3d00e20e6419c88970b4206d41cd84fd06a60c2c0dd805f0f6a142429a860108aa28f4520844104d608b4055807882030df451c854b135a1ddc1dd83a881cf039c025854b071229240808ac906dd0406073804b0265039e073883b146d039e51c81b9037620cc4188368811b20d4263406b87be214a025c04b00d6290447e808d106a232a046ca39062101ae0258a390a62069447e8389149201ac2a1846f0c5d01ae0258a39034a0e245248a3d02b216840cb8a3d023a36bc6b080a70096310418d866717720d8c37f878f14720e245248159035a333455d85cb09ee328c71f864d104235d47468ded18aa1a2c2898d69027235f43a0818712421da4142804b02b2168451c8a3d0712292408e866713fa010c0d288fd00fe23444dd87210e460d24073891f03c201ac4bb877d0a8a2494567808d0201061e1438db91ba637943578333030e07dc7308754832f18641a38283112220d44dd877c830f37846e28dcc82b328e429881a5102623f41c48a49146e0204430807f11e223444dd87691242236446f81591592178c317877f0a8a12ec25781e709322b1c0ed415987122924045411d809628e41c48a49023a28dc03f8310823b168427e82430695012e02587690ed61862025c891147a061c08e83891492012c0ac8ac914821ed451e87a10b4201c40cb41598712292441a883111fa28dc0ac4197947a17141eb88a6830f04741c48a490096178c3d18799147a17140c38a3d13fa1c5c3da8196830f097c1c48a490096178c3cc87a302fa0aa208ec891023a0e24524804b0bc620c43da8a3d0f4227f441a8717102611e40dd87b90cfa0cb411683a5015e095414882f5030e27242a285290fc1047641a883114820e245248487147a01c43da804b0f421684564822d023a05fc0a9825d122e0a4417a884682b3178c3d1805b055205643f3411d948211041cd811c890f0e24524804b0bc61e8c47e8a3700b60aa451e87e702b302845208441159214a420d85a3006e0d1422283250afe0e6c20c855902b2042441f43d787da28f4116839b0f5205fc12e828e8487090c1eb44798f6a1b22122c7a3115e0aa2025c04b0ed21dac518833080970914025431f904a186a122c7b50712292428b81b903761b22025c04b0ed21dac30c404b809605c40b78618809711e4025881311fa09141c48a49106a022a122c7df147a23f41c48487148223543cc89fd06160e2452480950e2e1ed447e891f0b020fcc1418245015a06ec3d5825f063e061c287829110ee0e92243c5a1149202541cd84fd0b52165a23cca3708f21dac3b48a3101e911e651e83891492219402584790712292447e8813106a1f7c04a83c30506121c3dc87990fba221c37144878f6a1b2223cc3891492022a222c34507f106be42a8af510b1016602c81ae85b3149c2d8844505b1012e061804a888f11f448842d18f6a03d44188833143a1e8415482d1015e17ba11dca490b4a292421c8aef04762a9a213c8f514590186030842685430f841f282a086a3218c400434d905203d21a5c07108820f0c2af825a85f3174c1f94287979e28dc18a812d155d066635e8c5d03321be424b8286825b04b430e4197845a065a077c8250eca03ba07bc5a505f203da19fcd7515be067a191c48710590c566b58d7d0e910be62d289d4855b18ec1a8429d831629fa0fdccb9053a32da011c0230042280a0c5c18b031a1fea0cac193032a1fea0cdc0190036280a025c04b033607565238a490eda016a0dbca450d32116c17a84ca833f2b6c31d81388337012c52489eb0eda0e5c41a833083332c241b140ef81de084a025c04b045a28f2092c33f0425046634786750f0103ce0c8818b0cd5012e0258647009606dc0cd8119146a28dc079812501e62ee435e8a35101a2f3c46286ff146e012c0db8c69031606343fd81190b4e1ccc6b0819f199a))) (q (ReplayFast.packedGroup 6 0x2edc35e8c8d0866064c6b08ccf06e20c643c78abb0b9636c427b83451bda06e4294806f091228f46518227065a000c24582be8007157450688350d7a3234219837106321e3c55d85cb09ee39847178e3f000611a4097869f04760734425825f03d2113a001ce3f0d7a323418c878f157604e46b4843306e2172c27b8345148e14a47308e2f114635d411d81350005054e522854308b620ba09ac13f09b1000e71786bd191a10cc1b883190f1e2aec2e584f70e8215ec6be8e3f1cc2291c5e78a370a3a128429e813506d61bec1578a2d1b720d7c0a98003053908665238a3f109e036410c42938eea1a7a05bcc8d147a328c2ae80b681732edc05c40598b6a0ec436f829308ce196c2fb80588327064c51a4219947e06e442780db0cb60e920c9c8e508e902e623c80b9191a2edc61f8363192a28e430f8219032603ba155cc3f176e28d42c382e2843332345db8c3f06c6325451c8a3508f2086430f40b7816e28b2103c47f0555001e10382e9000d122e523845b1145121e294895089030fd44354479991a30fc08083778aa62802001c00306ed0cb66468bcf06590ade2f182b6865b0b6c64a8cab03f6280214ece2f0e8215ec71f8a45065a054c14e860c88ab2a9c30142b788c60ada221ca4706fa022a173c6671482291c014833706fa0b9a143ce2f1cc20a1c6f689f888670c6412143cf8a520df41a083cf07650dde0cd837682a738bc32a87110d5e08745198e330ea620dc0a9442b898a2b04261441f821a128213ac1690b6a17b446081d704e910562558a488827323453f80230336280c15980b906d90f5e5db88c714690f162da879286ef29fc646860d07960dda0cfcd751576287c0cf81fb14010c5618a8db887771a443fd412f9ca213642408299025d0e9645d81610db10e76483880e83830fb41f781c086ef195c2a98a2c86e713746b041c983920f121a5c5bb0e850ab66ba82ad06d90c4614b87530b5e3902171c2e30df50b662548568835728e429485b503561b7c32d42d58a220e1419b839e857f3984717845b0952147425882be855f2abc3a482af145900f610e803d027e1c1c38542bf9b6208ea12ac71f0f1d082e10581e2848b0f54512423f83ee0b0a11dcd751b8a35a419f8d7d04c609542bd8db90e9e2abc111819b03160b0c1aa837282a7088c16c414783de0fca081c0d305a9039e1dd8362816f195c4898540811b051c15f86ec810b012c5238a3d147e08fc0814063948e178c523805b8372145a025c0850096291c02d806303b1016e52484130eda11a4280805b148a14a403f85430a39018e0258901148e021403188cb0bc620c44198a1d0489018e5238463060220ec025c08500c614040ec8a3d148e012c2318a370b42039c0d2808d070e0e7440480b70841039e523808500ae35d4025885b1ac2054c2f18ccd179e21b451b88570cce2ee404488ad1576287c39983390bbe176c03187bd194637b42d08a3d0616118c47e8e610c9a38bc0738d6911da35f41f18dc50e7e15ec1888daf068a1a941cd88b70b8e08ea188c22d1c5e0cfc3ff86af050e38cc10e8dcd1b722abc6c4819b03160a0430681c306ed0a1e717828682a7291c23188fd0602232a031ca47148a116c0318a490a8614a43b6831080c702145238a4508b6216c2948a37147a16840a98a45146e01cc1a58063148d054e0d6838102a50d2e4028580862323f4523805b0c5d054e039878904b605840a941ff8b461faa04dc2630af6373413f86af14661d4c1d281e11ca60b0c4cb81d503fe0d2a042c085148228e404d88fd1195026e41a882906210216042804b07ae1054520876d0f360d1422088fd148e065c29484a5134a0e141cf8923013610644208326882b2914042876d148e150c294819711fa18bc042876d00b6291a1eec5290c4d0f5e414889086bf371412a432d8e82195431f832c85b30b6416140858096290452383d706be14a42228a3d149211041ee8a4108c6168c0418529120201fc46589351266248c4198a1d0afe15c41cd86b902fe02121eeca491482118c294834511fe297a1afc3d7105220ea143c287106e18440ea835f05850f5e51b8a490096291c2318a41049214a41a285a111fe0e6a1ddc8670d1108560ea82c2841f0854001820e874b098c6e6857b04fe0e92044c2db10ce02221d2c74f0d5e2a121cbc90b103e14121bbce3f052e2a121b9c7f703ed0d7e1af83598ea60a5c2548e3e869708743088e33106d0d267198286837706e40dd86c8867335d439d863b0b95083e6ec8ddb04f210cc215820e84ab098c6e6857b04aa0cb63a786af044628cc1618e5905b318440fb42d18e2a395a15cc3770ea10a5e4ac8750850f2564725427f9ba6379a131cdd10e8909566e88de684a71c9c39542438dfa1ca2005c00b0e510896393872884473a2c3ab421f9d161c720fbce8b0de50786746875683b73a3438e41d59d1a1bca05bc22b016d06de3ca8a48836315143f0407d80fa28f2046c021011906b64b88a46832f118c1114187942e28fa0b9c443147d05962ee822482b3177416c41578bde28f20a6c359148904ce11b8156820304041b9411d843e0cfa080c3630dc1039e5e78c3f05b62ee412940b782ca16941768093052e09fa046c01905da05a404c808c816b242c30240a18126179a046c22d0b4a2a32044c1b11569) (q (ReplayFast.packedGroup 6 0x11a4417421f94660a5c10f429d9aea2b7c1af4269804606541598426847f2f3c62a8bb7187e1a2c51c829d1475036e167852105a6036406d82690cb6127210fc39d043e08fa217cabd0ea6088c21782c285432a54150831488670e740fb42e5957a1d4c11182e5085f07dc1ce83a506f6206a0e4cdaf062a37340e4440f906620c44cd42d19caa0dec168427f9b9a09fc357838d043a0ae455e81da881728cc1ce43ff9206266a1bdc2d91c5d002e1bd800a87330d3c005437b81ce1c7a159c02303360aca0fec1fd0e160f2c3b28355132107266d78398838f19e43c041999946066451e41a7834e21540e381c886d711ac1bd839b0cd90d5e5db8c5501ce28d4080835710d10d7e6ba835f06d60fce31d882687af0db44ab81391bb2376c09f842f0a250f3e4828574853b328c51e8bb701ce28d4289829d03310ce63268338825b2edc18a812d15290e661cc819100790c566ba8314873336bc520821d0b5600f66ba803c80f312a471f881a80c329140308079146e28f4523846f079e28ec2a188a707de0fb41cc807f0a3a14a210aca330ea6078416181d5073a0e94729882309ce206a06fc023032a037a0edc39d03b608521e7ca410cce28d21e2c81b0749098e6e2826281cf1af40738a3a840728ec4368202874b396c583421f9cb2087a0edce5903b50e7672c8b0686ef38d472241e19cc20782111ce6104450dce730862284c71cf4131436d89ee098a1b5caeb0e7d0d7e39e873e86731cf43a0432d955e36ea18fc2f105be1b22103c20714910b9e1e785ce85270a4c52442e3941a15f213ec7710fd906d600b84468203022462a86f90eb6040451d411786ea0ce208acabb06560ce2080ca7b10ce040203cca47148a018451d8079147a12dc1858a3d1476291423788b5045a06d42b1410b91fa28c4465407d8a520f0c42840799482199c51a406194920c7c00182e3146a28f403c8a37120201f40d18a051416291419e8a3b030a234446d88e712a620d4523845f0a8624d40308079146e28ec5228953106a1212030ca390f761ec403081570ace02bc2c5867f0d561aa430086dd08b6201a03eca490ee61dd448d4079863e000c1718a3d146a29145238a3b096e0614185854300f20b8c52487730eea246a03cc33d0f4a055c35f80ad022a045c0858473061629140c2854300fa132c03c82f6800b2edc61f868b1946323400241d79aea0b9a0e9c1d703a609f218fca4905c61db45228a3b148e150c22d8529148e28d412583850a3907960f2824b070a05d20a9ca3b147e06e42a183f308e2054a173c31f05590b8e51f8a45148e116c2948331106a20bc2a18a3a85ab28c41984089811228ea0a9c15314750afe1b9813882a728fc52381b90c4a054a157ca470a8606e422d83f2847728ec62a823a8557239423a429d81fe2094321427598a60db212fca49123a0ffa097cc55147628d451b8893025d08ee410889c834729240d1869e8433250c0e741eb81861f7a06eca490ca20374495851e82e705e40b941ab9492283448e89e90815068e57c86988343166c2de8592833b1c442c64193957e09fa0b9c163033902d616e81a10a3501660138a0e8007000c02c8a35147205a45248a4708c622ec3338a4080b328d40018a4900b228ec11c82370b4a23f452385810a52118c33383c3117e15fc52083450d821f3a02cca351476000c02c8a3d149223f452388cb0a52150c0c08667106a27b452081bd1169001651680b7000a0aaa04dc6930169016651a866714820d146d88a3d0aba2edc35e8c8d063216cc6518ded1c7e29140018a490b4a28ec7178433146a291c7308059032614a42318387136e176c2ef8ccd1452371461f8abb0a1623f4465836306ea358441a8c950b9632ac27b8a011ad204e404d8db918aa1a2c0b98d7d0c4235d443582e718ce31a407885931266085c09881a28327292452385e300b30d145248a47011614a42318383070211b40db4003946a000c1ce8058825f2edc5e683d70a8101660978a3b146a291c22d85430a5229041e28a3900b2291c1c2882e80b3016451f4173991a2abc3a48023032a1202097ca350006241c407812e82a728fc2fb884e825f291c0a9829d032635845db86bd191a10cc18c85b30e62328c51e815308ca118c6d88a41146a000c4838ded1c7e291451d8e2f147e333c0d58303044e2aec2e584f700de254c4098a0d0bea0e1419b812f10621b3c4508e6104ea0e5c61f81eb06c6113c64a884b19560ddc11d41538006241c51a880f032628d45228a41148e14a41a283850431000e0a98003053a291a0a9ca3502a60ec43338a4082a728d451d80031472054c12f80598f7626e447e8a470b12016428185290a860e14479817284bf000c523825f053b26e402c425f948e0e1451a866714820d145228a470a52064c10cca410b6a283419b85f9013a185420c4153946a199c0a9418f881e0c5a0a9c0031476054c19889b9148e20d44f880591021054e51a800314820d142da8193148a291c29489b905aa283447e838500b223a44af89a509422104491809d08310166198818f032d000e51a8a37000628fc02c88e1068d016651d8a4100b2291a09ac87b0dad000e51a800311c20d1a001ca3b148e14a461f8a3f066220d40a98a371476291c5208219066220c4419883511fa000451f85dd0bc2) (ReplayFast.packedGroup 6 0x287c5208a49104e03cc5068813077500d601a80068187089c21f40b583f62802058c23114c102562a9836480db0d8c3f88a8f191a01b43454087848e121a036c03518a501ae2d28694809f02c43f14003800e000a025c6ef020e0e1a024c377074a0b441b94035810a012c51f400b88c61592003c007148228d447088fd11a1001e01a8061001601245238ac9006a001c1d8400b94921384234891d0761001e51e8049148e00046e28a3b159200d423b80610b5e2edc62a80e7001606944108a35021623f43258db1117e35842f18a3f0f6e37b466685df0bb614c44098d75009e38fc061825500d62aec0be82830232071c3b5811707861b0431780af0d261e840d8853d0fb228dc5e781af034e04dc30383550df2255c28981db1056001c271406b806a291c51d81a50a6201ac0d88835052d01ae5db8c550016039c12a810b0092291c2f18ccd1576045c51d8a3f146a00d4564804f018638fc0008dc500c216bc41088fd0c9636c445f8d611bda204c6ba824f049a021c3d58a1d02e22b3c2268c410f3e079c34585f30a260f5c4c4817304f20f9c0ed404f88ee291c26383831169012601a8a471476025401a8a47147606942988049009e0b740368235111e28f2027c10b0bea0ffc035804e809328ec01a8a4700920b7411a806d111e28f2024c049147902560f28a3f05ba243c51e406d806a02d451e406b83d628fa027c8fd00c2204c5238463060201aa024ca3b147e025201aca3514721f14024803511fa291c0308a350bc622fc2708a4908d224741bf8a0d070a22ec33c88d10566257c1d788c104de059c136811307ba013c1e0403580c200d451e82cf1b6201242da8345148e14a401a80dd199e28ec0dc8c55146a243c181822707c60b2c132826701b6291c2948061149217d450688fd1026097c4cd8771106205dc0ae88d30fe6073c03683c281b738bc06d849b146e13746f68d61146a28dc4498bcd055e38fc5db8c3f0d7a0d8c37f82431472042c6ba8061194622b455d811703322b7c19f882701be098c0c9857b0d5e087c1728e53033a26544cb84f309ea0fd41f388c2806b291c0248a3b037223f451a84630602234c01a88e10ef60b2201ac3450dc628f45238463147606e401a852481bb291c0248a3b037223f40308a35004e03742f182c505820af43338a4909c213041208389070a11a41bf83290d8222ec13e85b90a520d1412e826d015e17e420c84350be1037651d81e5148e012451d81b9021623f40308813146a118c294830107be214c02d80c2812b291c23188fd06020252024ca350cce28e451d8a3f146a1f1408588fd00c2204c52380dd1b62062451c8a3b176e30fc62a868b199a28fc35e83630dfe090c51a87c5021623f40308d75148e00043628ded1ac20dc414b8835106220cc1b482a9143a06fc39b82a504360d7451b8bcf047e1b0451e8ca3115a07140248a3b030a171451f8a35106220cc50e82a90f62071c0578156809301244138abb1c7e287c08e8529068a0e7c13181b104ee069c17e850706aa04b46e2827e81bb29242708a0d07121db42c48417070a11a41bf86990d82092c26d80dd0cf2086c2dc89e70a520d141d780490a3a17e424e829b0cca0d1c2a2854301d605b411088db035e069c13b86f501fa21bc37b81f509fe133411e429791fa232a0c4ca3b147e079451d8a3f11fa291c23183010312025451e41e5948e28d4524876d03c907ae5238a35009215dc061418991fa25b204aca4701160e041c1878908c601844098a3514be13e40f5809481bf042c6ba8827187e28e454a80df004606541fa8a888217291c51d8297021628fc15b417182e20624154410b948e28ec2a5829708862b2451a836f0f4a1da43b5810a854b1ce451a8a1d054a1ee2221ca3b052e110a0e0ca4708c605d40e0845e852f125c51f82971475125e524876d00c2283434f8a3b148e28d423487a511450a5e523854b06fa018429482970a3d124e51c82ed00861f5a03cc39d00f20e92245c085147e012c51d4485823a296456d448189a228a223ac085147e012c51d41db8272209c3ff8a950d5e373410e81da88d715d40c5403d9ac215d40c98dcd0d5e0e343a781e1007a0b0a0c5c6550d5e0e340c5837b04fd076e1c68abd057207840ed4433844610ca1b9c373097a0b0a219c433058500ce49e803281a300e449e80d083b70e740ea82c283171ffc3578a3303b61d4c6e681e1152a0b0c0cd818b03aa13941ce431191c60d1a10acdcd04fe16bc14341db842a28cc728831103b5117e2c78a4883430684524417582ea291a227c0390769111e4148aa481e736bc56d8a4106722a54223864d0ff902160428a3a807b07541ce8abd043a03cc01e42d391fa20a446e88d4859b29242f182df099208d416640cd827a033206fca9501be0f3a166c1c105990b3e52482d30bea0b3a223c57b043d103e326865486ff17d41fd4085810a2914523854303720e14163c37f148d02162078a37010a292450688130bea1b3c1634427906a232a207ca47147a012c206425f84be29221e0c84111d10b4e25f8a4884bf27ac12f42cf8ee20b1a0aec061149217d44f5894704be1dbc0ae41c58e76172c011819507ea0f020d3c8fd00c2204c51a81c5034e19e451842c98592291a159c0611492283434c840f066105d62318174852f)))) (q (q (ReplayFast.packedGroup 6 0x9c000890710760d1c49a883308fe0ca443a8326804f28f400080a1010a28dc51d8667025e1e1418281dd044e0a9c16f8027141e17840b285a10a5200041a3831111ba014c475826b04c2193c1a085fb01260ecc32d841e825f20d444840a18356000a000c001148d023e12d808f0141049e4de87b3024d04b66e2864d152104a645e8aec820b2494082412784ae2c0a092c8130ab5012e01a85a5045a118c00182ed0a56012c0b4820912a9047e19d862a8003118c0008331060228ea08cc8310bea0e5a081ca3f122a07b207fc48b000d03de385899103fa066c13c40f394d623aa077c46f0a5203da05fca370e062404349832e804b00941168a49045e1744522833d030a0c2c0ab80af0a86068c030822b11fa0d1c4dc87230b4217f423984ad102a02fc06288a909721a5c3ac868310ee0922012c22d1492089c51b89010cbe009202eca45029a017206dc8b70b8d035652483fb07b502f623f8a48817308a40944095824e24a2028c1351155006600c801f00420142048c025149101be0b5815502a2053c021820a80b729041cd86b0800b001451d4009844e28f2002ca4711fa232c002806f106a20a45208441006a0b7c6348c67042e03fc47b85b502b214a41a280370072225455b8111017a10c411986631431001605c890111a201bc4af8005001202440854009946a239c46d800300c2208451c8c6918ce29241bc89df0b16036c20040058172240451a88cb106220cc07788d111ce236c06b800300c201bc5208761020603bc06b800300c201bc52080f3123a0f2c07f82790172240451a865f1ac200d46468c55069e2edc3c783990e62208461f868b14722f341ab80950b9601bc6d88a3d0aba328c097870110e2037c03d8061102603bc46888e711b6035c6f680030eca31a46338a0d13be162c4da8009199e035400283cf0caa1abc1c680d900b6183a081c37900b603cc506891d1192217c0f4839681e729240e040ef806a323462a834f176e039c3c783990172240451a865f1ac21cc446888e711b6035c6f68003079603fc13c806100de36c44108a3918d2319c2f18a4906f2277c2c580090802333c51e8ca3157615743f885cb140221c406f80db179a035400283cf0caa1abc06c807b0719036e03089010d96122206ac3cb01fe09e410e8035147a157462a8bb701ce323465187f1140235846d88821179a00141e78dc51b9902e662a8003079603fc13c882100c228d40378db118ce31a451c8767041a1d8451b8bcf0c8603542f18a4906f2278c4ef83f11196000c0308a49141a068c48e8035191a0d3c5db878f073230fc3458a3906ae02541ba80d71bda28d40dc88130bea0aac418847f1ac228f46518ccf0b96157405c800510e2037c1e7807b0caa1abc1c680d9033a075c08f884b0aa21f9206aca37146a01bc47e88cb106620c406a83370122042a06aca370006018451a8821147231a4633820d0ec229241bc8a0d123a278c4ef81a308fe0d1c46d858b136a100406d87d30a1a03540a9833481b70c1c3e840d9837210bc71f8543058d035e41a88fd1195024611a8a4101b20fbc3718091024903560f486c280df01bc51a88e1068d01be01a882101e600842a98c8d18aa0d3c0378bcd0f1e30fc6348c67041a03fc06b86e51bda035452483cb120e111c4078d611772029c08080950b9603bc4f48e2f025a14a43208a451c7e328c37d88cb0e0220d41a38819111a036a077cc67104228e406a8a4901ae241c079802101de28f411383471196236446f811881e720846348c67041a035c51c80d514921d941e58213053e241c51e8227060621f43f7406f80de103451e40d7946e01bc2068a3c80df034c06b85e10bba319c4108a3901aa0b7c63487670eca08340788761058a199c0798103026e008423480d7058a319c06a8a4900de27a40a089c7119614a41a0883501c104de12382128207040c52440f3949228f409b81030d3e279422b82bb04c1038636085f881af038402c8a3c81ab03542f182df037211ec23e85d501e5035606a8909146e178c0dc802701ea1d3441a81ef0a6d035611a85e3037220e40ef81ef01ae035417c412d88b6150c0dc85290c5d04664108c6918ce083451c8765020628f451b8833023204dc194868d072204b2081ca3d0372040c09b86990d2e0ca417a8469148a25744d088150a7d05066338c69104228e43b3876113ca27842cf40e1844e28f2037c2df0372319c03785e30ade0502037c5b9079628f4181806f026e1a6419480b305ea21f423480e1134101be51e8035104228e43c2812d00de03ba0a0c027028e0b5a070c0e105ed04de3b987750c3104b6522845b0a8600d41e587850426175c4f88b0f119d047606a810a823306e40818a3718d2319c106882114721d9c3b2876108ae0fa2081c2df020502d601a8c8d179a080c3f880b4822b003400a88168217291c2f18119147608d451e810b146a04541848061102623f408e883507060f0c2f485d3036a05fc5208251052210944a0411d948e178c51d808a8233291c08a89091475016616f80590ff1045651d8a470372178c08a883502e9045641d8a36821706e4211888e820f169456e8c8d147a328c4358141082503f64348094809f013c0b3849e81e71f0451e40eb94921dd434f40df95b6220452c83f281bb1e3c08a40db9aea) (q (ReplayFast.packedGroup 6 0x50c0008135008628ec04b85db0bbe076c29881a505da16940b4806f0365000661f81db191a157465182530bc6199c5dc812f199a2aec08b836301fa0cfc42d8d611aea287c41383390c9a371466681db025e2aec646836301fa0cfc6ba8827194638fc5228ded0ffe1abc00081270aea09a462a868a82a714c447e82028047062c54a8023033603420a1ca3b026a0762093c827152a373410e8333157a07043a9837b078a06aa08ac6af066601f2084c6af00fb38bc5228e41095201f2083cdb11b8a0db207eca3d194614ba070c7f101c102c616f80b081ef229413940ed860e070a070ca010e0233340028656819b08b42d281a301da200c06640d1845a24da066c02904d5029e0c4854d080d02960828a36812728e4176815b03510236475852c80db23f44654069888a0e6a025ca3d00da00d46f68dc50c9a04d405385cb053a28f40b981ef045a112447e8d751026169417181a30b02054c47481d11c7e024c03485c3116e012c0e083e107ca26a2036ca450345012e27584d913520a640664049806a323461f831b06321e3a022c85b1ac2015c6ba8a371bda04d401a8449104a02045e6886d191a0c640c681910a0e07ec15188130c9a16942948463009214a401a85a510b6358451b8ded00ae04d4224882501022f3433385e30bbe234418880a500fe2ee466688df0e6e1c2451e88eb045a19640b4804b11661644439887500da261c490849912b60eac4d38045024e063c300406d9c5e00d4646886d0632169432c8169187e03743c78d7503f60a8c3268ca300da28040cf882700f615ec068840f0d5e069c6e28dcc80930b8c3cb830107060e043bd85e9154e237c62a8bb91b8a22ac0a880e71166164443c8a3d194616cc2de85c30b8a016424187f1011a38fc666806b06ca28040cf86f901ba30fc50f835f0ffe21ac15686af039203dc1998abd05720122068ca950542008c0a286fa8097171c06080af081100c607f82a3026a0a0c08485a5147a08b452384490a52118c42d8031026a216c6b080a71bda042451e8a4708c638bc14180ff191a20940fd864d116e012c23185290b4a0a0c09a83bf147616841f1848307860cec070404b979a28ec436804b0ada0f8c18c8c3f1aea160462a82db15ba199c2f188d10f1e03f44348bb9199a16442e58a01033e21ac083807b079e1c442bd840f0716069a018c5c702a605c436088cb0bbe00a441a85f911d60cec1a080b904b609ac44d803101a21a1c51b4109947a04d407f8a4708920a8c409822d0a521694231810901fe291c1418c8d031a064428381fb0546204c09a864d116e045445b8a4708c603fc2d28529045a04d4224828305461b0446585e30bbe234424a88350b2223ac05c852d092212641d5803904b6050c05781cd0d260d7451b8307077e0a342b880c88287291c2f18ccd03f6199c5dc80ff0b4a04d411686c10bbe112424a88cb106a23ac2968169187e0d8c6468ca30fe228043268d61014e1af418c878f1576172c6e289571bda118c0c681910a0e0a8c30281710052031441582e71aea070471f84cf1475045617181a30d9e371471f8a37179e328c42b83bf10da20ac18c85b302861dec2c8885b1ac2029c52380ff191a1c8c47082e7177235d408580890e7637b466687f112ae2aec08a41098b8e054c0b886c11196177c42d8029106a23ac2968499073e18ac1358109040a17941ec8a5308b21a1c0578a3705fe17c20a1c08b147504f651c8493070d04d651a88fd07f9025e04b843b087a29043338a34812f23f409e8135027a199c3628a41012d04d651a82ed0126027c04c8a4105a604d432988ca826b14c40d287791232078c1e1816313320eb204bc097147a04d41e188c0827b00d409e81431479081e41a8890828700d43338a410b521b1429888fd0bb6177c1168a8b05020eb441a88ca827b23f451a8975027a050c51e822d0bd609ac32988ca838f10ec4f983b280fb1d3c03e41159402070203ec40b0355016e230845b00f9005e008801700b5004e0098115147d06ae0e381ab0445080e213851c811f249404740018666000410a41fd875e291a0fbca3f00020b3205bc035016d07d621680028187030c51f404f809e000a04ac095146901661138058806700cc0014091844e0242058c085016105060a0841083df08b4000859c83db08d4000872c83d7021437341e7810a1e1206ac38112ed014640983f70bea06dc10380d5106201420f2c5290cb6292c24141e193660c5a07ecc8d01f9071e0e382c283bb315451d8035191a0d3a042c085000d076e23a800683ab001c6468bb70d7a0c620e7c0610b5e000a0e3c1f700020752005c0010015009e0138a48831700040c541c5800211aa0e0c00103b500f6000803c834300040d041b786fe29220dac00104fd06ae00081e0834f000414341a3800210520cec3971491066600081b6831321f4524417f864e29220bbc735149105ce00084ee81db000407641718002164a0b6c0010b5905ae0ee8a4882cf000452f416594ca29220aec0010aad056600084de82ab12b45244153800211420a8c0010b29053e3ba8a48829b24745244147800210e20a0c92d149104de3b98a48826b11f423b400b80162922097c6bd0b6628ec18c80351919028652487750651014e388896f081e0e2c21783491c7e0d642548432804f) (ReplayFast.packedGroup 6 0x12e0018a4708c6169429482eb05e601fc03c815f09a61a8c51482511482012c523892f00e1012e333800301fe291c23185a5009e14a403f807909a60c4c0a28a291b5e29044678a37074e012c1c98d8880ff177c2e0816c80f301fc03c8089800610f4523852908c629d42d28a41049222ec1a283ef02c2106418e83c30222113a03cc089000601fc21e80ff148e118c2d2804f0a5229d403c8daf12d622ec58881610cce1a1447c839b01de10a43f54089948e150c51d407980060bcc17584e300fe01e409d808900f2000c21e8a470a5203fc23185a5091a14b43338883007e18dc51e40898cce000c523852908da0bac17984e300fe01e409d843d14ea2ee44418685007e096c077813f00060b7c66680ff191a0bb461f831b06320d8c3c78abb1b8a0cac52385a505c209447178ded10b635842e589570af603fc6468ded147a03f42e280a902720a2c03784b50211020672081c080f3000c0a480ff148e118c2d2804f0a52233c24f831304a22c44038807880ff000c07f82eb05e6138c52384630b4a013c294853b09a21a8c51488cf062609445208daf028a01c451b83a700f3199c025c00305be0bb451f8a4714722ee415a804b00ae28ea025ce2f1bda000c16f8ccd01fe32341768c3f06360c645e7878f15760cac23c86d31ac204e4025857b1aea209c54a840f0d5e04b403c407180060b7c52384630a520bc4038890706ce291c0df820280a3014401381b680a30fdc47e80eb00a101e6717834906b201e40d5407b845a28f2039c42b148901c60768a3a803308b400c406f8c9a2b2a029c16905da263c1e8404b8c9a01ea024c1d9000501160228a47004e012c0184045845a00c451d830b008a17140e18072808b076c646855d1946094c3338bb9025e291c0248ccd1576045c01882d300a628ec18580a300fe358432685af045a04d46f68d751c7e000402280cf015a01c46e2870300de02541538daf105609ac4ab81c10c7200f2029c2d31ac235d45238053009233340ed8c8d179e21b418c8031026a215c3338bb901121e3c55d8a1f01ba204c47e864d0b5e15746f68dc500de328c07e8827053a020417a85c503a2123c71f80011056070412c8daf036a0ef4038832d187e011413a4081948e00c4040808b00e502060408a3a80e70b4c5238135089200c4294815d0bbe0a0451d85a1030201cc24183c3023d022e000815c810308b448b8135018206140568001008901be47e822d026a0a6405583bf116e171c0608a3a80a700c40138a470097076c23186670b4a08b40278529026a028c1a388dd11fa186419882850e6e20d40258529124a0cec4bb8a570bf1012e04a804b0b4a08b409a81e7077e036c081404b884217e2013ca47004d01162d085d30015009e01882830cce2aac0518027147a28d402585df0002011451d404b947a199c51a82830062012c51d4045845a112418583e30fb6070a013ca3d155635846ba81db191a199c5dc86bd063200c451a8857008a2f3c044878f148e009c6668abb143e0284389852901ba0d1c43a8ddb1c5e1ad42dc82831bda157465180fd104e0cfc19c857b147616841f181e509060f0c19d85d90c5630fc0868a23016e0c540298c5503ad012e29485a107c6196c3e54045868e060c0b78031148e012c07a88350cce2aac51a80a300620112025c0a1004e02f4445835d0d9605da022ca3d045a291c22480450bbe000447585c5122e061451d404581360572018c045068e237c0258a37120e1a1c409808100621a4c45883c9017e191c3a587c903c206ba025ca3701ea20cc022817d10620672022ca3701ea23c41428a3b105235840ed8c8d179a21b418c8243106a291c4838ded1b8a01443268135147a02041168ca30b66028c1a3805911be23646668c55157602d408b829d008a0c1c3e4869b00960bd4503881d00de36bc2c885a909f605c4057839b07de2c140de80010a4901be52384491ac235d40e08e3f0116070c2ef88ea8097236446f869b0c9a37146f68d75024a1ba44598591015e20740e08b051c7d011651b834711be241c02881351476291c07a8831147a016404088130e061ee41b387b3009628dc07a883111e2241c02881351476291c51e805906ba07a40f987b906ce1ecc1a388d911be028c1168081102620a441a82f5140e0d844d9817b008a26cc09a84490e060f2413884fb0ac202bc2f980c1160a0c34475404b824a0c5c4d9804502f6202a024ca3d026a016451d400b826a0f8c0ed822d11fa271c6b08059199a32342c0800b060201ac1f785e9187e01246d78bb915760d8c07e804a80b3178c02c406d834a054a01ec667177230fc1b18ccd03b6323407e40019c7e076c2ae85e3199a176c2ef8ded191a35d46518253000229046d88dc500da28d45db81cf14761b140978d611576045c01e806d176e3154073403d81fa0cfc4138107007a28b405c81db148223f451a80970d8a2edc5648c8d01e208b41a283210a52257c03740f1988208ea05cca39187e02e462a868a8173076c6468d750cae09a463380f1041e070204bc835119501be01b88c1064a04340e9406d8002176c2ef806f105201b2037c1db002e290422085a90a520d1422286e304b602e410388ea8003216c09a88fd000236bc22085a9026a027c1168ac90a52111451d83e30736051c06d81fe8003))) (q (ReplayFast.packedGroup 6 0x3fc52085a500460fb4553839b068a29c400a8a3b0266004c020826b09da043c27483ef02d2296c05d841905de10ec1c78a530cc6177c1584023804608b451e40238022291c2958a41068a056400a801300822ae40118a4708c6101451d4023800228f200ac0130022291c2958169147606942318a410b4a02741a2803b002a0bbc1748023002600ec0b480111482291c2318a3b07de0fb43d48a3c8047106c20e843b071e10c4331851c802b004452080ff013a169435b839b01ed004e07f81690b4a004c39180150c2e008c07f8013002a185c39181690022291c52085a511ca18a4089844b07da1152011ca3505da22e407c4015802a004c3918011148e14ac2318a41068629c4086810f12c2225451a401580261c8c0088a470a5605a451d81a508c629043bc81e305da28d403088e5068a0ea43b186e3106a0f0c47e8813026618242aa8202802723f44684011826a28ec0ec801111fa232a008c015147628fc5238463001620d40138a450a86131c00884910c5a28f2008ca3b002a28fc523805713e2118c07f85a510520c040138a450026004451b81811c8216842ed8d61106a07746468ccd01ba35d442b800b05b2008c53a82eb005236bc2208345006e0e6c4b4807b094e0484088834a804703fc00a8011146e333464681dd179e1e3c42b8dc50c9a199c5dc802301fe01ec22e4023820236bc0cf847903ba03fc64680dd1aea1e3c55d800b1bda209c14e8023147900a661f80ff03ba31545e7878f1576287c0058ded1b8a19343338957177211e44138485038207140ca83f505f5009e51d8a4700ae011451e4015802228dc51d8909148d00465238011045a28f2008c027002a241c07f85a51476002c01485db069a177c465883503b2004451e80010b8a150c0c2831106460232014c46314760c041984015947628fc11a85e30029009e51d80271476015c0ec4027856e28fa00ccc8d147a328c2ae80e0802b04740ef401386821354253400b81fe002c51c8a4708c6000c035813c8023011451e400b801629040018011148e28ec0098a3f00ae011451e401380b228f2008c00b148228ec5228a470022015c2a1846f11fa271c6b080630cce2ee403680ff191a1af418c8ccd148219346e28daf1c5e37b43c780dd1576255c2bd807d0d5e1ffc01e81388023291c0018a3f0bc606e4009805a8017291c231800301fe027c0058529117611041a284a102c200441be8245002a000c5238529088a00cc1d18a36802b0e6c0ff810f01a228f2008ca4708c622ec0b083450a5212842d280830006110404f800b002a00441c18039088a0ed41a6810d014900560148a47004e00ac2ef80ff08c622ec0b083450a5212842d2808300061104224809f00160e6c0ff810f0032005411c808f025228dc018803f0ce204ec07c4019800611045238463117605841cd8027068a1694041852904b60f0c5238463001603fc2d2800310b6032400c8a3c8057291c23188bb02c200ac523800d127a1492015c167147900a65238003013e28fc05885a508c607b40fb83ed0ba9009e001824901fe000c04f800b005215fc530899d004d00a61f783ed148e118c0148237154e24f436c4029800603fc04f800b14c2009c3278a4708c616942948249088228a41a283ef0736106428583c300721acc02a83b4804f291c001852900d20922005c00b045a28f2005c00305be28fc523802706fa002c07280e901fe118c2d2804f0a520bb451c802b005200ac013800305be28fc52382ed147215c41248057147500a60b88029072a0ed41a28a4100ae28ea015c003148e009c1be800b01ca03a4294846305d60bcc2d281510056000c16f802705da01c451c402b9482005c45d8345145205841da81310332151c0158522804f000c16f82ed001603940748a3f148e28e40258a4500de00c40138a470a520e0419d89bf0755009e4928285148a28fc51c80270c3100c60188a4480df14a423180031482005c12488bb068a0fbc0b0881304b60f0c492802b07f20ed451b81b110520d42025c003148e14a423182eb05e601fc0258a41002e0224240404b8006002c42d88fd01ca03a452385291b8a232c41a88c10c8a36bc51e800301fe0bb461f8c8d05be333418d831901ba19344ab8a3f10b635842548d750f1e2aec51c8ded019a011401e819b0101002e001804b00de005c0058003148e118c2d2804b002e01bc294833b09420544098838105d60bcc42d862b0a8e1a02037c003148e14a4231804b067612842d2801707020bac17985df00de05c43378131096601e42e6885b0c5501e60008a3c80df000c07f804b002e19341f68daf1b8a0b7c52385df0a52118c19d84a1191a0bb461f831b0632333417582f31c5e37b403c815f09a613c471f878f06562aec42d8d610b96255c2bd874f03560e7451986af00de00f409c40798006291c294804b07020cec00b84630942022c09080788117177c17589630096000c523852908c60cec2508017070201e442d83ab021a000c52380ff0b4a118c027803f005209aa03cc85b0c55012e0018a4708c616942948a7505d60bcc03c804b00060b7c52382ed147201c40058001147901e65208249088222ec1a28a2907de058420c825b0786052c49e8039076a04440908a530bbe05d2005ca4708c628f40058a3a80e328fc52380571475) (q (ReplayFast.packedGroup 6 0xc51e8001081a28dc00289011195001652389ff147a00141f18a3a800b20a40008005106a28ec51e8003147e021411382df0186243c2a4853d0baa177406a80f301c6193a002ca3d000600045238835147e0b7c4f8882f08ce11942ea80c31475000651d8a3d0002005c007891a8003000c0038013030a291c2a1800b00020bc418f87a1037e00242df828f0006000418f8a47037e004c2a1822904560f0c16340018006291c00985430a52116c00080050622003400d803f11fa0e1424a8203049603ea006c003000a000401a81d90f62291c1f1801308b614a42a1800b11fa12540348203007608ac0128927049628dc12d833b010d00160018001006a07643d88013148e116c2948007030a150c0058a41013e11041a285b511fa2254101824b04f6013414a80250c250006001803503b21ec452380130a52001c00281850a86002c4ff800d007200fc0718a430bfa0cec0088a4708b606141a388dd007628dc000812b0156055a008ca41049216d406288fd004a184c037804f00e5003600181d90f62291c1f1801308b614a400381850a8623f41c28203124e019c32f87c2800f000c52380130a86002c17a88990b72009c47e833d08d201241e68529000e000c01a8c8d002622642dc833d0132014c61f831b0632079c666813f148e14a400882f5004e11a400288fd1b8a35d42a1820304962ee41b1878f01ba03f455d829d15be37b408a83470ffe1ad406f400784d600fc1c28539040623cc125831f0cbe1eb44bb878300a90016001800b006a291c0028093002601241be8a390a6206940258a41088219a40b1879f04d602641768043098e11c40828a3700661e744aa803b1202197a002c013030a291c02b8a41000a007c0038015008a003200ac7b10b9208a4115805c800f291c19e88990b7207d2002c0030f62291c02b8a410882027c0098543001623f400a87b1148e015c009800b000a000c3d88a4700ae2904220809f002606142a18006800b16fc002826a802b28dc09185a1074e017c239875f063e00540018a3700be02ac1df88cb023610d442283c7004622aa00ac26b007e0052002c005074600ea002c003148211041d08075000a2252009ca45008a004a00ac0030c6a179c069845280272914008c00303b2291c0068057000100360018673148e14a452083450882065c4d2889509420e14006839f11fa197a006c06d108223a2005c003148e00445238543030a002c0228003067a132c0068469088201045204011948a004402285290682004c00181d9148e015c0004013912a065c08784a08023000c52384411482076402b8000801b000c26580c708d2010400885b90052106408780cb0989002e010801d0682121a004c02f0f621e7a003c02d0f7e06ec017400580060d143c681d8800728ec0308005146e28f40188a350556204c001802b148200f451f800901ae018c1848a470372001c00a806d014614a41a28051073e250c2f085dd0bfe293c2a74007807a28fc06b800c800b001c002805912ce000c030802b148224044af8a4701ae00dc51e803b0b6a17842ee828103d5001e01e8a3e800b28d4001806100562904480895f148e259c06b88c1008e00dc0038c8d03aa08942d9800b147a15741b283751ac2172c031894d129200ec6f685b51b622edc62a80e7147630fc3458019057e041c01e8a3f199e001443583cf03261abc1c6805b0006018448088cb002a01b400981f100d5016e35382f100ee0fac0328a031aea29fc2c1805a80b300f45238a3b147e0e140dc80611026000c0288062807b0184001801500da016401e82d480df290404e878a80a301840368003148e14a410c400180020142036c00107ed01ae0008119149101a600080a680c700041bc405b8002036202cc0010525013e000817e80970004378404580021742020c001016500f60008140807700040484033800215e45244031800205aa015c00112c900a60008164804f000434f40238002055200bc001029d0056000814c8027000434f401180021a5a007c001026d00365238a3b0372150c163400b800e323465187f1176e315407340018b4a00445208a4708c6005c0078a35002628e43dd8011148e14a4030800d08c629042d28a3b001628f411683e302ce22d41cd85e30002051c2a5837d05ea23cc2298187060e008c38781e90512005440987231392212c46640238046003c51a8011148e2904231800d147628f41f181670bc6004c51c8529116a00042a5837d11e6061c1838453045a16941cd814705ea177c2ed87bb068a0a0c0e5825b06d610dc0fe835b06a6071c1e983d5077222241db86cf0fd209ac57b82008047003c51a8011148e2904231800d147628f41f181670bc6004c51c8529116a00042a5837d11e6061c183858514620c3c00a4017947e07b41f7810a802b16940088a41001a28ec52383e30736118c0b388b500020df41a28529038e152c11681a10bbe176c3718933006e0dac0bc8211077207e2007c011148200345238a3b068a110400b86e3090628f2006ca3b148e06f400684631145003651e8a47070614a451d81bd001e003423186d9035a0002009c013007600540098011148e14ac07f8a3b08c629042d2802307da0e6c55381330fea28d41a2804114e209ac08680270806035c26b8a6c804f004452384630a56) (ReplayFast.packedGroup 0 0x148e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000004040000400000000000020044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000004040000400000000000020044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000004040000400000000000020044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 154, 174, 182, 207, 210, 215, 219, 234, 250] 0x400040008848000004040000400000000000020044020000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x73066)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1111a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1d439833) (leaf 0x122814))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f45089d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11318f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb7d68236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11a804)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x10416f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b859)) (.fork (leaf 0x1a224446889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc29833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10ea1b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb1d5c2b6)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224447889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x20220438861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x5d03a)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d88a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1a626c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb0d5a2b2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c48821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12223c46889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f19b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x19a2444688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a25449815) (leaf 0x106605262))) (.fork (.fork (leaf 0xd219431845) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb4d62234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x130830))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x13a26c4681d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c64869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba35469895)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10615f) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea39471865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x4e01c)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10e1a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb6d66234)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x16626c49883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11518f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0x124898))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb4561234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x10616f) (leaf 0x121812))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5702e)) (.fork (leaf 0x1e22c456891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x105177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb255d2b8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224447889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba1540e815)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10d18f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb6565234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x20220430841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d479873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x116a2b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6604c)) (.fork (leaf 0x10e1b1) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12689c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0xee1cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0x18628c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb155b2b4)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x105147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462855)) (.fork (leaf 0x15a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc52895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd219431825) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea35469855)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de3ac678cb)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x105603262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb355f2bc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b899)) (.fork (leaf 0x16224446889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x4f01e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de39c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11b806)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xee1d439853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13625c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10d1a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7413b41b383662bca14dc107023e05b214cc89711322c3a141c28315f50a564b3895705fd0426084816c85271a9457842918c962bd20a5cafb0212099c0b6814b10a50a3e4b08afc8513052c0b642119b1208446c5428791122ecc443424d849a2bf2040c08115ee15dc57f428595e21e74139427784ee2bb40e582ff0b22259c2e74283904a09f63f5885484ef2bb44ab85990b9d09ce57884f3148a1a92138c16d04ce1ff4447426f8ac22bf2136caf30286105c0d04137922a04dc48d426b82860e920d6c1ad15e509a63b88267913622540b6426395f613c444d885884c3174c576425f868a095e23e845484a312045598af684972494125424f857e0b040ab424d847223cc125c92902d9091e2eb8aec848b01fc103424388fa11fc3ab40c98ac2157457680c9048303cc07a816a847f2a5c544845c847722cc45b815884732bf4477814b11e508de7d18fb2838f071c6f54235838e37a2115c1c71bcd08a60e38de4830b061467f4221830a33f2106c18519f5082e0c28cf8840b061467b4195832a33c2100c19519dd07fe0ca8cec83fb065467541fb832a33a20ccc19919a507d60cc8cd083e7066466741ef833233320f6c199199507ae0058cc283d3069463541e7834a31a20f1c1a518cd07860d28c6483bf065c624419d833a30e20eec19d186d067e0cf8c2a8383067c614418f983607040c78c0c83af070460441d595d619ea0e9caeb0a31074657384fa839f2ba4131408395d2020a0e6c6210c462c3a0e5c0e915dd071e6ef80011bc106a666a865919ad069e3af87610ec61d940b688ad115e2c3a0d0c1a915e5066e2ba8afe8333331c0b98cc8832b3394673814795e6051c580418799aa2d0c66b418599e605dc67a41838b362be206cccb31962321459e8c86819f326c0678c9c8017002c6568c9b193a060400581a3034a32b406c8c5b18d631f400581a5032e32b406c8caf192632546428c8718f231a40e38c58830331bc59d8c7081b3327464d8c511662314a005c1cb01b2069463681a318be0684627819d187e06140c18187032a06640c0800b1f623ebc5e7400b80162f720c0c18117d506660cc8bf4832b06546014187830e304a0c1c183184506160cd8c3081b306940d18197033a067c6408c8318de31c46358c5b18ba31446298c4b187230ac06c818f030a302c6068c0717f602cc5fc40d99836305460b80d9034d072e0d281a3032e325c64c8c85190e071463e8c6b18ba071e6248c41165a310a0e2cc87190a31bc59b8c70838307045fb816f17f107060c28bfa834f17ac57741a598c205d463141a3832e06846264197834606940cb818f030a307460f8c17181630346038bfb01622fe20d2c19f1859068e0ce8c3a834306840cf819b185d06860ce8c3c833f30940018c26833b30cc0b88c348337060c0cb8c208307061c0c18c10830f06540c38c00832b06640ca8bf2833306640cd8faf1f5a2f320cdc00b17b506660c08be8832f060c0c78c0e8307061c0c18bfe830f06540c38bf0832b06540cb8fad1f562f2a0cbc00b17b106560c08be6831f060c0c28bfc8307061c0c18bee830f061c0c78fab1f522f220c7c00b17ad061e0c08be4830b060c5f68185030e3e9c7d28bc4830f002c5e9418583022f820c1c183030a3ea47d38bc6830b002c5ea418397c606065748bde80172b945e8400980122dcc005417f80122dc4005417d80122dbc005417b80122db4005417980122d9c005400780122d540054005800a2c7c0034177800a2c740034175800a2c6c0034003800a2c64003400180022c5c001417380022c54001417180022c4c001416f80022c44001416d95d62b9c585416b95d22b94584415995ce2bac583415795ca2ba4582415595b2002a0a9ca73001505464108006829f207c003414d903a001a0a5c819000d052640b8006828b205400341379026001a09ac811000d04ce407800682631f64001412f8d2e001a096c695000d0496349800682471a44003411f8d1e001a08ec68d000d046e345800682331a2400341178d0e001a08ac685000d044e31e8002822318e4001410d8b16001a084c589000d041e2c38006820b161400341038b06001a07fc581000d03c62be800681cf15ec00340e38af2001a06ec5450005035e29e800281ab14ec00140d38a72000a068c537000d033629a8006818f14cc00340c58a62001a061c52f000d02f62968006817714ac00340b98a52001a05bc527000d02d629280068167136400140b189ae000a057c00709aa0012055c00709a60012054c00709a20012053c007099e0012052c007099a0012048c00709960012047c003098a0002046c00309860002045c00309820002044c003097e0002043c003097a000203cc0090976002a03bc0090972002a03ac4b1001101be256800880db09ac002406b84d20012034c24700010196122800080c7090c0004061847e000202fc08f0009015e045800480a302240024037810e001201ac06b000100ce03480008063018c002402f80c20012016c031000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x258c477433795ea156c196432f90ae2bea196caf50ec61cb2195cafd06262bec3fb88f6864736243b38d8a86332bd43b086510e610c5e752892b1d4d0c56002816a861f37140d18dc2861b365c6cc8d891b1635f45a98d748613394444e8e5286071d4457b42f785f62cd418240bf95da030459980be841f050c1d6405195ee083c10383ad00a20a3a02ec05d0a2a2bba177cafb0ab6258c168c26705a205b20d8c1b115e50bb60d187b515e62bbc213805b0341095e09f8af2845f249c4918b0e83d722d445c81e784ae2c0a0efc41f02c20fda0e2c83509d621520d2cad309fd068e57c81a3045e2bca0d1c7c115dd0666190832315de065e2b98602832b2bec05e80cd10a5061e1d48b00830b05bc26f40cf95f620a451e885c81972bd43988b950e59028e32787288017061c1768185032a0674671819903ce077c0058197034606946618cb1198a31bc0e280cb18e231bc6598cb11882310c05185a715d9032e6248c5d019e31c46378cb31962314462980cb0bb62bba067cc6b18b231a463f8c93019e32a20efc1df18f207ac06c8c8e83cf07ac06c81e7192632ac0058cc485db340468541879a3e34741768d0d030e343a176c19d19be080411081f59a0234220cec1f505da078c655819d03ce3252176ccc103c6329464d8c9d197e32cc59f8cb083c706746488c8f038a067e0c78c74833b063c0ef8c7a831f078c17682ef033a067c175818e85df0b7c62342ed85b2315a175c2eb15de305428a8c1685d7305402e8c1685d337440038dd285cf382c0028e0c85cb386457d882d1c3501be0378aef1dbe0c9c770406f9dbe01bc77042e39e96085c7a6402f805e3ddc2368f74805f00bc58142e19f2605fc7ca41e99f3600247ce41e783be31fc0f482d90346316a0efc1e705c20b7c0ef42e185b2316216fcc4115ea310c13742dd95fe37f44068dfe840f081c57b42db8cae1ca216ccc510102314a16bccb119660b56319862d02d90b4e7258e5f1cc239447298e4516be38f2168c7f110b904ce57d885710ba13c4099816c859f257c4ac8b0e859b11b453c845e85971d8c3b082668593154c57e42c7829e05b2162c89111160514284816c857b294451d8a3685771cbc57a42b9905228f451b42b595ee2bbc2b38605020e1d5a159c2a70ee60a62157c8ed15f90aae3938af4854f1ddc3bd82668543116c581429f931a263c0ac429d8d4e2bc214ac61302d90a4e2ea8aec852320dc41d815880bb0174579428f876e0ee40b5428980de2bba141caef0c0e039c301427791de2bf210bca4715f5020e1d78b45075101de6c482171b1500fe31a8637161d00f62a885ce80771bcc3778b0e801b00345688af8805f3dd47bb8a8b15f9009e49d893502d900961578afa801b009c015803b007e2bec01e8af1004a00bc006807701a60a84001808315f1066e48c8afe826334ec6a840ed8ace1d5a06bc7f102d9034e0768aee80ef00f45788afb00762bb401f800302de29140cd802915fe25d457d8af1148a2bb414782a503360a4c57c807701ae038c069816d0fce0a440ac407780ee0a9457d8aed0b9e17342ca813102b2192c57a42318c962bd20d9c8f715f904c63f382310261052e48f8b89123904c657f88030262247203bcaed00ee052c2e641ad95e606cc5a281ac84673d7c0bd8f608463039c0b640ef95de089407741f981de2bba0cdc79d15f105f60b687f111ed03a65778b2f01d10206040819b15dd047673a8e8a810b3bb40bc8eee80eb3e0403a400d853e009c015803b15f6003401e8af1148a2bcc017803f004a000c0b7808515f2020e57d8af1148a2bb414a808315f9037e3ad8af681072bc43ce82a515f61fc42ac8082810b2bb457d8295054a2bc4150827715de02041178b2f15f22bdc3ce85cf0b9a165457e82830fe2056438786a505360a72041c02902d901e60be8f8a80eb05f47c4406f92f22bfa018caf10f3a00a657886a7023a1a9200cc2a715f50036159828901be066c01e8afb00762bb4018803f0052009400b800d0106021400c832d086601d4147806e80ef041403c406f95e22bec5228aff12f220a442b806f15f22bc4522879d0b221f0414286090d4e047415c406f95e606cc0d6806f055629945a2832b00ee10ba03ac02915f600f45788025006200ec576828901be003400b819b0106021400c832d148a0a3c119803f00ea0ad203cc2bb02d901d657f897901be066c57d8af90b221f0430182bd00ea2bcc1958079046207e40d7841716010af643a886f10ad0ad6014802500622bcc0d6841716010a861508aec85670a2401e8af115f600ec576803f05430a3c1508af8851300f401d803f000605bc5778081056a2bec576828f15f2035e57d8af1148a2bb43ce82930d4e04745768aff12ea0a9414480d7054a0a2457f82b30ffa05b42ab8af485772bec144814d10a50ae607f826681af2bfc2a480d702da0ade3fe891c856b2bbc040803f00762bb457d803d15e20a3c522800302de2be41528aff12ea2bc4576879d0b9e173414986a70b2a04740a582b3100605643258af485672bfc48e813102b2192c57a4289820a0a22157c16d04ce20943f38858855b3cbc1dd8f30854f218c4388856854b2bec42a8bb310a505f67c2817d1f0d09de13b8aec85432bb43ce85910b9d0a7e5688af8853b04443ad427795f2)) (q (ReplayFast.packedGroup 6 0x732247c12f02360f82246cafb147a1fdc245c38f018a0eb20becafd049a092c2ad817c8913092c0b687f1078d121e1ff81de89032bf43fb8a9504ed11fe576896109e62bb42ae87a5079911ee2a983dc88ef2a5c57e447386fe040c15d434795fa2a541a344718132026c0ab446f8132026c1a5446d83b60764227446b89d206120b1c16302ad11a62758184869b2694581834d1601119657685590c22098222fc65507b90b461688afa867f2bf42ad83df021a0eba19ec33d067d087e10f822716191176020809b02be00e222dc1db03b2055a09ec13d07510d2e1a5834902ad062e0c58b49031911660db81bb02d5020e0418b0088af16741b6445592c62bf2227c27f0502055a226c80307a1111e3fc8afa84573c0476a822a888b3aac75f44419cfe3a6a21fce7f1d2910f672b8e6c887738b472041ff9c5a391a0f0c1e103fd10e66c78da2886f363c6d444359ac635e2219cd631afd0b7e16f8d5083db07b469642eb9a2634b2174c1ed1a4d0b9e6898d2685cb0b8c1758d9085c70b841748d7a85c30b841738d6485c30b7c1728d5285bf08141718d3c840b07b41028d2883db07ec0f68d1484ab2ad4340423395aa1472100c4a304a9063e0c7820083af063c65081d705c232e20fdc18f03f60b7c651402f846600ba187c30f005d10c67968f3c885f3cb479d442d9e563cea215cf091e3510967848f1888433b2c11a441d9d463ae220dcea31d6d10667508eb6882b39d474644139cee3a2a208ce4d1cc510367278e628817393c7324409845238e20e3cdaf038d101e6d881c68803361c6cd43fd9b0a366a1fdcd871b390fce6ac8d6e8017002c6a442218016351a100cca103f5063e100818f18ed08066398c8c83d33e340f441f59f1a3e4204bc0971a61077604b8d2e8017025c0058d32833b077468b409787e607d41108201012e067467043f383ba346a1f8c1dd1a3107a67c781e880f33e0c03c402f9ee200ba1a9cf6d06a508ce7a48232861f3d1c11942dd9e8a0b7216ccf4305b908d676e82d8810b3b6c11a406f9db202140378ee6810b021477a42299bf608a2106cdf90419082e6fb820a83ff37cc0ff41c79b82071a0fecdbf03f907be6de81ee83c336e40f042eb9aee0ba66b082e79a9e0b9669c82e39a4a08160f68d1083f732dc0eb41ed85c20b8c10281fb19b232d40f642e39a02340a170cc9f05bf31cc64441c1980e070211bcc05038107a611b81e905c23e620f4c1e91f4108de11b82df05c23e5a16fc1e91f3d08ce1198f5d05c63d4a119c2331ecd0b7616e8f5b05c63d4216ec2331ec90b6616c806f1dd50b660428ef8846b08d40378ee8846b021477b422b845601bc772422b810a3bca114c22904560b74704422b85ce385a114c2e51c490836106822905ba381a114c2e71c2908361728e228417082c10682dd1c0908361738e1284170b9471041ff83fe082c16e8e0284170b9c70841ff85ca387a0e3c1c703fe0c3c6e741ff85d237720fec23503fa0c3c6e641fd85d2376a0f7c22b03de0c3c6e541ef85d237620f0c22903c20c3c6e441e185d2375a0eec1dd041a025c66e81fe83bb340468341d783ae082c0fe81ef19b5075e6808d048383078416c82df03ba07040eb82ea867313d40228aec864f25d457f412182e6059c09e812085130ce4193828886732524180431f82e60ce40938120807b2bb42ca803c84bf097c58140098836002418f849b0965091e57685d11706091a0adcaf50e622e14397412982ee0ee409c81b70252056a1f6cb0308ba2d9422c40e981d2034a09bc13715fd0fa622e8b0287cf115458143e588be2c0a1d2c3a516010f863ac8af687bf1cb457a43dd8e562bd21ebc73115e90f563ab8af6800f001c3eb43d38d5a2bc21e8c0010fc90f3e002882282ff05fc25443cd8b9e2bb21e5c5cd15d90f260ba858c878f23d457e43c3923a2bfa1e0c91715fd0ef648f8afe876323c457e41d5828e0752124c00104910ebe4798afc82f305e44c043ad90ba2bea1d5c85b15f50ea60b98120866305e4198407182e201c2060c0c115d900e60b78038835f06bc57943a7874e2c021d1c3af16010e861d68b00873f0eac580417b82f610f20d5c1ab15e5019e00180668317062c578419183222bc20c9c19315e10e760a38aeb0cf10e6e0b986428413082457b423d800e08f21ccc6a915e10e5e3558af0872b214c57d43918d4a2bc21c7c85515f50e3642c8afa8717246c57f4387922a2bfa1bfc72915e903960728aee86fb115c58143778c122bba1b6c1710a8d0dae3018aee86a3182c57741f38c0a2bba0f1c78d15f1067e00484b283030ef41e18b0c808b011457d84f915e1025e0f98097197632f46598cb101b2060404b8cbb01b232c46598cbd0c3232746508c8b033e31bc0c18c7083032bb407d8c9b1942322c0cf8c6f013a31c204bc35103c6327464d818103c6326c1b58351012e067c6468c7303c20b6416f81dd03820bac0eb8c051646301a1b5c1e319360d445768c871916025c0cf4181990a322c0c0819e812f31bc04b8c70804f3a940138ea6831b0634578435b8142027c0ab435995da1e5c2ae826086af0c4c4a982fe86ab1bd4125433f867e055a075c0eb15dd0bae1758c1883c7078c652402f805e3dea1a9c02f1ef10d460f18ca685bf0b7c62242d985b231521a3cafd0fee) (ReplayFast.packedGroup 6 0xcfe19f8af48b6325842d8434186822bd22a0c1670a81145e28b8af488af1c1c2a98456838b071457d420f960211f4107409380a6024a2a1c54315f9129e2538afa8b731c14325839a85d70fc417545b7948a05222dac7f7147a0e3a2d9c97315dd16c62ae87f7152a23e22d7c64b06fd052e0a58afe8b5b1fdc57d45ab9d8e02122d4c34b0491166e57f88b5154e0e2a273caf109ce13721ebc64f0735034e02a80d28683191c3b083d6860f0d041a1815685572bd4155837e83070c84183409d813a060c57640eb95de03ac59280d28843108421240938126057c020459395de03ac59381f88b1f3abc2c6c5551d8601ba080c1010c322bba1aacd351a6e14141aa458b825a05b200fc021003e32cc658810b02022bb429e8aee8b131ed457744c59d3a13140424587855a2c022c2c29f0fde0f422c1c30915f511167288b5f1ca508ae222822a88ef11dc57a413b96020ee409d81868b0308ec25242ab973a0aaa29bc82d15f5136e57b8d73064612ee6be8d9286332bc4279853685db2bb464384da8423153c25d407780ee0844586406d874a01b41d0425795ea1e9418c410995ee0ddc27d81088303095c17640f781ee03e40c08240861b36641868d731af915fe6c485471b1504ae095865915e115f67598f371d8e3c9c042857b8a9e3c522bcc55902d915de5808417074915d6580841707410c0e3da8302809f013c074456d8f2e15741e641af95e606bc59281b08ac720241d14561844a06822afce3d1cb639741848e29087505361d6848b029a05b214ac6110529146607b80f9161913765788657147e0e4226dc0d903f614a464d44b58b3e143c23441b795e604e40db81ae83532bf428c83b0833b06a46918af315e2343c0df819d1a5634fa11bc23709b90c3e11b830e8843136c210422b896a136c115406f89b601ba1f8c1a907e1078626c81e084171364105420d89b20832204c4d9081107760d481dc83db06a40ce41c1838206a40f640978352025a171c1a903820b8a174c1c103520ba2172c1c103520b946d142df8352070416f42058352070410241fb835207040fd40d98352070406c42e1835207041708d7e87e7002c1f9402f846e00ba16ec23705b90b6611b82d8885712d42154425896a1092042c4db010908d626d8ecd0469155625a8f048a9f12d4783454d8b2a165c0ac4447888e2bf22a5c30d1aba359a2a3c77d0ef205b22a2caf50dfa1d8c065454387622e9c1d74541882e04fc0d0426f84de2bd229fc56b033514f66598619196114ee57f892901ce0e2a29ccaf109ce14de3d283908a6b3cbc2958f308a6707040d482df1a4513f627e8afe8a63209441581588a5b127c5818acb15f108864148a36801706a411085311a42141c296800a8a6307740054507837e343225acefb069a3bf20d4ccd519ae12d40d48af4896b04ac5784237960212d457941c195f607042838aed09ee08da26cc4d915f9136e26d8afa8a5f137c576452d833a025a244c48915f9012e025800d007114ae50d8a1902d914a665980fb1961035606a80b302b1134e57e84d315f504d60a681350781125e24b8af68a4f2a9c55983e48a4b2bc40ac864b0185010602080388a4702e406381f28a43192c1c8451d816602c41b5437786ee02dc1b54151828a0542251caf70ace128a28dcafd088e157413b4519970606ca28bc5131702117a024c00d009200e228ac41707ed117e57a876108bd144e57a87610caa0aea197cafb148e0cba0a4c32f02920e3a08fc37f023e0f7a124c25d0491137e4b38afa818b033406283ca89a32bec13384d0899f133c1d6410795f6226c26f407b88fa1182038c07b00e103c6078810703e503fe32b89c081c703fc07181f28a233c8c79941c99a6a072469b450d889e3cfa285caf50ec6156c0c742cb95ea1e8c3af815a83af3a0c74c8eae831f2bd41ee8b9107bd03b657b8267059603b206cc18f01b2075a1b7c36f0741141e11b80450381141669a86ed1a6d06fe69a81bf1a6d061e580818716b20e8227fcaf10ca21bb41cb44fd925215a41c5425395fa111c5728252821b357c6b34103821a040c1d744fb87aa046418144f98366041413b442988522bca27ac27b04ea055a271c88b175a2232270c5091115137e57d84f1149e129a26ecb011e3e0ab42168f271e6e0c3a1dec3bd15fd136e76784551da113666f684471bdd12ce1da84b289af1fdc4e044d59b121de46c544c78ebe131a269c7f1075a05340d944d182da0b443f884cf96f20eaa067cafb0fee033a266c55302b1043e137855d0181042e6598cb10216043c0b544cb82460aea264c29f0571131e3b28b0e80e73a74759407180e601c2262ceb31d8d130e02c845c898302f405a81f2877b0ef425fc24b071512f6133816d0ffa22421decaff171215ac1de40c38722030c1cb44bb9e2a12e67938f36896f0c8417b44b59eaa10a47ab430f861e0b6403c835303ea01d40f444b387662c32258c0bb019a07ca257c76302d9103e2078b00895b0c045ad82fc8957359c6be44a995f613c452284a7865e2e9c1c644a58aa60db20a8c1510785042657f8aef0ae60e2c09b810906ed128e3b183d489372bec133816d0fe6033a24cc11502b5103e1d9840f0741125e3b1856b07a90ef657f824b02da1ff41de449389e20cbc068829c892313940c241cd9482))) (q (q (ReplayFast.packedGroup 6 0x2c3a181caf70ae60c0a1bbc7b506ed0b960af815d02ad078617281e087b30f6479746339b3e07ba183c2c1049e0c1c15344a58aca129221bcd93086d101620285d28adb15b457645b18dfa19720c9c24b0b6104c6098843283232bc41af836703262c840c8419d833a18a22d4c5a90c5118c672e86308c2f15ec31944058c2e364a1c4c5ab0b1a08d411b41d79d6639142d58e5b046a075c11b438387122d041c1421b88ee09da0bfc40508ce0c4410d817e8c0f057430343ab8fe222541d5423988ee08e232ec79703c5190e5658b0287830f0457a4617864635d201fca39007d001600285c0854f05741534215844a03920ebc63103ae1632109cd891b1615fc10a82130629074e02e81d2879b185c1e6455f9a1e2bc45798d23037e190a222c631088a157a32dce450c8908462aa82108cb33acc74185ab1d3208d42c782368ca736ac2f4464d9a7e18a2322ce5b0c61190e17381308c8301141c7417592c205d21ecc3d91e610c3e72f84190c4e1084743842d1d3a0c3a31fc1311ad112e60988434861f15f418741ef9b4e07ba1edc42d0af612e418743d987b20f6c0b5417584ce05d231ec24b097a05b41338bad0fe20f3a31dc1bd02b2143c0c2443d8fee28f421e46398446072a153c1d90c0d09a615382688a0308cc280463795262a3c5874347849e0bea082ca3d152a0d1c19585530bd604122b7c15908af15bc22b443d8caa27020c7c43b0879040e57a855b0206063a30dc9290a850b6e57a8a9505b50d666c483591b1513b65658af8848f13b43098246870b0e241c284770c3518d63fb82ae8a7f2bfc494853e8aa31c442a842ab95ea2a5432b82aa8c3f10642104617817a0982051c55d152a028a2a8c5710aa1137e2c885990c3d120626f895505fd11363f7844c85a315742404175894e13bc168404782ea05b2006c00d008d185605b83ca8c0722345be88908be72c0c231847507c90d4e3b18761098e22840b6407586a601d2108c6150c2e084211bc617045208da0e3c6150c2e071a299c6030be614ca319c617046d0c3e30b830e887b185421e44158c2a105208ec615023907062f981c085c717cc30182e285d317cc17442e58be6180c17242df8be6180c16f42058be6081206cc5f301b104c6301813085c3180c2f982e087e7180c1f9400b8c06002c6ac8d7080f3185c03c40758c2e01d2318c6151ce118b63018d568c53180c6aa46278c2a39ca312c96109ee0f32240c9610901188e4b985090979173e4b9850f110d0ace06585ce84d30acc1348298808f011c01c462196060f945a8837c852b164414a85d88c3f2bbc19082fa8c3b047c126423984721822182c2fd16720c1214dc239053512be3b084ae8753049c1d445cf87be056c23b85ce8c3704ac1bf4503849e0df2248c503092110de21b81ee8c33111471e461796023df42428f7e8c2b2bf47338aff117239a2306cd830619182e0a38485030d132e09784ca86b31d9c10a8af6832b2bec0ca80cd176a0eaa14dc71d06b20f3405e829a8c130dfc14d83de8c0f049c09e460595fa1fc42f646039a9616f46a6454b95ee35d46c0854a8b872c0c2e183e682cb15ec793416382ca058a21cc43903c117fe6c482131b1517ee190809505fd17de2f98aef193a14a410245f58522138a176c2c305f507ee2f981fb05d917ce637809d18e1174e6b48d7d0ba516f62de8af88bdf155472445ed95fa25842ae82ae8bd720c441a81588b872da4150453d8e0a1c1c0ac41fb83f6036429e8c9c8b77059c0b4824e86370c6c18582fe8a9f07bc6c98da687030cb42a741fd824e0e020a0c141063d07be2e181ee838f170c1fd8d83038e365c2048dab082207f408e8555083239242108e5f085a39cc2dd830e83c3170c0f045e98b8607f2203c5c3080d104e2e181c685a702840298038842338c472582d3081639cc2098e8708323a742108eb3085a16ac108830e8bcf263c1eb410d9b2e0c34191810c8bc72bec13382d109e2129a082c10511ca237c0a645478a8e2bd22efcd350dea34da2edcaff0ffa24940a545d789aa2bd22eace51114e394a2e9cd951aba10d22c5c0c30b160e5a2e8c3d316f20e5a2e7c381025704ac57a45cd814e02ac244457995fa15e412645779602050c2bb45c9885209aa2c9c07d0b25171e580842704d511965658af885272bb41498b7508c91716576863109de0f2a2e1cdb5043a36ca04bc0971a4634aa214c429160111ae2cb846a8b83187c312816c8b7f200c287815889bb2bc43ca84dc84d72c0423e826a8b7b1c2c57a41bd8b3a167c0ac41b9837a06e458645518aa20db21e0cb0f0eca2a3c1ef438795fe0e1c5dc83c08b773a1c79b8e9d1e4e3acc2d5857a8b53343c1758af11a7e35040df8d2105cd153e08f816c8a433abc75883171d2210fa200c80d15fd0a4e57685590c220a4a1fdc40107f636246c58d811aea2d4c6b944d9952a2bd2215c8351132294428784e2884b0104578816f00720564022852080a301445804235846a10aa105c235084907be0f7820a83bb07746a14097812e3512215c54f085508a62a78f1680df01bc7558ec4841b083426c82291c7516161068e368aab083471a406f80de1552042cec90109121657f8ab3090a2bda10ec58515ea1ea410e8aec8b0b2bc43d38af48027004c2d4408f811e16122c0c08d0b01) (ReplayFast.packedGroup 6 0x6ca031cacf088e2bec522806315f625842798a35071d018e5768aff01a228c4576806304ca2bbc0008afb15fe2bd4084864b0376133a084c06100022bec2438af50f2a0e44275853d02b612c41bf82c902b20e6c2e3800115ea14f4031826515de2bdc39f811081a303445778af5088e107c276864b021216ec1fb8361041e28c4245410995ea13b43258aff083e099417b832702122bd4333864b0ca22bec223841f159628d4310837107ee059c0e2410994622bec57f844715ee1bf43da8573096e22cc41883d10212100412883650a4d0ce638285ae81a32bec2438af50f2a111c20f82650bf60b0c2dd831307ee0dd419c86510af213c414e80d107290ce62dd82c315ea1e54061839106720b4c127856f0ac62bda2bcc17d049615e22b7caf50dfa174c0ad80af01161c840be456383b20482245cafb15fe0b0c3ca8af70dfa1ed4245859f03c5122e57b86fd08ae17ac26783d10802158c1cf8251028e0c0a0e2c471095a0c4c0e2848b047605f21b2c365074513b657d848715fe2bd43ca8447083e030c1c884eb09da0b0c2dd83f706c21a1c4188a3115ea0f4410787fb0ba62bda276ca3115ea1e542438397018615bc27685bd0e12079c58044ed95ea2bfc3ca815b024a1a2423884ed09b22c02344caf50cce2bec20f84ad062605f445a862106ca083a2b7cafb15ea1e54243839109d6030c57f844715ee1bf42e9815b0ade02ac0578aff15ee15cc17b832702e60e6c238873f095a04d41c38313146a04ca2b7c4b7047620c42b746878586115c2678173049e11c4342c059084915be3fd83d0899f08ec2b744b7837a1e5437e85730932004c256815906260712258c06304ca2bbc57f8af508ee2a2433383e504a204421ccc1690d090e2e2678afa840f2bdc11282068663141c32640f981f20cc201dc03b0539099613c84b68403080413242b58b7a078a088c279093a0cec24382f706422bdc1938aff0ae60e1c18187b509f62bec2238a4502121a1c088838b10fa1ff415a816c87171304291839882130e2c57d8aff021213ec04e824b095a13c4258831307291a1e57d81bb0475164e3298638840f2bdc23e8143040d12ee6b384bb03dd065e3da819687732bbc079859282732c0409c83b9030d1a160b381568563016c190889d0561173e6ae8d670b9e2bd2341c49f15962c0a340cd930a8119f63368c868c73155431c45018a02074a33dc0a50caa10aa33cca3d105228da274caed0b2e13a206ec591089902ce06e80b3053d19a63348af48bef2bb464385f68bdb2ee42f64217842e088233bce5f0829189674c86248ceb10e41918af48ce70c2471445ad8b5a0e3a338c7f710bd063e71e8309031d0d4e44f835286030c2c18e83008cdf359c26d466d95f620a40ba424984ea09222b3c56701bd19ae1c58bad0335189e3138af4828307640a046698aba1e5c159466788ee2a24310430d861a2bcc20b8b008c372a5427cc55b0c35053627c814d036519962c28e488c4f15743cb811e8beb2e2406f45d38dfa12bc0ad45cf8866101205fc51308be087413780be8b7f117c12544d983b2097a26ac1db04bd10ae37e84af0e6507a6092824a80f301e40f4430d893e3cfc57f842915f628f457c8acf15922b2c562830d0cca28dc4c6898f08562c042138af288572bd426c87f7085210ac6878af5032a321c0fd82eb15da39e41848e3d1aea3dac75d8317085207b404b800b15e214a45798d230abe06fc3268d9f1ada152c2e98d5d0ca607bc1fd8435041a161420885bf087207846c48d8b09aa3274134877d0c46115c2fa45bf9c663a3c313442b95de115c2e781bd12e6056431d85bf0856138c42581b3120a199c11746259d663abc2d586248ccf1ebc1b5466590522bea186cd0f03da025c0058af1093e3cfc57f8afb15f22b3c565866515ea2bcc0df8d231a5619346b683fb06460c2471e8d9f1ed63aec18b8e79032a321c0fd855f1ad2360c1868653041a10446ae84331b2607bc2c28e271c623a3c31346659602109c57945c189b607ba2b6ccb30b8232c2274caed12c213a42b6453f975a14fa331c55b0ad60f2232fcb6b06f9028e57a87050f2e028a32cc98d05a1192606c82e68c733924318ce5f0b0118b6747843e8c53093c0f346279c92397c20a84190c4d17564c7870f0c9219841cd443b8c8a18c42ea843b0afe10e2042c0850469189e72285810c8a3a7432c46258b1a08da2f4ce270b29173674f8eb28b67138c05a84a68b2b07fc18486448af32e141e3455192520f0a054c0a9012215e2203c5950aa1092615f824885372bf438d829a841b101c106441388260832204c407081107d6209840880f301e40fa44158c4e10522d8c6271d1116063138e8683bb07743164097812e18b22a0cdad0bd1137e6a0862882eb05d457d44b5813a137a081c10315f912564a9832712c625841808aed012a16ca226c5b115f1091e1238aec85a322cc226408f8c4a2bb2045c0af0b99021e045808e8027021c2c040118022004a153c33302c20ffc28a41cf86860a9a0bfc49502fd06561688afc817b02f40ca41bb905612d207ac54115e5019e20081ce8087010c07a81bb009a019a2e7c5cf0add162657785190c722c32027caef01ea013a002ccb3196200140854499812a16240f142d595da0f2c2e682d48233046424c465d92d2)) (q (ReplayFast.packedGroup 6 0xce457a43bf82da092c302413795ea1e5409b40f781ee0efc1e28518878f1ed457c41e99c8a19140f48e5284130d6410441c59e4e10bc1e3416995e605a402981c4832f2bbc4b9819684a7094c57d4209864615fc57b80030bfe05aa02fc4af0496198c0b64037806e017c10441c38a0a011c0e14575864a14622b7caf51aba19ba2b2c5bd0e12079a2b1caff0ffa0e1a2acc66b15fd064e11d81928aaf125c25e44e1850209fc270844e8a93294452f84c68a7f16e4325873f02b5138609f833c87530a04049433d82ae0cf41d4436b8f0e1e2c1b5426f913613820d4c3b1035209bc060443b960211f419a813a83d3191421d88a31ca1019e3168eb080c301840f480668a732bfc2b58929154e22d429f859a8a5f20dc32c42a19606197c150451780122bc2196cafb065a0eb2288c1610a2912162428b0089fb16442ac89610c2213cc3ce85d883bb077469a809703da343c6868b4d1a6d0e6604e85a283a32bb402281d0807700ec5784105820a2bf214dc71f05350db62bc8afc817f145c05f42e187320db216fc2df05c10dc60528370824b049457840d781ae2bc227cc0af0cf513b62e98af48933027424c443d952a10f20e2c1c515e504be08d812e832f065c57744d989f22bf2261c61b15f9129645b84a4815302ac05443e195ee17d41f042c985922bba22bc27b098509261a48248880f22dc2034289916e115a141c1c90511005e00e8017038503c65808335041d01a614180f10f061e2c1ef406580ca01a41d242cd9e16185a149c5490525062e0c58af082cf059c16644d58bd22bea247caf50a7a123c1bf42a5888e0a92269c33b090d00c65788a4509e600c2234c1590bd606f4234431995e2291418c44cd8dea0a7211ec23d15e911ae57883198c960c62196cb77071908f62ab832c844720d423540dd81ba2be207ec22301fa08f2249c493160112fe5a481aa896f0cd458044b189c602c4253449384b6171a09bc13715e9123e23b8a870c41122e4988939161d120e0b38aa707cd06d658081b502d50b8617081ee846311cc265816c834f08c445481a6821b359c2a58d830219120604e82fa88c7258c57d441f852218ea202ce990b563abc2bd858d1e4e3c4479b810907f30b7418943d182560874022869f03190b860fd83f11a5619346b482e1080a2bd21e3cf3707470b6418941b195e606c40368458872b258c0a6438f8c9e1332168c53105a10dc605384ef052908566ba81e080ff2bbc03f821486db055c22782d286cb2bbc64e852905d1063e713818e862700bc03a868300f10a4e2b2836c83930c4c29741c39a6a34dc57981c9038509ce0a38401074909962f5808702b1094678f8f131e463ce4017807900ea042416e424795fe13ec25f40078f56001a118c4c71156069a0dac28f04b60e8a0c0c49d04c9059e1288afe8293058422c81b4825f04bc2fa848e826f154c16d41358f2a195c1cb41338b16040e2ad842a81af124c57d40ad8f5608ba031c4ff035500260048acb1605002656780088077249c01d40118c96133a004cacb0676018c580801102662bbc13c86830bf6025418d8311146a107c2dd83f7144a2bfc190805b00121e5457a400987f202b457b8009026a118c2c4406380c62bb43ce82790d0628d4512801115de0c8404e8481090e2bec2798273071e1fac118854c815b09e4577832115ea02542dd805b0dfa035c0d181810396093c05682d281af107c13c85bb07ee0fe4243831115f62bbc190809506ae0b0c02d8af5024a035c494855b020611dc09a8af7092e15ac3b180df0792182c07d83b5039608b42c4413595de025423e80e907d202b40ec82d3049d035e57d8267075a12a406b413384f20044577868306420bec04e826515ea11fc57d401195960042031cafb08fe2bd2008c33b04f21a0c57d8a45090e052457a879504f21a0c2438aff15f6291409a8a35158a28c4564813300220afc2dd81370d0e05bc275824f072207640b340118d0604d451a8ac514622b24099862104f2107c123806300222c02123c3f706be083a0a4caed0f3a16444b084f3048e0a4c014816d146a05220b3c12b024104de3f5816707a1049657a8651072e04940ad413395ea09e457d8a45026616ec57f82bf15ee1bf43da8795078e1a1c2cf81e282672bd457b879504f2121c57d8a4505ee0c9c580836515ea2bdc37e87b515fe115c3ca809d0b3e12b4189813308ee134c1ca837082672bfc57b857315f60f94293824309fa0e1c09b84fb034e04ca1e3cafb0fd6200c1e84395814a0dd632885d286e32bec0a6817d0fd6149209acaf506ea28c434182c315f6291457f88b711662bd43ca806306e22bfc3418279090e22cc1618afb148a2bd43ca836515fe15cc57a86fd0d062bec13c82f7064e1e5404e81bd095a16e4325831302b6030c2e9873f0fe204d451a838a86e32bdc1b88b0086eb2bb42c8847f15f5004600884d507310dc613c801109b21354238815707321a121b2c6fd0f6a078a1b0c55d05b50d4629c815885930d445c781f284a7258427982a4848b2c040a18574844f10041c341c3838605aa031c06315962c0a100c225048900ee491824b09e200ea0f4c20104a5002624182270011018e13c833b093a018a0e2c22504d9059e20085c68223056c1cb80c303d104265808f1f055a1442068c3c70e4a) (ReplayFast.packedGroup 6 0xa6a05ec0bd15d90d862458b0285c70d8457a417992ba05e20a0c14115f909f613e8afa82bb057417140ff95962be2035c56b01fd01860358060825f04bc57b43f5814a151a1f7cb03060e122a1f5c429041d0a564b08af1006213cc14a43e3847e05f21e4c3fb07910f762098d5d0add0f463298412879315bc20943b181b20fc21a2c3450a210d6657b8d73064616e218ac359002e177c18a437795de327429481c0867b0bfc0cc8afe863f2be4011c7b501b900860108023003a12140da418b843a062a171c13f063d08561718214831f063c57d432d9c7a391406542cd9e16106c21084c505990ade15b8afe82f3225c315817885b71744578407f95de0c8403f40e9816a185202ac05501d10a662438516842b19d410a407f95de016c03f41e1888214820b1c1630679013602680ee831b2bbc0de837682ab2bcc21381430bea089402d84be82832a5431a412b84523c7c793868304a1049e21c81e10bae1412033ce7b0882019a07fc55b0ec624a41e440bd95f613bc05e83ca8197111432240c195f6226c2d9403395f61fdc1f183f507de0a0413f8a25146a128457a80cb043a00cc0658af50182032c57d83e307ea0fac5188a25146a03fa060caed0f2e2be2019c4a7075a0cb42318aed008a2be4565879516062bc40c6837b024e113c238824f018200cc1be40ff912e055457a8a950fee2be4564878f0256156c39180ff04cd04ae57f865915ea055454a8ac9173e1e3c3c183dd0532195432783d104ce12940ac841f030a2bbc02e886310ce04ac2b58aa1070d04ae57b8561160103fe2d789c081972bd407f8af9028204ac32b8af101962bca07fc0ff15ea2a5457d83df05b62bc42818af902472b24562826881ff2bd454a8afb1462156c2a28af915922b1407f826904ce0aec091843c81ff128451a8a2d144a0ec42a28af5152a2bec3fb8a310a06185c07f8af08a8b2bd438b8af902832bd413c8afb07ea0fbc1408a25145a28d42508ac9158a2bfc32c853d0b6a0504258450395ea151457a85030ab6154c51a8a2515f612841d88b03146228b430b843d0c1e2bfa281c28109420ec41f785c916062bd454a812b06fe0dec09385bd0a0517260658af28a8b28d45128279145a2bfc32c84b10b910ec65658af88197032c5658af881972bd454a8afb0fee0fd41f78281146228945168a3509422be45648ac50c022bd413c8afb144a28b451a86550196156c1338aff0cb212c41c740cb946a28b45128af904f20ec457a8655158a2b2457d83ef050212841348267019615142de8af70242146458043b1894e0ec405a84e315fd0ec613c8aff15ea193c32a8a9515f61fdc258824b04760ec2300c9c1028218a457a86170c0118a6300837e82832bd413481408c2f2bd42ad855316062a542658aff0c1f2bec3fb83ad094e09e4140865909c612c405a81590bf605cc12784948c030fbc14085bd0dfa2bdc09085191601050657a8a9505760504580442395e606e40b081ae87bb2bd41ee837f0f3209a214ac7970aba0a52194c98d15ea0a7c29e8136833f0ca4211819e8beb2bcc02d84270ac10976580825d0b8d172629e8af88b6b2bc452684eb0721151e0578546840f0b0c45a837c81b72c0457b842915e60894103814301b6068625f81a0838b15ec0e245a98b6a2bea2b7c10d0ca5103657a8a950819157e0e484ac8917116c0f340ad95ee0f843db80ac828316f438486fd16062bdc0a0851888f705cc2f5440d95ea1c1c23d440b89163a920d5c40b081a186472441a98356326c06c85a90352157a1e3cd5d0219096619080950c2d06c60f881f701c906ae58085f515e206c430083c715ee2bd4579819d02be2d240a18225035212ec2f481ab0abe17fc1ac804d01b207ec0b58c9d190e09642e4856e878f0f1c64381fb0b5206a42af42e783f60b9a1e3caf50c1e036464e83c701b9183e2d481a90abd18063008c9d01b216a40d4855e8c0310a40ce81a90abe07ec6438af50adf2be42c8856f0b7a1e5c2e9860115f515be0ce8d9f03de06c4578856f15e6016c2138143044a12fa0d8c1b115e915e62b989730c1d06c631481fb190e036464e85bd0c5a2bdc57c85910f2e06c40f181a315e6016c0a1857883632bec31481fb190e18b457c879701b232742c881b10c0316f40f188290c0217f40ce826f111612ec44a857e8c5b18a40fd8c8701b232742de862d15f216442e9462d8c5207ec643879715f113e63cb855d152a13e2314c5a90352157a1d5c3ab15f5005600780150bd1186e13f82810bd1185e27a8457068d184612183a48bf720a425e41b18bf62bdc57a847d085217d45788af3033a050c11284bb06b206c2016c02d08b517ee57c819d0352157c06c8c9d03f6321c2c887b5089a2bd2101c4850405158657981430ac10c3e2aa84111c92047418745f5866a2c0225dcd751aba367c25d45e98c66116c2b745d99a5619322e7cd9f0ca5136e0ed84db0c6506a62e78d9f03dd03de57e81b308c606a2075caef01ee03aa2dbcafb09e616da2e9caf90f6a078a2dccd811b2d16be5098a17161d168e71e83090cb5070e2ef81c2860715742ec4203828e080c18145798af22bca27dcaf70f6a15cc27d459b95e604fc2bcc427034114663148b028917122c75345058bfe001218ac5ff062a15fa13ec96104f90f163f5853c8673)))) (q (q (q (ReplayFast.packedGroup 6 0x35d402881db03b2367c6ae809707f62bf473c855d12c20c5c41483090436389c0fa84651ed601dc0ec81db066a2bbc112847d084e097409d801900fe0b9402581b480ef38f4208811d00ee0b0c221808b01060edc0a482091e7e16e42c982cc80ef164464e83b1088a357404b83fb1c4e07d4208811d1ed62bdc0a18aff062e1574785833508fa103c15685991d762bbc6ba8f1f0f2e199c310846700ee113c79f819301b2343c2798a45067209f42a640779d760a9c2408f3f063a0c94166807701a50146580833515f601740fe809d0b222bdc0a1847d15de089401b8aff0b2e1e5c57e855d12c208fc0f5851b09b209dc3f5854d0a7a1ca432381130912000c028828f0852105c10b838484f3017421481a08107020c030838281a718c42dc80d284371e5c5788031063229142fe862c83fb2bec187879700262bdc07a8b0115fa25840fe89610aba1c2423e83350b860fb457f82c3043609e43f5816f0a790c3e3cb801303c505f64b0855d08fa07ac11f817d0a3602ec277832f070909e64b0847d0aba0cd42e1830703d608fc018824c84db0c1c2e14131826207ba130c4c707c107e60b984f483bf35d42e8419588ae0c1a0c9c5450a0a194c18740f58b7a078a051c279093a134a009c7870025027e5778095003901fe577835b00fe055a009c683002500d605186270325004e130801315fe2bec57e8195013e0ffc0b08f0b062e157473c83091d1e348c005857d076234ac2aa848707f6068c3cb805d067600d471e8b01082e09b407a82ad03422bdc6b9835905822b3c71383231d761024208811d083210845658f6b1aba359c6be86810bde18c474e8eb30b5615ec2178f1f1e4e3cdc18982dd02123c442c68eaf1d323a0c3228e451c62136c2e1837d07260e1423b81cb95fa258422385ed0a35027e1308aff15f62bf40ca8b01055a2b3c75d8f3f1e160c5c2ae8e7900260c247478d23001615f41d88d2b0aaa121c3cb805d03960c8c5658f6b03be0b0415f82e51e3e07e4713809f04f638f46ae8d671b3e071a04fcafd12c21e2404f426195962c0a0fcc2bf05820b9418b8d230016121c1fd81a30c2e093c1ac815d0b3600542e78e3d0cca083420886770b65077e3cb8afd0aba2bfc57d81951602072c0ef8d7315963cfc2be8d23076234ac2aa848700fa3dac1918acf1d760c5c73c8e8f00160fec6ae8d671c4e10246be8681094a367c08e85c10915077e39d861483972c0457f8afb00263a3c691800b0afa0ec46958555090e0fec0d1805d15ee15142818e3d15fa2b3c75d8f3f032a0c5c73c830915963dac2e7820d0822047416686311c4e17ba04fc05d08ba023c13082d30c1d00d613c81de80332bbc19084f5013e00d2009cafb15e21e5c0098a450bf9004e57f8afb002600c418c862c80272bfc57d8afd15e213cc0d1805d08fe0c0c2f28aef012a03ec0fc8081002600c41258a450346179402e8aef012a03ec0e5832703f2020457d8afd12c2157457884f30f2e11ac29883ab04a6006430483c28c5b165c57e89610a9a08ec3f5836c8c1323443044035806a039214cc279053118ae09c81b480fb3574086403795de2bdc03e803703f117d62fa80268c53153c18a81ee848335d41208af68c3338c41d1448b9c62122a30bc73b060e2c0430ac3350cce0f7a307c5e515dd180628784ce8bfb02e405a829c8ba318fc2e845f58dd6102a2becc9d0bfa326a281c143084e0682255caf10cae0a1207ac2a701ea113a245c2cd074712fc28142419aba12ac120430392c20c0a1a1cd751afa2bdc340848b062a357425c424183de0c542a741fd816e02d418140f3885a18c41d1404d868607f200ecaef00fa03cc0fc401b803a006c5778241012a0132042caff1d1e0c5c74c8eb31d5e02121d1ce9d0afa0e8a2e8cd7d03dd071674e841b1d6610842d581c48403080457b45c986b2357c08643038f2e0c0a2d9c631059908c65788795018608c22d8c79503760ce40ac45af95ea2bec522850b04c605b4257865102b61e5457c43a7889e0a9a090c09d05f9003e007845b0241078605a838c80cf0784033439f96020e9c5b5839e8b0b367c329444b9ed6112c7b445818cee148420a45038c62140c290c6191c89013e5778321009d0e262208eb50a420e22069c6530bdd028657780a101a513de0fd8d6689bf13dc57d41fb83f6137c69182e68ad72bfc2b985408343068457941ef9aba07bc57a45618f0218220f7c54f03de0c8c6ba84b889e305bc19444cd89e213322aac64d0a0e03622a8c4b90a0e10d22a3caff0ad2154226bca4d09ad08566ae8214826b04d4578454588c6152a2a0caff12e60e1a1a9c353095d0c2e18585888293105c0a4453f9afa1a02168c2d102b1036606c84df1a461922299cafd032b1fdc54a85ed0329145e1d883f107e732740118c8687930fcc1e443dd888a118c1fd83dc87a3111423183fb06b20f42282c44508c60fec2a583d083830ec40e045039cc21602270ce610b6110567308414898b397c2d841ab8b0a06aa25fc5851c9512962aa81aa891736542a041ef9b2a07ba0eec1dd1ad5121e0ee8d6c801707740054097812e35aa231c0971ad9111604b800a886714cc21944358a6610d2175c5331ad107ee0fd82ea87e307ec1f840d981b20baa209c70f0a7d038e0b084e080d3038c034429b8e3a) (ReplayFast.packedGroup 6 0xf2408685cf15f6389c51e882906120cd425285ef018219dc20c801b15f620a451e80c115de14bc54a85bd00ba07dc0d880ef064e03ec03584bd0caa17543b0845f081a056405884b10b5a218c46f88cd0295006e00d84bb1c6239143228049082e01b40a440499d763cfc5658f6b024e39e200dcd890426079400d401d952a2bfc58080070b7a2bdc57d8a3d10521fdc00e80370c9e263c2ea85e7066a27040a383bb0056088401982a6803b39e45768acf15fe2bdc5778e8f062e2bec1848c8707e211146b9832307fa389c1bb8c9d0aaa118c1e384090b9e1294095801d030238f42f78677083218c474e8eb31d7616ac11a8acb1ed63c7c0df8d5d0236359c6be84371c6239143228e831d323abc2c682291e4e10c4128822b087e063c6cf843880572bdc214888507421214041401d80ba2bb4567812b003a001c57f8af71d1e321c1f884451ae60c8c1fe8e2706ee32742aa8463078e10242e784a515f628f441487f700562b2c7b58317152a3aec78f81bf0b7a0afc1618e79009217a4261811d1c7a367c08d8e310c3214d420c843903d23a740c78e831d6610fc04280670b5601bc115804a825739e45768acf15fe2bec7138c8707e20ddc64e85551e7e2b2c7b58317037e3a3c64383f1088a35cc57b832307fa118c1e384090b9e129408e84191d76357408d8d671afa10dc71881270b2a367c21c41279d1e0e8c7418e9d010a189208dcd5d15da35cc64384b906ca348a089c1d501bd040627d855681eb1d8c2b340e58b563dac1ed40d38c92348a05bcaf10f2a195c51f80c3016d02ee12782a0816f02dc1c8407180e21162003c00715f502e664382e715da12e409340b7816214040e84007800e2c0203bc6fd0931012e216812a8083099c1e7402b81760782003caed15fe001c57b847d15fa2a54015833500962bdc23e833503d6130c3fb8a95147a0104414807715ee050c100822504f219e407182a680ef2bbc01b87050c9e0f5c4e0811b07760fac311404b95e2195c26b83bb048a083c21486788083057419a845715961462015cafd000e2bdc23e8aff069a262c0f583e707da26cc1b48051041e0c342788306800f2bfc51e8aed0dfa2bf454a87f700ee0b0416184c3000e2bfc57e8a95147a26cc020898f131a26cc03b833515fe2bf45658e8f1cf23dac18b8a950dfa321c1f88aed00ba0574127816f08ae117400e802b053e133c7138e3d05f23cfc2a98c9d06ee0c2475d85551b3e0f74208811d0832012c23e83ed06520dfc1b9837b0315012e64383f108c60d642c285ef0c623a7475985ab046a08dc2c68eaf1d323a0c3228e451c6217046ae8d6680832bc43ca85fd0169001e02082c309860cd402e815d049e007433c8007085210f450d820f0095010657887950cae135c2fe8499072e16d42c5812d124a05141b6804102960994193817306ae113c00340b58b6a0a7c03fc553008224942154077866a2bfc57e8a950dfa28f42418077016a01dc19a8aff15fa2b2c0f38c8707e2357404b8359088a0c8c6b983fd0542119c2e184790be6120c7478e791ed60c5c3fb8a950dfa28f457681bf00fe38f44148309159e3aec05b85d50c9e0f5c4e08d23028e34ac3268d671afa1a041068411023a10640418aef06ca025418084b91b3e10dc21c86651c660cb43188e831d3a021474c8eb31d5e16ac2c682371e7e105c21140b795fe0cd457e8acb00ee3a3c0f38d5d054201fc5678ebb061238f464383f1012e0d6422283231ae60ff41b98e79062e2bb401b8c9d06ee15542c28d9f1ace08342e084110cca047431884191d3a3acc2d582351b3e00dc0df8acb1ed60c5c1918c8715da348c1b284b9087238cc1968e831d323abc2c680b700660d1205bcf3f046d02d657887950cae135c09b850b0bfa132c15582bb022216d416883d70e7a1564466849a81071bf43da856b16fa128c0768879058901fe05188850cf101de19a8aff15fa2b2c0f38c8707e2357404b8359088a0c8c6b983fd1d1e39e47b5831715da26cc4c78051037e01dc71e8309006e2b3c64e83771d7615542c28d9f1ace08342e084110cca047431884191d3a3acc2d582351a460d9425c84391c660cb47418e991d5e163411b8a311e7d01de56589b300a20a841bc8acf0492263c0ae845708e2055c2af8171053e17ac05885a880a32bc43ca85b50651012e08d8a1714261d843fb8a950dfa04bc3d587b7059e06cc56280ac8093220c437887d019e052c25388df016a16fa020c553116e150a003ca3d1052099c51b8a5114be21e443f814b1246249c12580b7017202d4338895f059e131c3c780068073177465940378a5e180200ec28108b9006600c8afb15fe14ca00ccb01028611f400c86fd00261e5c02e8335081e2bec00e80f503ee076c0f8809d0b2203bc0728aef06422bfc10d827908ca2bf42ae896100820afc183844305ea0b94041845d0072012414784df006d010657e8321064e0cd430a85f30c421d843b184670bf615d4074401d95f62c0419a847d00321bf43cb805d15fa15744b0823f009602742c88aef044a2bfc0f5821b1596022c0e785190c4e0e040af800301d20074020828f0a6e05f2025c0190026113201bc1010795006657d8aff0a662c0457b8143066a11f457d81fd0b2232741d8844500ba02745778225006e3a3c2cc8ebb15fe)) (q (ReplayFast.packedGroup 6 0x25cc2b981330aba139c1a8873308560a7c090839a82672bfc4b9828915e21e5451f865701862a54081808300820a4405b402795fa2a5457b8af1147e1e5432b80c309ba2bfc013855d0b9613e4099842a804f009c69141218e7e158a020c973131e17540b687f50ffa27040a78041176e222205bc6fd09da056c3fe8353111d009e2968aff1cf22bc451f87950cae030c09a8ac51592009c5678ebb001e2bdc1918d0d03da327406c846306b235cc5778c870b0a11141fe820d0a520bac6cf85c103560474042841b15963dac71e8f3f1d1e3a7475985ab046a08dc2c68eaf1d323a0c05b84391aba057a013c0270dd217d2088cafb1c4e0522007c00f093a00e2067c5a1024101064b9888e801f00e419d800f00820a9c58040338032020a007c00f006501c61838070808300e419d8afb15fa00cc580841701e2003c02085bb06c61452020caf1149a1e5432b80c31602105c1358401152a03c43fb8aff0aca11cc0928111030214ac020400f9602105c23e814308da0a0413f81d5049e033c00741d59602105c078847d06d211820c0c0c308e604940b6414195f620ac1388267030104ee494855b0986050445c855e806700cc57e800915e2028c01c40cd819a04ea076cafb15ee2bbc2b98973094603b4138813b8982129a099c24b027500ce58084a102662bf401982a683a70c5c73c811d02de106c57d8e271c62168c093413395f6128457b8aff15e21e5432b8a4d095628d45168a310106030c271889515fa2a5409984d6820702ac08141c595ee1bf4130419f88f208b40cf40659b3e1702016c0650059055e580834b04ba055a0d9cf1f1c4e0ab47b58f0b0c7e170471885a31d063a7c75985ab0af63c9c79b831305ba0424788858d1d5e3a3c74c41b18a12184c2bc419195ee35cc191853e831704747b5816f1d1e0b320c2c26d16050606272838c81e73c2c20484a50bde047430f80f282fb1a04191834281e73c2c2c183d901e5058e28585e282c32bec27e817480f70eec4e0407186662bc40b0814308b601ec0b18071032105c600583fb1aba07720b7ce2715f638f4184863882bf2bbc2948c9d06ca15420a5c0ef0dfa1e542f180910156156c3b184ed05661a8415241499c62168a09dc7f5055d04be2e086188257131429084e082372bec2798a45105209f429e8afb09e6291441487950aba129c0918614822706ac042811d038903ee0de85d281df1e5405280af06e902c60d580b1010b38f43328084819f0d741b740cb837a061205bce331c8a032a058c11d0599027e6c583f51b11023657881bf1a1e321c16f81ab023a0b341d182151c65001e0038038810b18c433986188107001c01ccacb160500de19881fa805718fc6cf85c08037389c26a81ff09c1001e00d8af1000e00ac0048afc8057001c00d8af109ba02c451f8875110a28dc1948afc800f006c5788a3f0f2a001c2de803900562df45628ac9146a28b45188afb006e2bf2015c039000e00ac0ec81db15da006c57884dd008a02c451f87950cae030c2de8aef016e20a4567846d05c20afc000834f060a123c57e812505dd00e657f801b00562bc426e80b100722bec57e8b010cae2a54144832909ae0cd402484c88073006c57f8007016e2b3c57e8af1147e1e5432b80c309ba02c40e982330b4a147c12a85bd0a5e0214092813702b20e742f3403795e2195c54a812502b6135c2398269058900ae00d800715fe00ac01c8afb15fa20a457b8af109ba02c432b85bd152a0a2401b829f1602179c2ea833b09ae105c0a380830776023201cc02b15fe2bb457b801b159e001c26e80b1016e2bf4578879500ee28fc32b85bd152a00e414f82d109ae2c042f3833b077608c420b8147029e033c1d08455089200cc17e408d890a0e8201cc5bd026d00ae57f8af700362bc43ca8acf190e0fc468681fb08c60d6400385cf1c7a195c51f84dd01620e5c06185bd1e7e2b2c7b5808d15f620a41848ac515923a3c01580ef053e0af401c85bd0be2174a01ccc9b01f62bdc6cf85d30072027a046c01b15e228fc5658f6b1e7e2bfc5768af70f2a2b3c64383f11a1a07ec2318359000e173c71e84dd0162195c06185bd15de327405b81d30a5220a4184851f04663a3c12a85a5010a2b14564811b15ee006c5788795000e321c68681fb07e2118c1ac85cf147e195c1cb80c30b7a02342b8812b15ee1eac3af86e9022504ae2fa8d9f013d046e14f8399057a2bdc6cf81e3013e1eac20540fb804e1ba4205402b960220a457b8af109ba02c432b8a95051200dc19a829f0992179c2ea84d7028e0eec01540ef8f2a16f42ce85d2813f321c1f881fb08c60d6422283fb041a104473d811d05d63aec57b83231ae6170433286311d3a10740eb8c871c6610e46ae8434810b2bc42de813716022bc432b8a95066a137405887950b7a0a7c264839905a2135c214887910fe179c1dd8147074212141c38747056901be23183c70b9d01b63fd816d00cf04bc21e405d958a2b240d3401b80362bf200ec5ff0bae0014174401b95fe2c040038a95003a2d4400d850f006e0a24327898f15f628f43fb833513820eec122820f08521322025c9c1009310a41dd820e8037321c1f88007003a357404b8d9f1602050c0ec81db16a22bfc18b8acf15da01745778c9d06ee025411282590aaa3a3c04f82791c7a) (ReplayFast.packedGroup 6 0x12c22d847d0309001e01c849f000e2cd457f8af700ba15cc57d8afd159e0a2400786fd0fee28f4580801d084e009c22b8a950072020c0168033106a17ac14f81730c9e0e6c12789c1028e010417d83bb064e089c1cf403395f62b3c59a813b03922bdc2b987b505121bf43fb8a3d152a00e42d4848d075a00cc5dc88b305da0abc19381990a3a0354059838f0baa0b1c4e0403395ee15cc3da87f7147a0e5427d87f7147a0cac1ca88ff1206175428e8264800f00e424f805100ba2bec57f8afd159e0a240078027003a115c01c80830066001c57b403385fa019c57b85730f6a2bec56782890dfa28f401c82ff05fa04ec19e83271172093c2cf803302e6133c14f80cd00da0992033c47b049d017601c8aef093e00b2028c039093e00b600e8321012a003c57b86fd15fa2bec3fb8a3d004e115c54a8b0115fe00e41ab802d159e0bdc1768051049e09dc32081730aa617aa028c09506422bec1ab87f7147a109c22b8a9505ee0bb4127827702e6154c2f58105075a05dc28982b1043a096c064402d812a0c8457d83570fee28f40c182ff117220cc32080bf0299003e57b8039093e001c57f803915f62bdc29b802d15fa127c3fb8a3d004e007422b8b01001e2bec29b8af70fee28f40e482f305e20eb402e8af70ae61ed437e803907c201041ea400f801e0114320895f0a6e2bec51e84a715fe15cc3da8acf05121bf458084270072020c25688b90582093c1a58173027e014420083a504862b240d34051810e032c132400f801e2bec57f8afd005a2b3c144853715ee1bf43fb8b01003a109c0138457152a00e42968ac5095a22e4160824f069605cc09f8051131a0a7c07d81bd0922087408785bf01ed014657d8af70ae61ed429b86fd0fee28f454a803900ce05344ac853715ee1bf451e8a3716020a5c2a4861080830cd430583690a4d00b6567852d1b3e321c1f8844515ee0c8c6b983fd1c4e009c0df83770c9a118c1ac840915fe003c2c284a51cf2047457e8ebb15963dac18b8f3f1d1e357420c8d670b8238c409384d50872057c691401d990e14b40078acb159e020c020807f005a326c57d83091c7a389c57f8039004e2bdc6cf8d2302e207d420883f1037e34ac32684630a96194c2f7867715fa0a246ba8ebb1ed60c5c79f8d5d1ace35f400e8e310b4604ac20d806900a213240dd8d0f0172063c7428e9f071239e2028c42914520142034cafb0fee28f44b982890a5e2a543278655099e107c0a084e50156156c2b4806906d6158416440518fee28f454a8b0100f603c2016cafb061238f47138039004e367c691817103ea10441f881bf1a561934231854b0ca617bc33b8d751d76014457b8225012a2c040a1842901b602245808af708fa10a406d802d034102260d081d9012603841a340519aba009c0df83f11a5619346b38d7d1c4e38f42f7800f15f620a457f897315fa367c18b8f3f050e09bc3fe857f0a9e38c42d1812b00a100762a7801d03dd01fe64383f100822bfc00780271b3e06fc1bb864d0a0a118c2a586531c4e12945678ebb15963dac2968afd1e7e348c1b281df03a5014620d8f6b024e39e2020cafb061238f464383f1088a009c0df8d231a56193423183fb15fe003c6cf8e2703ea104457e852d010601440208d0f05ce18fc30686530bde19dc5678ebb15963dac18b8f3f1d1e106473c816f1d3a3acc2d58235046e16347578e991d06168c7188d5d0261010657d88290fee28f4144852f152a1e5432b846904c6040c02040519a46321c1f88027037e0ddc326846306ca18fc306844507f62bfc0078d9f0ca6083473c8acf1d762b2c7b5852d15fa0c5c79f8e8f15f6389c0b784a51d3a047420e8eb30b5608d411b858d1d5e3a6474185a31c623574098404b96020d2412e40498c920fcc173400795fe025404e8077032e1e5c003403395de15cc16440278072127c57e802700a22bea013caff15fa2b2c02488b9160200cc01c8027084e2bc451f87950cae030c0258afa80a32bc432b805080972a5432b80f1098614ac26b404980722c040198027084e0cd407883690c4100ce5678afd15ee009c5808aff007200cc45c82c100fe2b245628af10f2a28fc32b80c3152a2bdc08186fd026a00e419a804915de1ed40448af70f6a15cc578879501860eec09681530b160544125814512d6012c0cd408993821fd40b684af022e0f8203fcafb152a2bc451f87950cae030c05a404b8c160712024caf10f2a28fc32b80c3152a040c37e8499026a0c8457d85b50fee01fc26b812d0b160db40a2835703f20992019caf10f2a28fc32b80c3152a040c37e84990abe2bec2da87f700fe0a7c4e0858b029e20a41c54027804e00e419a8b00804f2bfc5788afd004e1374297853d09d62bea013caff001e009c57e80390a5a00cc05b8af1147e04d432b804b0112263c1cd8117073a19fc0d28a9516022bc451f87950cae030c26e803905c6074415c804909ad012e007802715fa012c578865700a22bea025ca9516022bc451f86570f2a00e409b818105221fd40258a36816f2b245628af1147e1e5432b80c30dfa02dc32b8a29145e138c1a9815a816f02dc1cd874102b502de5788795147e195c06186fd026e056c16582910eca02dc15e865c804f2bdc37e8af1147e1e5432b80c315fe14b45628ac915fa2a5429780270512))) (q (q (ReplayFast.packedGroup 6 0x25cc71e8af70dfa1ed42b98795004a343464d80d916020cd45228e27159607b424f8289062e3aec747801d1cf2011479f8417005222e42ed8043004100a657d8af1037620a44b98acb0f2a15cc37e83e501de11dc285805704ce12a412585fb02da0adc5158413047500965788af70ca21d8416d811701bd008657d882900a205b200ac0251602109c003833515e22bf40048f3f06422bec5228aff00662bdc565879500ee127c2b987b50dfa0a244b988290376007401488b90bb6019c57b83231ae634340f6844507fa389c57d897315e2127c3ca807715962914580833510520a2437e87b50ae606ec00e80291172176c14a8c8703f6118c1ac840905823a3c73c8f6b062e3aec03784a5023a0b3430c801509ea0d5c06b82470042070c01582e71a4501167b58af7064635cc22283fd08c60d642048411023a0b3431885ef032235746b3404395ee151c13980f480532bc43ca86fd0abe0f9406b80ef08ee142c26840259602001c5788afb148a12dc01981bb061220a457f89731c7a389c57e8af715963dac1918d731a1a07b422283fd0f2a01dc24f85730f6a1bf4144801d1cf2010c45c85db052a321c0fd846306b21024208811d00ce001c58082ad1e3e3c2c75d8e8f15fe0c5c20c8421085a0afc16088b915f612dc4b98e271a1a07b45788795051201bc0b782cd1d3a3cfc75984170b7616ac2bd8f271e6e0c4c16e81091e2216347578e991d06168c71880150bd2186c170805307ee011421281070052200c2a3802480872bec184882912e638f45788a451c4e2bdc56583231ae634340f6844507fa1bf41f28d5d01de11dc04b81610a160d646438267081207ec2548411097a04745168f3f0085019e11f80ef0b5e142c5d385e280c33cfc089405792e62bc43ca85730f6a15042b1880302da13040c685230c960f4a027c7b50b2206c200ec48504860e1c2b1801d095d00ce0198afa80772c041568f1f1c7a3c2c2c1819280672bbc0198225012a2c0419a847d0076013c1dc80568077127c5658aef006600ec0038e271b3e0c2471e8b01066a32741d8844515fe2bf418b8ebb00c2357473c8f3f012e0fec0fa841100d22c0419a803315de00ec03381cf00322bf2034cd0f031603642b740198032088c4148a4509e609f429e8253088e129c112811b02460b0415f824f0cd20b9402981890359019e24f803b0066001c57f8afd062e321c5658e3d0612367c64e83b1088a0ddc2aa846307f62bbc71381f508222c0419a8ebb1ed6357473c810d023a194c0b780611e7e3a3c166406187520a9c13f83ee80bb0d9c28a813d089d00ee5788a450f2a00cc57e8aff0a5a2b14564805d050a00c418c84f3003215744b0803b053a088c11d854301a21c643f5854d02b20c0c14980c70911017664e8d0d01b2001c0198acb1aba359c1d88463021a39e422283fb15e20c2471e8aef0a522bfc57e8317190e17dc219817d041a1044713816f00ba367c314405d96020ab478f8f0b1d7639e408e841b084210b47b58e310b463a0c74f8eb31d1e101202bcb01084e18aa028c2670951010e7478a4515ee0c5c75d8d5d01de359c0c8816f059a3dac45a8aa70a72178c133828309520ef2020c2670c7a17f4271403380663a3c1608afd000e2c0419a8acb1ed614b45778095193a3aec6cf8e2700a20c8402d819f084e01040bf825902ba04fc224840f074a061c1da80eb0b120c2c18d828b008603e402b828e80a3367c6b98c9d0762111457b832307fa389c0fa80331d1e2bfc57e8e7915963dac29683171d76001c71e83090822047402881bf009a3cfc166816f0ca60d64231864d193a0ec46958d2280a32c041568f1f1e160c5c73c8d730762111457b832307fa389c0fa83091c7a104408e8419084210b45658f6b1a1a036423183590ca605bc74e8eb30b5615ec7938f3706260b740848f110b1a3abc74c8e830b4638c42e08d5d1acd01066b983b1088a2bdc19183fd03ea39e457f831715e2343400480d91e7e118c1ac8653094a047416680410c3101361608b01066a0ffc28884170072038c09f844308920e94030804c808317046ae8d6680730ffc227851080672c0419a852d159617cc57780950602367c019817f00720c8402d819f084e0bdc2c481b90766100c146817a8073367c6b98c9d0762111457b832307fa389c0fa8007006606fc5808acb055a3c7c73c8aff15fa0c5c75d8f0b1c7a0c24208811d0082367c019852d1052001c58083351cf22b2c57b86fd15fa2bfc52280391e7e0ffc51680c101de052c24a85fb0a1601ac46581670a750106687819d08c60d64329816f0836108421681b30c92348a01cc3171d7635cc64e83b1088a2bdc19183fd1c4e07d41848e3d082204747b58d5d012e0d64329816f1d1e0b32019c0070a5a2b2c73c8f6b193a0ec457f8afd062e3aec5788d0d01b2118c1e883590ca6389c252811d0066002479f8d5d1ace1704747848a80672bfc0038afd062e2b2c5808c9d1a1a03641d8846306b2194c73c83d11c4e129408e816f055a3c7c7858ebb083610842168f6b1d1e3a7475985ab0af63c9c79b831305ba0424788858d1d5e3a6474185a31c6217046ae8d66805b3dac75d8e8f0599009e1378100803b200c292400f88de079a003c00715fe2bec29940078072127c565803916020074003802708ae) (ReplayFast.packedGroup 6 0x6140088d0d1e7e036401d40018006001c58083350066001407f8e791b3e025464d83b11c4e2bec0dd8a4510523dac3ca80770136026457f89731d1e2bf414483171d76002c333800f06c2046c69181d90002321c69585b1099e00dc2ad864b0076056c79f8123007228b42548125097900565788d0f15fe2bf40038003039e025464d83b101b2118c0df8d9f01322c0419a83171d762b2c24f8d231ed601f41ee80390c92357473c8f3f0c7e194c09880b0800b127c0028e3d1d1e001c0018b01055a3c7c57f8afd062e3aec7858afb1c4e0c2400a8afb0612389c0028aff006638f47478003160211f400382ad066a3c7c57e83171d763c2c52281bb01fe3dac00b8e79001616f429e83ed0fd6094c6438d2307e234ac01b80111e7e367c0c9401796020cd42b28afb037629143ca83091c4e2bfc4b98e3d055a3c7c18b8ebb1e163dac0f38e7903b2076c6cf8ac51592046c64383f1002e06fc01c8f3f032619346958d22802f389c58083f115f620a423e83351d76343409281fb00763cfc2bb846d145a100417e826f0c060bbc1348614802b343c0f68d9f002a3cfc73c819d03262b2c7b5401595e22c0423e8335048a0a9c140827f076e01c2008c2c1160211f419a82450b760d7c02e400b9602000c003803315fe2bf419a8afb01fe22e473c8f6b1c4e3a3c1568f1f062e3aec785800b037e073c0268d9f1e7e004457d83f10762321c00c8c9a8017357473c8b01066a2bec07f8f6b148a1e54713847d024a3434522879510522bfc4b98b0100163cfc1228577145a0eec2008547008100461848e3d032619346958d22801707b4222809707f61e546ba89731c7a3a3c78f83171b3e00ec0fd80d9190e326c2c881e31a4617e4695864d002e177c1aa83150b72194c07982b7008d001624f86fd06462bfc01989731c7a3a3c0038b01055a3c7c0018afd062e3aec7858afb1c4e0c2400881bf1b3e008c28b8acb190e11147b58d5d1cf2025c1fd81f5001622e402685db1e7e00140e38d0f1ace1e5407780210c9a174c2b6806b0bc2326c0e0400b96020cd473c8f6b039e389c23e82ad1e3e2bfc18b8ebb1e16079c01481db00160112008cafb0dfa25cc747831715e234343ca8acb148a06ec09280151172176c01080910a8e13b44018010802b2c0419a8e791aba3dac3ca8afb0612389c37e8e3d055a3c7c75d866703ce00942e9800503b2076c22a850d019d002e01c8f3e800b07b404b84450646367c01181c7190e13da001c49f1d1e389c0038015037e00cc57b86fd15fe2bf418b8ebb0006025404e84991b3e145c64d87951a1e067423183d106b2194c2528acb1ed600143ca8d0f19363a3c7138afb037e2bfc57b83231ae60c5c75d84850016028c6ae8f3f01a6359c25c85c1087238c426a81ff097e105409582cc80172bdc2b987b50dfa25cc4148541032e21e401340059cf2047400280a31e7e034c166863f025d001673c811d15fe0c5c75d816f005a01440268f3e80073a3c7138afb000e2c0415683351e3e00540198af70f6a1bf41918d7315fe2bf414483171d763c2c00584270146115c79f8e790086005400584571602000c224815d049d000e0198af70f6a2b2c06e8f6b15ee0c8c6b98c8707e211141fe8b0108f2001c00a817f08ea002c0198aff0dfa121427d85730f6a090c3b38129000a125c1018e7901463cfc2138e8f1c4e2bf418b8ebb12e615042b18021080212bc687839f000607ec1db816b08c600741ac8c9b0812367c3298d230119010e02788b9049e05cc0ae85eb08a6367c01185171ed6321c22283fd03ea01143ca8a4501de03ec3f589730bb6098c021816c809f39e40198af70f6a157c565804f01ba321a027caf7064635cc1f8844507fa001c5808335002a028c79f8e27055a3c7c57f8afd062e3aec7858f6b07ce0f946ae8477012e0d642048025008b0fc468781a903f601bc108402595f620a437e8a4501de058a005ce8f1c4e2bec00a81bf15fe00cc57b87b515fa3aec003804515f620a457f803312e63a3c713800716020ab478f801502fe06fc57b85730f6a1bf41918d7315fa0c5c75d8f0b090a080c23a8479048613ec24b83870ac6009c3b2876708020084257842914be294443c8129073e343c001804f1a4606741db81ed02d6321c00582e708c60ff431f8359032210240128065003a39e4026844b00c101165658e7900a2013479f804501ba321a022c3091c7a0c5c1f880450c9a34ac69140519cf23dac57d83091c7a389c58082ad066a3c7c57b83231ae60c5c78580291a1e07b422283fd07ce0f946ae81a908ee025c71883590b46102474184111d32047475784190b1a1084788842d0212014464381fb00de05bc74e8eb30b5615ec7938f3707f101463da86fd0f2e16440d8823d0c4e0efa014cafb105225cc37e8795159629141f280ef08ee0cdc13385e30952129c4ac895f0bf61a842a4815a804b2bec414897315ee15cc07681cd03e5007618081b90966086407e401580662bf475d849f002a326c0148e791d1e2bc40048f3f15ee1bf43da8aff0ae61e5457d8025064635cc68681ed088a0ff471380d908c60d64204800716020cd45228acb1ed60a2418b8973105206ec0b0801d190e04e400282eb0322129408e82cd0c32367c2e040298066001c57e801515f62bc40dd830915fe)) (q (ReplayFast.packedGroup 6 0x2c57c400d95fa2bd4006802f15f1003600b849f1602005c001800d03b2076c5768af915ea1e5c2de8af302aa109c0a18aef0b22078c0d181a100b2055a006cb0115da2be4013859915fa2bfc00b800315f6003413a827b004a3c2c18b8c8507e22bd457b832315e6348c004806f0bd2389c71884bf1b3e35cc00781f5094a160429b8961000a06fc6ae84b90872006c0518f3f15960ab475d8f1f1d1e0052006cb0115da2be401385991d762bd46cf8e271ae632141f88af70646003c0fa8003002e2bcc691800900de129473c811d013a3a3c25a82bf05820b94224845101463cfc18f8aef00b606fc64e8acb055a109c0118003190a0fc457a801700de2bfc5768f1f008617a4015800d05d2007c0da402795da2bec0018af515fa2be457f801715ee2b3c64283f106462bcc691800900de11fc0d48e271c6212fc6cf8d73001e07d4252858115962c040d48af301463cfc1568ebb1e3e3a3c021402595f62bd42748aed0f2e15744b080030b7a1fdc05e8a950069005e3218af8800b2bd4576831f193a000c2de8c85000a0ba400b8d0f1966169c12b4019993a005e6428aed05ce0ba40138d0e800f0b6434180068007000c5818acb15f1002e5658b0280072be4567802915f22bcc57f849f160200940018acb006d000e57980291602009478f8c8507e2348c004846300162bd457c8aff1d76000c5768797093e2bec79f8acb15fa39e42998e8f0aba258427483171e16005c161801908fa08fc08f83c504ed006657d8af515f22bcc57f8aed093e00a456585331e162bf418b8b011d1e39e479f8025061238f478f8c8507e2348c004846300163aec2c38e2706b210246cf84110ca60062012caf515f22bfc00180af014a2bb43cb849f15f600c45658ac51592057457e855d12c213a40168af70dfa1d84203803305860b0415f824f05ca13d4012831f15d90096577832105a6137c04783cb0f1208e41f083e9022a1984121842b02b202045478025007e0282019c03b06f900a619a8b0080072be4565803315f62be457a8afd15da25842ae8aff0f2e127c01c8afb093e2be40148afd00662bb44b08af515fe1e5c3c5859115de000c5804039879a0104580400395e62bf419d847d04be01040f5814302d2105c0c2823f0b760cfc05381af15e22914001403395ee2bcc580802906762bec24f8af915fa0a64414803315fd00a6580802915f22b2c24f8aff15da2bec57e896115ea15743cb802d0082024407480c5105219b450e84e280532be457a802915fa00be57d8aed15e213cc3cb896109d200f4017402995f62be457a8afd15da39e457b8323190a0fc46b9800f1c4e367c0fa8acf1d762b2c79f849f00722be457b878915fe00a4580403988fe2bcc6918d0f033a2bfc0df800508c618fc1ac81910b82129408e8b01055a3a3c0218f1e80532bec5768af515fa25842ae8af90dfa2b245628797093e0cd401c82c3008e024427785c5079618bc0148a390cd900e619a8aed15f62bf44b08af50aba2be437e8ac9158a2b2c3cb849f10520a8423b823d07be00e43b2875f034e13bc2e28045161d00a657e822f0051011e57e855d12c2022c01c84af00be09340738243047d00e657e824b12c21574244816d0072081a022ca39094d010e7138afb15fa39e429983170c323c2c00a404195fa0cd423e81eb07c500ee23b8626807311dc302403795e62bec5768af515fa13a401b833b15f600e457b825f058200c430383a6806f20a45768afb15fa258457a855d06761e5c01d847d03d608fc054824d04ce05d4074803680772bcc0198af680732bf42ae87970dfa101c01780af014a0a9c0ae8381050211dc05d4037943e138a019caed15fa101c57a86fd15f613a44b0855d0a660cec3cb802f07fe0a9c0ae8281049e0df423b81cb047a0e1413381750776287c31e80e909c5005e1568afb061238f4713807d03ce10246ae84111ace04740c88016805f2bec57884f3063229140128158805b11f419a823f09d22bb43cb89610aba07ac13b87eb0a7a0f7c313837f0c3a0a6c2778371013a153416a8aef02e60c8402a8518805318dc1d740278b6e0b5a012cafb106209f2010c0970015002601081fa800f0024003401d8012163c03c8f110039008e21381b6803b042400e4001959e0002001c4ff0005008628385d8800f001c03c401d85ba001a00cc11d002f05bc00ac41900e610840724003800605b2008c57b085d003e22283fc801711141fd40099ed600ba003cf6b00e900160248af880071334578400180022b2c581400180062c04000804b000e127c002400795e2115c24f8af1066a2b2c1f7400580022bf40048f3f0f2a000c0038b01066a124c21d810b00963a3c23e8aff062e3aec57d8e27148a001404a809b1b3e01dc07f8c9b08b60fbc6ba8f6b076207ac11f8d0d1aba39e426c80d9012e152c6b385050ca635f4252811d059a1864120854f040a027c33e40058002000c58083350b8e012c07f80050002000c0ca8aff15fa22e457d8a450f2a2c0419a85c70802050c23e8187076a109c207803312e60a8c14b82a91052151c1ab82ff0636178c188821f00c500161b0827b05460bda000ce8f000a005424f80051b3e025464d83b11602000c00380ff1c4e3dac3ca807701363a3c23e833515fe2bf418b8ebb1cf200042de856507da) (q (ReplayFast.packedGroup 4 0x1400581d903b6003c5798b01093a0e9a007c02f15f9002e57c8acb1605001657d8aff15da2bd42998f0b15f22bf418b8e7915ee0c8c64283f11ae6003c0068e2715962b3c75d858715e6348c78f800908c617240378409094a05bc08e841b084210b400a8afb15fe2bb457a800b15f22bf42748af700222c0419a8af30ec202bc0528ac5005e00342ae89610f2e000c2de83ff000a0acc009834109da04642238017047602b406840159e7e001c79b81650b563a3c039401195f62bfc5768af50a662c041568f1f00223cfc57e8af9001a2b3c75d8af7159600bc4148f0b062e258473c800b064632141f88d73001e000c7138af31a4606fc00484630b9201bc20484a502de047420d8421085a001c79b81650b5617347418111035200ac522816100310046576800315ea003457c8aff15f62bf45798ac515ee20a42ae89610f2e16f400287ab0f6e004c00b83c1045e25a40bc8014800b2bec57f8aed15ea14cc58082ad1e3e2be457e802f07fe002c19d800d093a2b3c75d8af7159620a4785831712c239e41918c8507e235cc00780031c4e2bcc69181bf0a2200246ae861b08c617240378111010a10242528d9f089a3a0c08e80050b9a106c25c85ab041610e40b28011031e3cdc220801c802f20a444c8a5109c500562e282708017) (ReplayFast.packedGroup 2 0x2bd4579800300022be2001c0031e7e2bec00683091c7a367c7138c8507e2357401081f508222bcc6918009012e04342e785ef0cee2bb457c8aff1e3e2c0457a8afd1cf214cc18b8acf02de3c2c75d841b055a10842168005000e3cdc0b285ab1d1e01ca002cacb15f1000e0018af915ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000044000000000000000020085010000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000044000000000000000020085010000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000044000000000000000020085010000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 76, 84, 86, 91, 101, 170, 174, 207, 230, 235, 251] 0x800084000008000000044000000000000000020085010000410000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

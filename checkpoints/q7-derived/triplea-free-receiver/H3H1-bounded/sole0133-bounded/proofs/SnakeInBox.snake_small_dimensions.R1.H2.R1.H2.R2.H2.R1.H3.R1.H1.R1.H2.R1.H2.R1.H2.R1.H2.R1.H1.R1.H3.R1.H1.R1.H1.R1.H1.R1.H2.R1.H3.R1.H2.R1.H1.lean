import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1696cb29a)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1be1842f81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a23346588d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x123816))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15229c43827) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1d21e438869) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11519b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3043084908a10c21041802) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xba15429815) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1857032aa)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b817) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0x10a17b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca33462885)) (.fork (leaf 0xe21bc34831) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023c474871)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba1340e80d)) (.fork (leaf 0x10f1b3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 97, 1] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x152874)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742c851) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a444829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444887) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c454831) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x2bd)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee19c31847) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b635c69853)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2a452825) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1151dd)) (.fork (leaf 0x15a2344280d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x16a2944a835) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1706d95b0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a25449885) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23d474879)) (.fork (leaf 0x15229c52829) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f8bd)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23846c8d7)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc3)) (.fork (leaf 0x1622b454891) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x158880)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1e43a855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a24446885) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0x380400610b816028020) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13225c49817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f236464899)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f89f)) (.fork (leaf 0xf21c434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ba35469895)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4788e1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21dc33837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225449885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc3a869) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61bc35863) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x3105209411021441004) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x115197) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1111c5)) (.fork (leaf 0x1e21c434831) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc216428821) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10b131) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfe1c43782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c236464899)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21c434867) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1e43b857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15e23c4380f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x19231c24847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1c21842f85d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a2644a815) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x124898))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023e46c879)) (.fork (leaf 0x1d22a453829) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x18e25c47887) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x73)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2b5)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11a884))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xf21d42a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1161f5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23744e85d)) (.fork (leaf 0x15a27446885) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x620b414825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x181efc5f6)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x16e2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1aa32462845)) (.fork (leaf 0x10716f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19226444809) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc59833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17626c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1dc33837) (leaf 0xd259d244))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1161f7)) (.fork (leaf 0x15e2a453827) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2dc59837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 59 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1be1fc2f857) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x106a0b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e29c51827) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21c434849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1be35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c619c31823) (leaf 0x119802))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d197) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e234458871)) (.fork (leaf 0x1c629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c4788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1161b3) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c21842e859) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1e230458831) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x63e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xce18c23827) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x17a2b45282d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a175) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452885) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(finish h)⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1736df2a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c861)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1f21e434859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6604c)) (.fork (leaf 0x1622b454831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x18ff182b0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10e1d1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc21741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x380400610bc17028020) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462845)) (.fork (leaf 0x1de1fc37867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc68871)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23644c859)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11221404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1161e9)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1aa34c62895)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b63346584b)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6785f)) (.fork (leaf 0x1a625c4a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17e2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a25449885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x1f21e43b875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47a879)) (.fork (leaf 0x15229c52889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1171bf)) (.fork (leaf 0xde1ac3182b) (leaf 0xbc571238))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a824))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x60040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22644b895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c234464851)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x17def42a6)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c21842c821) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x13225c49887) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1de1c43784f) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23846c859)) (.fork (leaf 0x19222442809) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1201c02803)) (.fork (leaf 0x16e2d459833) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21a433849) (leaf 0x11b886))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2f45682d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a29442825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12223c46889) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe21a428849)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c28821) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x16210418829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1aa2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1822f458841)) (.fork (leaf 0x1de1c43786b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13222443885) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7c078)) (.fork (leaf 0x1822c454891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b635469853)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2a452885) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2344280d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe21a418829)) (.fork (leaf 0x1ea2f45a835) (leaf 0x157ea854e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1558fa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464891)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a16f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c476871)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15623c4688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e21c07807)) (.fork (leaf 0x1762cc51893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21c434849) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14622c42883) (leaf 0x129822))) (.fork (.fork (leaf 0xb215429815) (leaf 0x42004)) (.fork (leaf 0x1622bc5388f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x14e86c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1a23346584d)) (.fork (leaf 0x104177) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023e47b879)) (.fork (leaf 0x1ce2a453827) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a424829) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x117183) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea15429845) (leaf 0x54028)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7787f)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc28831) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23a468871)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0x15626c4788b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12223c0880f)) (.fork (leaf 0x1141b3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1528f4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742c821) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xe210418811) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744a885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21bc3382f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b235464899)) (.fork (leaf 0x15224444885) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c454831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x2bf)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1da2f4568a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a452885) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d452835) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1508f0)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2e859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023846e861)) (.fork (leaf 0x13a2644a885) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1f23d46c879)) (.fork (leaf 0x1622a453889) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5e841)) (.fork (leaf 0xd618c2582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646b899)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x64048)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x158900)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19231c43847)) (.fork (leaf 0xfa1e43a835) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x15a29451885) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61f43d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32462885)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023c477871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1b23244c859)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x105159) (leaf 0x9211404805)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3045f83f)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788c1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21dc2b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10d1f7)) (.fork (leaf 0x15229c51827) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x340580a012223044010) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x16a2644a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19216424845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1131a7) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1101bf)) (.fork (leaf 0xde1ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105208c11021441004) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234464891)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b45588d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19e32463847)) (.fork (leaf 0x1e21c428831) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a2cc52835) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1538f6)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c21842c851) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2644b893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23846c899)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a454869)) (.fork (leaf 0x13a26c4981b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x128820))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1da2f45688d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1e43b837) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15e27c4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0xc216428849)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x151872)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2c821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe210418829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2644a885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a46c879)) (.fork (leaf 0x1622a452889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21bc3582f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18e29c47887) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf3)) (.fork (leaf 0x1e22c456831) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c648a9)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d232463849)) (.fork (leaf 0xfa1d432855) (leaf 0x121812))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15a2a452825) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a27446885) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15229c14827)) (.fork (leaf 0x17a2d44a835) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 100 [99, 116, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15587a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1660d419813) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231442845)) (.fork (leaf 0x108a0f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b474871)) (.fork (leaf 0x1c629c528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13623c4688b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x6a0940a805)) (.fork (leaf 0x16e2cc51833) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd219424829) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17626c4581b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621c42883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x116201)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1181f7)) (.fork (leaf 0x16e2a453887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1a626c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346588d)) (.fork (leaf 0x108177) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ce2dc53827) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21a424829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ba2744d895) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3105209411822042804) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a034)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac31823) (leaf 0x119882))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1d239c718c7)) (.fork (leaf 0x114197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21a428831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1b634c6589b)) (.fork (leaf 0x13a23445885) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x15e23c1780f)) (.fork (leaf 0x17a2d459895) (leaf 0x15369f53c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1c21842e821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e23c4580f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x173ee02a0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2e821) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3746688d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x124818))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023e474879)) (.fork (leaf 0x1d22a453889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x14e25c47887) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x70060)) (.fork (leaf 0x1e2304588ad) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2b3)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1121d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1151c7)) (.fork (leaf 0xf21d432835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1141f5)) (.fork (leaf 0x15a2a452885) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1c628c31823)) (.fork (leaf 0x17a2d452835) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(start h 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b817) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2384688cf)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3a05406805)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea35469895)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023c4708c1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1dc33857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1141f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1a626c4a893) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10915f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746c861)) (.fork (leaf 0x16a2744a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1d22a4538a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x118a2f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11e22443883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x43)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x18c711620)) (leaf 0x1822f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e238468891)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a865) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x15229451885) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a24446885) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 62 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x16e2644b893) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x17e27c4d88f) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c23644c859)) (.fork (leaf 0x15226448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xf21a433829) (leaf 0xb7567236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023fc708c1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc33857) (leaf 0xd0599244))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a22444788d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf21a42c849)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c21842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225442815) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023045e841)) (.fork (leaf 0xfe1c437867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444887) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0b807) (leaf 0x1d236464849)) (.fork (leaf 0xfa1d42a835) (leaf 0xccd92242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ea2d452895) (leaf 0x15aeae55a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 43, 75] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x184f022aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1aa33462885)) (.fork (leaf 0x10c16f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23b468871)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1be36c698cb)) (.fork (leaf 0x13623c45883) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11e22c0780b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21c434829) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1b235c69897)) (.fork (leaf 0x14621441803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4c018)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da344668cb)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3394089ccfb02273444089ccf5022733dc089cceb022733b4089cce30227334c089ccc3022732c4089cca9022732ac089c113069b1a0c5c0404180820d361a58ce6808301041a6c34719ad01061a480418082331a1a4c34506930d3465b4345868a0d261668ca0868b0d0c1a2c349191d0d0e0be8343868a31ca0becc6b02fb0b2c636402b805605f668b8d2480570d0c015c34d00570104015c34b00570d1c015c2cd00570d14015cd1300573454015cd010057340c015c17d00573284015ccb70057331c015ccd70057339c015ccf9005733ec015cced00573394015ccd500573314015ccb30057327c015c02b069f31cc1a7cc89069f32041a7c64b16fd00ae635802b805631b20bec34902fb0d140becc8d02fb323c0becc8102fb31cc0bec17d18d90d0e1a1834f86960d3e1a3834f80820d3e1a6834f859a0d3e1a4834f868a0d3e1a0834f99fa0d3e67f834f99d60d3e673834f99ae0d3e663834f996a0d3e65b834f99520d3e650834f991a0d3e647834f98fe0d3e63a834f804e0d3e62b8c5c869b0b341a6c34d19450b3664b82cd859a32621a1c34b06870d0c674434b99b60d2e0018cdc86870d1c1a1c34319b10d1e665834785b233321a1c04106870d0c664404186a201061a680419972010665d8041995201066518041992e01060208c9886870d0c1a3c35119790d0e1a383438686329a1a3c34b068f0d1c64a434b869e0d2e1a58c7c869f0d4c1a7c34f18d10d4e8318353a0c231521a8c34306a30d346524343868e0d0e1a18c92868f0d2c1a3c34718f50d2e1a7834b8696319a1a7d061069f417c629434d86860d361a48c9086870d1c1a1c34318f10d1e1a58347868e31921a5d05f06974174628434986860d261a28c7686870d1c1a1c34318c50d1e82e8347a0b6313a1a2c343068b0d046304343a0b60d0e82c8c4c868341641a0d05718950cde19b901e867b407419bcb992035002e0058ee08667002c76f432b80163b72193c00b1db50c8e0058ed886433b5c005cb8f1da90026004800b97fe002a18ec009063b2ff400540078012001e5fd800a800b0014003cbf7000d0c36002830d97ea001a183c005060f2fcc003430580120c165eb800a80070014001cbcd000d000600080039792000a181c00106072f1c00142f980020be65e2800285b3000416ccbc300050b3600082cd977e000a165c00105972ef400142c797360b1e5c88baa856f2e6415bcb8f17510ac65c882b197362e9a157cb8f055f2e645d242a1950e002a14fca8500150a76540800a852f29fc005429594fa002a148ca7b00150a3653c800a851729dc005427b949e002a13cca4b001509de524800a84eb29140054271947a002a137ca3b001509a651c800a84bb28dc005424d946a002a124ca310015091e0058247945e0022122c00b048b28b400442438016090e5158008847f002c11fca29001108f6005823d944a002211dc9c9000d08764e380068433271400342179386001a10ac9bd000d084e4dd8006842326e4003420f9316001a106c987000d082e4bf8006840b25f4003420392f6001a100c975000d07fe4b9800683fb25c400341fb92de001a0fcc96d000d07de4b5800683eb25a400341f392ce001a0f8c00703e3259400241ef800e07be4b1800483db001c0f6c961000907ae00381eb92be00120f4c00703d3257400241e3800e078e4ad800483bf24bc00141db924a000a0ecc7830005075e3c0800283ab1b1c00541d38d8a002a0e8c6c10015073e35d800a839b1acc00141cb8d5e000a0e3c603000d07162ff8006838317ec00341b18bf2001a0d6c5f7000d06362fa80068317000c0c5c5eb0001062600181898bce00020c3c597000505f62c8800282f7124c0044179892200220bac48d001105ce245800882d71224004416988ca00220b3c4610011059622f800882c71174004416188b600220afc4590011057622b800882b711540044159889a00220abc44b001105560048155888e002a0a9c00902a71114005415180120546221800a829300240a4c43f0015050e0048143887a002a0a0c3c7000904fe1e18004827b0f04002413b877e001209cc3bd000904de1dd8004826b0ee40024133876a0012098c39b000904ae1cc800482430e5c002411f872a001208ec393000904661c88004822f0e3c0024115871a0012082c38b000903fe1c4800481fb0e1400240df8706001206ec381000903561be800481830dec00240bf86f2001205ec377000902ee00280bb86e6001a05cc00501730dc400340b7800a02de1b78006816b001405ac36b000d02ce1a6800081630d2c00040af86920002056c347000102ae1a28000815307f400040a783f60002052c1f90001028e0fb8000814305ac004409f82ce002204ec1650011026e0b18008812b0584004409382be0022048c15d0011023e0ad8008811304f4000407f8276000203dc139000101de098800080eb03040024073817e0012038c0bd000901be05d800480db02dc002406b81620012034c0af0009019e056800080c302ac000404f81520002026c001009b029c001404b8002012e050800280930004024c09d0005011e03a8000808b01cc000404380de0002020c06d000100fe0358000807b019c0004037809e0002015c04d0001009602580008043011c000401f8086000200ec03d0001) (ReplayFast.packedGroup 6 0xb72232cb8908cb2e2c232c7a708cb11942dec73f108916ee3d38b8a8b672e142d9ca950b671e5c3b7417182e216ce0c1853a88cb2e24232c465103d16b61e7855c8b471ecc2d1c7a7050d09fe13f8b888b432e142d0ca610b4329642d0c71f0b430b1c2d0c76f0b430a543bc459f96ce167e5b8859f973e167e29d84cc8b3b2df42cecbb9006b00d45be45938b263e5a2c8c5911fdd166e2c98f988b33164c7cd45978b223fc22cacb810b2b273c2cac6710d45164e7c88593861a3e4a2c8cfeb0b230c747f6458f9712163e15d827e839307245c145838a62152224ec73f093907265ee81c88b030fbc2c0c3cb086d132e2658fae8aeb132c7d8456d89963eca1ffcfc107ff0ffc7e14569a01215a6255900a8acf0f541c3456584b22e1a2aec5270a8d155e3358557820e155e0ef8557861a0aba228c00708a115565c085558cea15564e886a28a7b0e1c29ec5490a7b0504157453b893e14ee24b82b68a732194454453590862e2a296c60f0a5b189c1584287850e2e22295c9dd0a570f9c5ca4521970a14863b785218ef2148614a849c8a372e1c28dc4d304b114565c1851588fe072218cc3191725142e5cf850b8ade142e262850b893e0ada284c1c91705041e3398107820e2e2a270ca6d09c329c4270c4e1172514164518b8c8a072f742664501959e151227fcb6909ff2e7c27ec5290a8d13be1ae843489c72e34271cb75114513861ad8317862e2e4a26ccb8509b31dbc26cc77909b30a5426cca97058d0c565c98315862a13665f6831889af29b426bca7109af0c545c941af8dfe06be0d78b8889973ea4265c0051f55131e5c184c78b4a131e367872a898b15bc262c16b0ae512d61158b8a89672c8c5ce44b193e20ac20efc9d103bf276c15841d9973e07665af81d996ba07660ec81df83be2e8a251cb5d173d127639b82c6893726ac2494495964212566218b1c892726c4249c9b509272e4c248c3610861123e041848f80f22e82246cb67091b26ac591448b89a21512244c165056d11d64d08475932a0ac2236ca6108db086c5c1446793ca0ac2232c42b08c71bf4163446194b2118653082c688bf0ab422fc2c906f1117639c845d8e860b1a22dcae908b72b8422dcb8908b713f45cf44598a52152222bc47f08af120422bcb8308ab16d439144538862113e1ee844f87b2113e5c0844f8bc62e52226c6e7089b1b44163444b8db2112e36582c6889314ac224cb31173d111e2ba8b9e888b0c7415b4443874e110e1d082ae8883097c5c3405f96fe017e02c805f80be11065be843f8c36194a21ec573173d10ae5c4842b8de210ae3d4881e884b0bdc18d44218c361f9a206c8a31719102e0a6840791462e32202cb73080b2e340a64403973a100e5918403987e2c8218dc31b17250fce56783f389c22e1a1f6c21b17190fae82a9064800300047b443e380023d9a1efc0011ec90f4e0008f6286070c0c70b43c7860638521e2c3031c250f0e1818e1087830c0c70743bf86063832015c02b1b3d0d261a48d88877b0d246c343bb869236121dcc3491b050ede1a48d8085f30be46b343b585f235921d9c2f91ac50ec617c8d60875f0be46af4041808235521d1c0411aa50d161a28d36873b0d1469a4343868634321cdc3431a150d8e1b18cf087330d8c677434b869633821cbc34b19bd0d1e1a38cd0872b0d1c6674113822633021a8c351195d0e4e1a88cac859b0b3464e4391859a326a0bec17d18e10e3e0be8c6e86830d0462f438d868231721c5d05718910e265cd8af0870b2e6c3df4383973214e21c0cb990a010dfe5cc84e286532e3c194437d83fa0df64e682b084c7098c5c3437b96fa0dee018837b975a00ca1bcc8a9171900ee01d8b7c86ef1e9c1bbc37506ef13ac5c443758f4e0dd63d98373850a2e221b8cb8706e321741b7c6d50fcd0db6156828486d7033c1b5c0cb06d7194c1b5c5a716f90d9e16e8b8c81ff10c407fc0ff08690d9637983658e060b1a1a9cb9306a70b841a9c35906210d3624e834d894a0ada000cf5d000300047af43039c120c0e1818e0a80830d14020cd3b008301041a6434586860d161a2835280830d14020c0411a210d0e1b18343868633ca1a2c343068b0d1467b436399d60d8e67680cf819e0d8e5c083638c322dfa067c0cf06c72df41b1c61f16fd0d4e68783539a2e34821a1c34306a70d2c671434386860d4e1a38cd28687044c1a1c3431985044e1a88113822632c21a8cca906a332ac046c08d06a32e041a8c5e517090236046835196fa0d462f08b8480570d24015c02b1b150d266be8349860a35fa015c02b069335b46bd402b85f200ae0158d6885f3356c17cc2f91ab900ae0158349868a0d2602083499aae0d266ac83499a820d266a1834986920d4667a83519a220d461a683519a720d3e693834f97a634a21a6cd171a450d266a183499a820d266758349979e33b2020c3450083010467d4345868a0d261a58ce4868b0d141a4c34719a90d161a1834586923312015c11300550d0e0898343868a32ca089c11306870b3464f41138686044e0be81138682044e64481139916044e63f81139902044e638811398ba044e62b8113976a3162015c02b02270d14089c34902270104089c34b02270d1c089cd3f0227345c089cd23022734f4089cd290227349c089ccb302273314089ccd50227)) (q (ReplayFast.packedGroup 6 0x17643b747f78a361fde04984408fe7031c15747ef8f4e1fba3f1c2e117291f7e33487df8ce20ac22c4c58916f91f5e04687d78bb21f5e2f187d78bca2df215ec2bd0faf221c5c447d5973a1f5624385168f9f1b6c3e7c6d50ac915ce29385728f971fbc5c347c397021f0e07787c3818e04923b7c76f17091efe5c287bf8e6e1dda3decb7f0f7b194c3dec6550f2b185c36046b196fe1ac632986b18cba1ac64cc86b1934a1ac60e082b087472e041d1c6b1074704a41c6c0fb055d0d26231881e86831a545cf42f99a2e347a015c02b00830d24020c04105f335b46bc417d82fa0be61a082f987160be662382f9988a0be61c682f998ae0be65d88c5880830be4020c04107470e741d1cd290747349c1d1c3a30f2b35043cacbd31a8508863ca8221970608861108e188f2b2e143cac7951c310ad63de82b597160ad63df82b5971a0ad675682b5856a3aaa3dec7bd0f872e7c3e1cead0f87220475547bf9d5a1efe3238eaa8f7b3ab43dec2c31d551eee7c287bb860e3e1a3dbc7b70f772e043ddcfb50f770fa47db47b79f6e1ede2958fb48f573f8c3d5c0071fc91e967fa87a589023fca3d1cffb0f4700247fe47658eca1e8e5c587a3a07a1e8e224903a8ecb40f43b2c53320751d268148749a0561d263a484f589ea2e7a3a4c7490ecb1d945ce425f8456097a354cb830d5329b4354425b8466096a304c60905611e8629d844682470fcc2a240d59702035609380d5824603565e580d58862035621a80d581fe035606a87a1827a0aba3cec45b0f3b2b7c21e479183221e460bf878d97061e363c7868e8f1706a43c5c1a117411e267718789916a3b923c3cefb0f0f3bf43c3c8d30f0f232c5d14783844a1e0a3c2c6d50e451e0e3c78b8c8bfb17f422b4781903a2e223bfcb8b0eff19e43bfc7b10a691dee3bd8b848efb1b543bec7950edd1dee3c785f88e972e2c3a5c85f0e951db610d8b8c8ed3001415842418f5a09061208b888ecb40a43b2c4ed20551d7e3f78b868ebb412c826475b89d6147a3aac0f10eab03ec221474b8f4e14d23a4d0290e93116c8154657a042195e1f99022854f0a9c5c5460380e60aba0cdc65716fd065e0cd8197832e2e8217ec2fd174106ae0ce81ab83560ada1afc35f0c051d1e5c3874784b21d1e131874789be1d1e11782ae8e5f1cbc5cf47439a021d0e31f8d02870f034c1c3473d9b421cf637f8da2890b1bec5d1448189021216242873d973a1cf65378b928e732e5439cc91f0e7330c448e4735879a1cd61eb82ae8e670fdc36e45878b0e2df2398c2b30e630ab4398c2b50e632e7c398cb890e5f2b7c396435186260d465d9831a859b0b341a8472d96be2e7a38dc3ab08611c0e2d285868e033b8c380c8c51dc91bf677d86fd9dfa1bf617a86fd86022e8237cca6d09291bde11582628dc32e04370c68d0dc11bbe5c086ef874a1bbe35e86e1855e1b8606381288dbf1b3c36fc3cb0dbf0f5436fc6950dbf0abc36ec39f08651b3e21a86cf88621b3e1d286948d932e2c364c2350d9303bc15446c786c21b1e35e84308d8b0f742a346c3818e1b0e06886948d8318bc360c63d05611afe04586bf8196175235ec39f0d7b0e9434646bb96c22e7a35ccb9f0d732d6c35ccc2916c11ade48f8b948d6b2d6c5cf46b38baa1ace0658b7c8d632e04358c0c70cb703c4094455f8a8e157e2af84348cab19545bf46478cb6191a357c3cb0a891ab606785ba8d532e0c354c6d70d5316ac391469d972a1a7619c869d97720cfa34dc8650d3721ac34dcb8b0d3708ac5c4469781a61a5e064869587de1a561fa82ae84c309845c3469387e61a4e28884948d1f2e0c347c5b50d1f29b4391445788fa115e22b8b928d1b03bc346c0f7055d1a2e5ce868b93561a2e22d8b228cdb2e2c336c2a30cdb01cc1534663834a198e0cc82b68cc32e1c330c22b04c1196e164865b90ce2e2a168c65305a3017c168c5b917250b0e16182d185a2196e5c6864790da2e22322c9970c8b268c1584519936614664d885188c77040c31dc107055d068e5ca81a3866a068e01f833e833f067c0d1c1a3174113d627a863b95de2e2231ccb810c73022c092428597120a1612082848c6f0cd45ca436f86de2e1a31ac375171518ce0da82b68c5b1aa45c045bb96fe16ee2da85bb9362194a29bc5bb171114ce29985378a6e2e7a299cb310a6714cc5c5462b973a18ae533862b88b62c92312c4f50c4b13ac30fcb25173913d622d84f589ea2e72096c12d1701186632e8b7e8c1f134428e40dd81ba183e09b860f80d60aba306cb1d173918161fa843c8c07251c5ca428385062e22300c519173917fe10d85ff970a17f636a8b828bf7086c2fdcb850bf72e0c2fcc6d50edd17de1528b8a8beb2e542fac2eb066917c604685f1811617be2d98b948bdb169439145eb90b617a63cb88ac8bcf2e7c2f3cb690bcf2b7c2f3c86b16bd13561ee854487e713541f9c3f3173917965ca85e586b2178617083348bbb2e742eeca65163917560918b80848b09142eac23d0bab12ac2eac5c9173d0c461888b928ba72e042e9c6a50ba7304435445d19536174654c82c68b9f134c2e7c4d50fcd0a061408b888b932a8c2e4caa5058d171e1e785c78a62151a231c6f108c5171626985488a2b1b5428ac6e90a29170e5be85c38bb6170645985868b7f14a42a545bd8566) (q (ReplayFast.packedGroup 6 0x3a4c1db487d9d220eda1d7ce8f075d21ee74683ae856b21ec15a43999d120ad2110c221073121ee1108e8a90ef39cc44948759ce2224a439ce6f112d21b6736889690d339ac44d48499cd2226a421ce6711951eee73288ca8f6f1edc46643979cc22332110c221072d1ede7318221844239123d5ce490443088471547a5844238ba181ce0506050e5670183948f4738041ca43939bfe0e4a3a4cdfd07250e466fd83908e8b37e41c8438f8e8a0e3a1a3cdf5071d08861a382208e8b37dc1a3c3471bb1195e6ee8347868e36fa2cdcdc3068f0d1c6d245999b520d1e1a38d908b2f0d1c6ca43bd9aee0ef21ddcd7507750ee62cb83b886c735c41dc4347868e0d8a2cbc3471ae50ed66a883b48b27353c1da43b39a9a0eca2c8cd4b07650ec62c883b08697351c1d84347868e0d2a2c8cd49068f0d1c6954343868e34ba17cc34305f10e6e1cd82f8868f346c1a3c3471a090b361a38d0882fb05f416643eba0a20faa1c5cc45071515d6623838a866f0cdc3a2433d867a1d2219bc33710910cf619e86568adb15b443944cb89961e8a2b6c56d10e9132e26587a48adb15b42cb44cb899616422b6cfe110ed132e7ef87aa878f0f1c43d43c5878a21f21e1c3c30f6d0f1e1e3856c878b0f142ba43c38786132a1e3c3c71f4d0f161e28fa487870f0c7d143c7878e16621e2c3c50b350f0e1e18592878f3e0c43f43c59f0222021e1cf7f0f750c8675f83208783223443443bf911e220a1dbc89111090ebe45e88b2856b231c15a439991520e6674388b6872f397c4644303860621b21cac3c711390e4e1e2889e87230f0c469438f87822352110c221071f37cc1df43639ade0eda1a5cd45075d044e0898362868f0d1c1cc411382260d2a1a3c38f072d044e0898346871f0e541c7ccbf071f0e4c1c7cc8307210e2e1c7838b8716316a1d6c3ad1087210c5c9491ba09e246e82883ea922f14942a3477d8efa2e12377c39f0ddd20b64168b8285a30b445bf45a18e3a16821c3c307070d1ace2f186b292271b545c2490f84be2e1a12dc25b170d24362da8b7e8d27120434945fb844a17ea451c8a31719159e1838566891b12345ce4097811a025a28bc517173916762de8b8c898b167401d42cb898a2e7a061c00301850146165805085530aa45c542a385462e2a0b6c30502d909f613e8b888adf15bc5cf48a7914e2e323bbc77717091dd63ba8b848ee31dc45c247738ee62e12455c8ab171922964528b8c907b20f45c5483f907e2e2a420c84117150cee19d8b9486270c4c5c949078a2e2e72482cb59173d240e5ab8b9e8d4b1a945c0403380662df240cc8191711240658f8b9c91ff2c9c5ce4845908a2e2a3f4c7e9170d20864108b88903f207c5c4481b90362e223f6c7ed170d1fae3f58b868d431a845c048f7800a272a479c91d172923be0048a8891cb23945c945718ae22e7a2bbc577173d0e0622d838091db001c520438988b60e22394c7291705147e28f8b9c892b12545ce47e796422e7216ec2dd17191c963928b828e571cac5c147238e462e0a393c72717051de63bc8b848d471a8c5c0469f8d3e2e02353c6a7170116362c68b7c8b17162c5be4127824e2e02329c65316fd19663f38b86825304a45c0433986722e5219fc33f172904960928b808be719645bf403980722df2018c03116f90b6616c85f291c323845c94279853a09e2475c23111d71ee45c448e98b522dfa299c91b17291126299844988922e2a473ca6311cf296c16348e3860e25e209cc133027304e434e48df953a237e54f8ba291bb2e7446ec4eb0a3909e613c881c89eb2e0c27ac4630e51116e22d84f4905f1a7c417c62d105f07cc417c215105d0dc65c383718c2a0dc246dc3d911b30d7421848d7899a235e28188d78902235e2f68b8282fb05f464242218442386a46ac2211c39234e1108e1e919b39d473c48cb9cea39ea464ce751ced231e74e8ea0917b3a7475148b79d3a3a7a15ac2b51d6122ce15a8eb291530ad475747bb8f763e2a3dbc7b71f751eae3d58fe68f4b1e947fb47a38f463ffa32bc65720491d263a4902c8ecb1d9481f489f8442388244ec2211c45226e73a8e7c912f39d473f48939cea3a02448ce9d1d49223e74e8ea6911b3a747544885856a3ad2441c2b51d6d22063dd8f8c90ff1eec7c7487d8f6e3ef243dc7b71f7d21de3d58fe890eb1e947fc48738f464002436c2211c4921a615a8eb890cf1d9482040418082366a424c657204d1d163a4902e805700ac6dc445588aa2e0a39dc7450e771cec16341b1970e06c60d888498fce211e31482b089db05bc276c181056d116e276845b88b62e722becb9d0afb26ac591457b8afa15ee2bd8ba2854b1a34152451b87e6146e2698b1c81ef2e0407bc3d101ef03dc0944259970e096612c851b8a36211e1f98b1c840b2e1c102c0d10881080e5cf8203840608161028b5c8a3b14745ce41cf9706073e39281cf839e1c8a421c9b316fd20ee5c1883b94ce1e7e3cf872283632e1c0d8c7ed036306c43f346b397021ace04686b38bbe1aca41cc17f16f920d62d28b7c8cbb2dfc32ecb830cbb1c9432ec8050cb920ce56f8b9e86db0db45c4482f838e0ac212dc17704b520b6391882d8e5620b652c881d83a20b1a40bc52f056d203e26c8b9489230534248480d973e200e2948b8a8fff2e143ffc6d70fff) (ReplayFast.packedGroup 6 0x9c63918271839e09c24c4cb81131317644c3c6130d3d199e5c086678a561a7a2e5cb810b97172c333c6a70ccf199c4c3c66f056126162db8652820b0c5c082c1050621260e5ca898393a2260e2f189838d56260e10e873893032e4c4c0c5d91303178c4c0cb7d13032e544bfc05906a525f61618b9e92f7375c4bdc73b1ba925e65c9897986b60c42098cb8702632e24098c531026308ac098c6610263098c098c4dd0263137c098c66302630a1c098c373026301a4098c131055d25de3cc897585b6101a4b9cb8112e7213c4b9c7df0c5925c65c08971909e25c63ef85d290e331fc438c05b1901218e7138863848238a2406d00b101b0d3480442fd90c60bf6438880c834f368c0d3c1a71b410bce17982fc8a0f186c283c5a70ca5119e4f6846681c317cc06cc0e101b3036415741b587e61512016c1af0c65009e013802d805a0c420afcb8302bf06d40afc15f0a0f05a4283c7250a0f16dc189438181660e0608e838182c20e061c0850792e2141e1a2850692e32e7c4b8c2b712e312dc4b7c3050b9125b60b082b68163058c058c0b1096d24ce3bb89338f7e24ca4b5cb9d12d72b2c4b5ca610c1917365c185cd973a173652c85cd9202173613d872888bb173422ec45d0ee920d60678835819620d641a865292d334a44b4c0f91a4d23ee79888fb91f63cba17fcefd05ff0bfc77d45e18bc22e522e8c2a108c509c613885d08b1b198c13f458996fa16262c4858d981216324b3cadf0f012596231872492c72e2c4b1c8eb10892586360896195ce1e024afcb8512bf2a3c4afc73f0ee5257627f8b8a927b295c49e495b845a098a4acca5912b31ca44acc27b0fcd24f652f82c68c3b24ec30ec3610c3b04ec30ec4310c3b03fc49e46098c3a18224abc84d17152556565895594be255645888ec92a711a44a9c471056d25467e08951925e3f0a4a7d00b129f172480448e79706239e47384548b8317045be42758c1a09d613a84b2929b2e744a6c9b10bb9252e1b08b9292930d844a4c6ef086117062d385c0925f27fc497494782620a1a4a1c2ed08a124f61d282ae927710dc49dcbeb08691e2e1738450835305ac2664197832e06a63c582b68343020c0d0c19703430adc0d0c1a903430684247493794ae24d657287e692671cfc16347c197161f0622487c1911a1f02498c2e5055d24be4fe82b0801f010c007c00f174103565c080d587ba03561b080d4880304ec15743fb87f610062008ba091eb3cc447ac8f51e5d249678789259e16249648e8924925b1a5421b492b94a624a656d861e924f023409349259e4e249679189259e7e249679d8925912623a644888e99eea23a67b988e9924223a645b88e99fae2272446c85f111b21ac406486f8a4a21be2978861973e21864328b8a908721bc421c86110191f063d388448e370d8438d40cd82c60ada02dc05b019b23a45be40c5818a033606682ae8f572dfc3d5c5b50ca91e9678d8f388e173c6c79943999dd23c02193cee91e0d0c861cc8326856b0ad4190468187320c8232bce4710850e5e7238396868f0d1c716459b9b82376a249c4931bc116666e08de086c7364c6d3434b9b2636b20bec17d06c50c8e1a5836284431eac110c22106470c8c15ac2b5071f1e941c7c70b071f1a041c7c38f0b2f195c249c59b077316641dcc597077305f41dc43b19356124a0bec3430761044e0be8112873705f41cd42f982fa0be23dbc17d124d1eae0be888c844305f4110432382fa0c8a15ac17d05691e960be87b68e1705f43d5468182fa1e921c7c17d071d195e0be86568b3705f42cd459982fa16622cbc17d0b2d0ee60be83b8876305f41d842cd82fa0b321a1c17d068519260be8924897f281434044bb940a192225ccaad0e15104659b87c085a70b4c25f440f8822103a197c411065d042e208810a81cb1044072432d89760cb2032c4bb00c9026625d8098868b12ec25c41958976065217cc2f90689249e17c8d30924b0be4493439b87362492166c2cd1a59044e0898d2c924f0b346994925822634ca1a1c1130685219e4339046915322a48234337a0220cda491d00f066d227e808889e917b403c44f456d8ada401a44ec89d200d0f1e1e388bc9137226c45e4921878e3f3248fc89b1f9900067a28000912f3d1444b491d9e86225a46acf131e55234e7888f2a90ef3c4c796400b80163bda1e0c877078121d643a83c0910321dc44048cd90ea2202465ce3d1cad164e71e8e58860737b4181402b8056374a1dac02b1ba10e761ce83b4868b0d142c942cd859a3472089c1131a392326824904c8717315c1c548c798b20e2a2bacc570ae922ce62c85748997132c80243c5878a22ca45ec3c51f9d22de1e28fc887870f0c7e248b387863f2a089c1131a0d0be608982f8859b044c1664867a072219a454d03710cd1d9681a8764866f406419b489fa02e0cda19ed015067915b67ee856c913b3f6c2b643c79ef60f1a44dcf79078d00067ad8000912f3d6400043e39eae0f8a449cf5507c50f7e7a983de91233d441ef43d39e9e0f4a447cf4d07a522364468f0284430884775488d84423b9a005ced100150cce7678332910b3b34199432b9d920caa193cec7064d220e76283268647220c19143219d820c8a110c2210641220e1108ec287833a6c1e048819d320f021dfce97077d21fe74a83be876f)))) (q (q (ReplayFast.packedGroup 6 0x74e1a681d38a76074e15b81d382ca074e0b181d383a6099e16e826786e6099e42684b483a70c140e9cb9303a70f940e9cb8503a70ab40e9cb8b03a70e0c0e9c85103a721540e9c53f03a717540e9c19503a7022c0e9c19303a7074c133c74704cf0b8c133c31b073d03ce3b180f38ed603ce5c180f394da03ce5c980f3951e03ce48a80f388c203ce18280f381e6099e15b826782c6099e0e982678116099e17082678baa099e27082678d3226120e9cb8303a72df40e9c5a503a7131c0e9c1d30b15025e5bf80978436025e5c18097970a025e5ca8097951e025e26e8097944e025e28d80978902025e536809788c2025e5c98097860a025e04b82679712099e1a68267899a0d8204bc21b012f089404bcb7f012f2e0c04bcb95012f2e1404bca8f012f289c04bc51b012f118404bc3f3012f134c04bc275012f112c04bc0f3012f137404bc481012f29b404bcb93012f0c1404bc355012f12cc04bc45b012f304c04bca97012f082404bc223012f025c06b40f3970603ce06780f3819603ce5be80f38b4a03ce26380f383a6162206bcb8501af148406bc77901af2e2c06bc73b01af0ab406bc22b01af0a9c06bc2a901af0b7406bc0f301af22b406bc88d00f5025e5c28097972a025e26e809796fe025e51380978436025e5c180978a36025e240809794da025e5c98097951e025e2308097860a025e1aa809787e6025e26980978966025e13a80978412025e1118097812e035e16e80d7909a035e42d80d79716035e11580d787ba035e22d80d78252035e01e80d789fa035e419807a812f2e1404bcb95012f120404bc21b012f2e0c04bca6d012f2a3c04bc461012f2a5c04bcc13012f089404bc209012f088c04bc2bb012f0ae404bc2ad012f2e2c04bc851012f215404bc09707b9026606b8098812f2e4c04bc305012f0d5404bcb85012f2e0c04bc44b012f151c04bc47b012f175404bc03d012f2e8404bc09706c1026606d82ae812f2e4c04bc4cd012f06a404bc2b7012f0e0c04bc165012f058c04bc53f012f026404bc09704cf0154133c31704cf00bc133c02304cf098c133c26700a1290e4468a43909a22b2520c6d714832df44f0c08b0bc100f62ea803d807a04a21aac35513c128fe1f28544947b1b5c3954a3b843628ee5c18a3b8db628ee2ff8262947307845c5472f857a1cbe2ad872e869b0d3451cc53b1473264451cc72f14730af41b34a3790be22b24e0c08d138317544e0c5e1138128ce289860c8f431e845cf447b970a11ee0a0847b8a6211ee094847b94662e2a16fc47b05bd28d62cd83469467215429046499a2e1922518c06d050528be2db8a2f8b4a28b65be8a2d85c200c2515c3dd0a8928a61ac8a2987b610c246cc9ab11b326d446c4a2787ba0ec246cc3db11b1289626984d48cf334a433cc6791a4d28863048586943f0c1429d4a1d91d628763d3826294372e2c50dc49d1089256e0b7895a94330f945ca42bd85860af24c5c24913151ed623187b58f6a207a50bc2e3172513c627883728ee32e143b8c771142f30643b94a158bb22856372876e88df11e42374a118466283e0bb82628aeb2e0c2bac5750e51188e5c086238bb2188e311869e941b402c506c96f2011248678789219e4e248679f89219126248644b89219eea24864908a0d924a283644e8a0d9dda28367eb8a0d9106283645b8a0d90f628367b98a0d8f7628364488a0d9c96283679d8a0d9c6228367918a0d8e8a28367848a0d9bbe283677e8a0d9df62836468897a94133db4504c3691ed525be4b7834c940f3bf4503cbe91df528167718a0585de3b92501c2bb05b9280615682dc820334a4080c1011a4d19ce69486738ce6349a4d7c87b135f377c4d7c9af0f7527ee6d189fb93a636824d7c9af1c9527d613d82c693e33cc44f8cbf11e5d27be5c389ef82fe15924f6cee313db22ec77243259e620c967978325864a27b618f8ba088df11bc15b49eb94aa27ae52e82c686cb368c1b2c3651b410bee77e82fb85f63bea2bfc225171915d6606872a871715d41c5c57f07151b6e36d8b8493cf111439d49e38baa278e5e9812e93c3126426649df825a277e5e0812893bb2e0c4eec72b13bb1c8c4eeca5d08c5276611a8440939319d44e449d595be187a4e9c36513a7002401648e9864e23a679288e99e8223a644988e9873223a679088e99e7a23a24e6c21b1719272e3728b7c939318ec4e4c66b13930c3415840879e123c8a040c081010f021c5d049c79f82271e4fc8fc2938b1cec4e2cb8b138b08ac15349c3811a1dba4e0c5d916f926fe31d85f691ff118c47fcae5103d1c1e56d88fe857b0af45cf47058e0e1c124dec11d050526ee7e089bb9f8626ee1f889bb87ee0aba382c705058d26e601b8ba0846308c44dcc22b107d128611884a1845614d2101cb9f04072e74101cadd0407080c25944998942126624c82b6936f0ab45c549b38cea26ce33582b0935f1d1471849ad903226b60e2881e934f22f445449a39dc6268e1718ee4933b0b0c16e46f594da252a242c6f509090dd63cc8b84850b0dd4142c2851715266e5c0899b8d1a04a24cbc865132f1a6c4cbcb8b132f0b241b949918a7626461a685e6931f033c32942df85be114203dc36d00f70a0c03dc02500f701ec5d0498d973a26363b7898d8a422636530898b84ba18321a8c3511725) (ReplayFast.packedGroup 6 0x185422049ef93de2df2510c85f14432194510cb89144313ac5cf4a1d8fc2098a50ccb89143308b450cc2631433023c1b949f58d3e27d64bc862c93db077c3514175812a05d22b3c4df0acd279653689e58dea0c424f0c84b13c32e2c4f0c5290d89249642b8b848cb7196c5c0492189022486288860c91d3216c474c85511d316745c545ed8bda2e0a324c78f0c9311fc5c145978c2a2dfa283c50716fd0d7e1af8597927e10c224cd00309331264474447ba00611ee24c8924878b12641e2d0031241088624c83c4830b0614110c47b04410e3e0c2838f88f60e3a1dcc47b077306142cb4303830a0c0e23d83b8805700ac181411388f6044a1cdc47b07350b3623d82cc868711ec1a1449388f619221dec47b077b0614249434b830a0d2a0bec47b02f90be617c83bc8f6f11ec3db489b8932226a1e3c499078d15b6801856c86c706141b1489da0062272265d0030995247e24c891e916f126445b43c389320f0a15ac47b056b061415a49c5830a365a4dac1851b3101060208db4934701743914979838225e610a82b092db0b0c4b6cb9f12db21ac4b6c86512db2e244b6c45f171505ae0b5896c8027004c5d0494d844a1dda215cb8908572b7c2154915970224563ef86a4920b2e74482c999120b2b9c20148f9811623e61f285d48bbf02342efc5df11d728642ea48d98a4e153a45ac46b056d21c65cf887195be24120bac17509111e2e5c3878b89a609823b5ca9711d91cbe5c0872f8d4e1cbe60b869e8bcf2dfc2f3c6130bcd1c2e5c5870b90821c2e613883e8bcf169432945b785d216de45a8b928b173cc42c5c8f91e5d15fe29282b68afb20443f3447389ba11ce239878a887f2dfc21fc5a5087d150650e85418f4e2e1a263c8af11c50ed644783b587a60e7625a870a869f11242a34237846e0d3e4758b8a80570104015c3b5005736f4015cdbb005700ac1a7cda1069f2f6c6d142f988f60be617c834f9a860d3e6a0834f869e0e7225acf47096b27c47a444999f3a12661d68f9e808301040c2c4b5030b2df40c2c499030b2e0c0c2cd8f030b06146c644b5970a12d66c784b58dda363224ccd8d09331b6c6c7447b96fe11ee640847b98fe11ee438847b8b6e2e0a015cdb300550e763db839c88a3268c228c9ed172507f63c7857e83f307f40fcc1f90b0d0db6140836d868a0db60b284b6869b16d4329433f97060cfe2d2833f8dae1c8a196c4d30a890b9e56f840285c7073c171c72505c727d430f42b990ca22b2133cadf0af901360268267970a099e54a8267972a099e51f82679576099e5bf826789a6099e5ce826787e6099e4a6826784ce146a152c449054b0f942a342679356099e4da826794522e4a101cd010407036468141d38892152a0cacb95032b0f940c9c35b032505ce0b980cc832727845ca404d809a1352079c17704c9039677180e585d23b92071c2e701c7063c228404d809a038e2698b9c81af2e4c06bc5b701af169406bc97901af0b845be4097854a2e2a026c04d012f112404bc54707b901ee29d8b9e80cb2e14032c52100cb27143bc4063902a018e4e98372809b2dfc026c21b009b2e0c026c3f3009b2e14026c225009b025c026c8d9009b0f94026c4d3009b146c026c4b3009b1204026ca6d009b2e4c026c35b009b1334026c04d00c72e24031cadf00c72e7c031c54700c7156c031c52900c70b74031ca43171501365bf804d812e013646c804d843601365c1804d970a01361f9804d8a360136240804d94da01365c9804d86b60136266804d89a60136259804d88b601364c5804d84ea013626e804d87ca0136112804d84120136111804d809a018e0318065948201965c1806591b2019628d806594da01965c9806586b601961f9806589a60196259806588b601964c5806584ea019626e806587ca01965c2806580ca01ee41a89c080cb1de4032c0d700cb0a54032c49900cb0c14230406394da018e5c980638902018e5c28063951e018e609806388c2018e2258063860a018e1aa80d6809b2dfc026c097009b2364026c21b009b2e0c026c3f3009b146c026c4d3009b137c026c4dd009b20d4026c21b009b0894026cb85009b2dfc026c8d9009b0f94026c481009b2e0c026ca6d009b2e4c026c35b009b1334026c547009b06a4026c0f3009b1d8c026c76b009b12cc026c45b009b262c026c275009b0824026c223009b11ec026c1d3009b1184026c28b009b0a44026c04d00c70b74031c84d00c7215c031c85b00c72e2c031c9df00c700f4031c22b00c714a4031c26300c7179c031c07b00c70db4031c08f0931013646c804d9706013613a804d87ca013623d804d972601361ad804d83520136266804d8966013622d804d970a013615e804d8576013615c804d855a0136397804d8406013635a804d973e01365c5804d87060136428804d90aa013629f804d8a8201364ef804d807a01362ea804d832a01361a2804d80ca0136196804d81ca0136045804d816201365be804d8b4a0136395804d93a601360c9804d82a60136116804d896e0136140804d809a018e06c806380da018e071806380c6099e08b831283272e0c0c9cb7d032716940c9c35b03270d540c9c19304cf0ca4133c74704cf0cfc133c73304cf0b8c133c9e51441074e5c981d386b6074e0d481d3899a074e10d81d3970a074e11281d3860a)) (q (ReplayFast.packedGroup 6 0x21860268861972a2182517c4a3145f0194517c08d145f28bc5a9cb9516a7178c5a9c6b316a70f445c04b4f80c62d3e4038b88884310845c34b498ab22d262538b4988722d260738b49873e0aba5a3c729168f1f9c5a0c27b03a1287e2408a1f88c2287e50f84cc967f29b459fc7d717252cf60c88b3d8daa098a59dcb7f167726c4168480f847a203e11f880f970a203e227880f87b2203a4b6c2d712db2b5c4b6c96d06f125f616b897d95ae25f6203897d915625f6617897c967318545bf4b3793622dfa59ac5a9166b16e459acb7d166b01645c94b318bc61a7a243cb9d090f121c300490f8a76243e3d0890f823a15c23f9cb870fe708ac3f9c90f0fe708143f94b2d87562cb65c98b2d8b6a2dfa593c14d087514ae145852b851a240a1f4c52b07d30fa45c04b2584362e0a591c23304c9100608e84009643077c34f4b1f80ea13122d9cb850b67178c2d94b1d8a562c662278b1987ba1a7a589ca9516232c1c5ca4179855205e60bc85f6961f0a9c587c14105512c2678b8b09940e3c52583c3d90a892c0e3cb8b84918b23145be41d18ef207460e884d894f7034c53d4861970a2186524876e8947149c251c53110c10a5e14b84a289eb13d45c44aff93922bfe15682a88bbf17642ef4ae18e762bd24dac5291435227e5178b928ddb2e04376c52b122915fe5bf857f933215fe31e85f2899715bc265c571099713e42bf43c58f120f12073c06b01cd0cde26583368dd3132c44f40418082373a17cc0411b99069617c89b483231bb40c8cb7d032306440d2c6e9170d057e0d2815e80c7116c03141318a5e04c20d0c079034128662d28b7e932f28645c345df8bbe2e02499c86b132d158e4998b848703158c1c0445d88ba2e12417c82f17012b365708b8093cb12044f245bd8b7a2e324b3c96717392ab65568b7e92b7256c5c348f991f22e021f3c3e70245035e2da80d6942328445c34a15942a2e12490c3f31241270e56b89c293bf277c5c0438b87162df22c3cb7d0b0f184c2c346278c4e2b3656688e295fb120424a4afb89e60aba57acb8b15eb0acc57ac529054d161e2d2858695e71fec395458796fa161e2ed858695e3299c24a4aef918e2bbe00a88b294133c7c504cf211413282478b48219712208642f882095d715c4575cbe50aed20863d3882095d33c24574cf0515d33c8c4f4cf1f13d33d041ed44b193d212c23c4c4510f131e245ca4ae18c2a1a7a56cc7df15b325c456cc6a315b3274429642258f32089256bc375044b08945c64ad5971a2b5642f88a695a70f0c7ec4ad1973a2b46536860c959f2e7c567c2c308792b1e5c68ac790d6229a133c26717390f865ce83e196de0f865cf83e189a61d6a19acb95066b0f8419a4ac586ea2b1610d84069587389c561c2371c5116362c68b888e4f1c9c5c1450f88b6143e28784b29463125c2814a099e2a2826503839887b73cf41edc3e307b72ae41ed437b87f22e8202bcb7d00af0dec02bc03100af00cc02bc0571413010c5d0407380e628c235fc4630e4d0f6e52a83db94120f6e7b98a78871b2e041c6c3db0d7d03c6078838c958326445c44abf87c62afe53c8abf9ee62ae64488ab987be2ae625a8f36956f17344994ab582fe2ad60c8872895630784222496795ba259e4cc84b287ef1b0440c43f187ee0fc2497c96717110fc61f8892f925e2abe00182ae88431b9421046bf8d7e2e024dec11f13792ab6309865292ff25fc5c94aab80da0aba410c81f1043083c4104aa380120ada550c9071543045428f40e796fa039e07680e780e2039e0738aa197422a8602a803a878f24741e3cf3f078f224c1e3cf75078f3cec1e3c891078f3dcc1e3c3c715433cdc550c88f15433dc4550c221154315b4550cfd915430ffc1e14a9f973e2a7e5be8a9f80322a7e4638a9f91662a7e34a8a9f8036142a083c7b7020f0e6c083c10704052a766948a9d9a4e2a763398a9d8c762e2a234c2b708d311a454ec4e70a3d11164bd844594ee111251ac87b146b0ebc51ace85146b0e5c51aca871469041e6948107820e349a54dcfd5138b132c806401996fa00664638019803222ca1ddc3bb13892a2e260856e95130bbc5be48379d0a20de41b8e828e9b1d4c3a6c74d0e512a1e6eb8a878e82375253ccf7514f30f1c53cc8b714f123464688efc950b16d4542cb93150b11f4542c3ab01ad2a0e30b82b0950309ec22547278e4a1c9e60c872691a3234477d4a7f93622dfa53ecb8914fb125c53e43c987b21a7209ccb95027304e41e44a7d8a7629f63318a05845a0dca228ca0508a311445be4a7b81920aba53ccfd711391c166d187058e0a36820d8cb8703631b940d8418d8ca606360c686548e0f295c38348639c4e218e714886390c629e63d98b8a94ef375c53bcdd503cf1d040f3c1e717151ebe3d787ec94eb2e2453ac82114eb30a440d4a738d262e7a538c5ff149929be7eb8a6b913e29ae7ea84ca94b701bc1b94a55a02629562b488bc919f3bf4467c8cf1df51f561d587d494a300b46d04a4f96fe293e30a8652949b0894526c21b0e451da6318876887432e741d0c3a1149b13a43004a4b845e292e34a850a9493113c3594a478ab2151a522c6c10ca9290e1ed85d48db7033c36dc6db14871f842b247698c821da63b480d887930f2421a4a41973a29065368a4193621832514c0cf1453) (q (ReplayFast.packedGroup 6 0x1e603c8917840e245e4dc85088f872dfc3e1cb690f872e7c3e1c43f0f87186c3e1c7f10f8703b42d1c08d0b472b5c2d1c8ab0b471de40cfc82512b903b65c180ed824a03b63e180ed80da03b6076819f9716067e3d3819f9712067e0cf85a392fa168a1bac3ad06eb0f741bacb9306eb0d841bac43106eb2dfc1bac14b06eb2e141bac20106eb0ff41bac3f906eb046c1bac3a306eb1b941bac37511af291c46b43a397060e8e5c983a389060e8e5be83a380b20e8e1a883a3840e0e8e28483a380760e8e01b801284030eb4100c43904030d84100cb93040326c45bf41f789ba07de12881f789a607de5ce81f790c207de5b481f7973e07de5ba81f7887e07de10081f783ee0e8e1d1891787ba245e1d68917962a245e5bf89179362245e1d889179726245e0a6891786c2245e21c89178a8e245e29289178aa62d821d1c6d5170907de26981f7973a07de43081f796d207de5cf81f7887e07de10081f7874607de4b881f7970207de26981f7973a07de43081f796ea07de1d681f796d207de5cf81f7887e07de2a181f78a5207de2a981f7922e07de5c581f7887207de0fb899586c226561ae8995972626565ca8995932a2b6656c8b498bc62e124b8cb8112e3151c4b8c971169318545bf49a180da17da4b8cb8112e32e7c4b8c43f12e32c745c24917875a245e2a189178a52245e2a989179716245e21c891786c2245e1ae89179726245e5ca89179342245e4ca897090b3149c42cc3cb0a8d1a1e5c0868793621a1e4cc86878c2a1a1e5c986878fe21a1e58e86878fae20ba161cb8905872e7c161c68705870b0c3edc2bb11551a1e2cb8b5287472e041d1c4d307472e741d1c86107472da41d1cb9f074710fc1d1c20107472c541d1c251074713741d1cad7074725f41d1c3a30d0f165c343cb530d0f1b545c24597973e165e0aa85978a4a1e821d1c59707472b5c1d1c4d307472e741d1c86107472da41d1cb9f074710fc1d1c20107472c541d1c251074713741d1c3f307471a1c1d1c4ff0747151c1d1cb8b074714941d1c88d07470e8c4554687963a2e1221fc859087f27845c04201840210fe269843f87e610fe21f868790c21a1e128868789be1a1e26e86878d0e1f6e1ee87db97021f6e58e8b848d0f2b5c343cb9d0d0f1f9c343c45b0d0f2da4343cb9f0d0f245c343c4ff0d0f151c343cb8b0d0f149c343c3a30d0f1a1c3edc97d12ed1a1e44688aa87472b5c1d1c5ff07470b5c1d1c7f107471e9c5a9420189a608061f98201973a080621f82018fce080622d820195ae0806430820196ea08065b48201973e0806128820189be080612b820189ba08063ed82018fc208065c282019692080622482018a86080629482018a4a08064be820196c208065a9820185b6080657382018e9608061d182018d0e08021d1cb9f0747196c1d1c3a3171f1a545c7c0ff171f130c2b74b6195ae2d864be8b6191562d864468b528c4f276c3ef420190b2080622482018a5208063a58201971608063e08201906208063ef82018fe20806100862696a72e245a9c37316a7198c5a9c02d0e512d2642b8b498a8e2d261f48b4987ba2d262278b49959a2dfa21fcb85087f095c21fc251087f2cf421fc4d3087f2e7421fc861087f2dcc21fcb69087f2e7c21fcb53087f2e0421fc9e1087f2b5c21fc6f5087f137421fc43f169302345a4cb3f143d10fe269843f973a10fe430843f96ea10fe5a9843f970210fe1ee843f96e610fe5b4843f973e10fe536843f972610fe37a843f890210fe12a843f89be10fe12b843f81aa10fe092843f80ce10fe21f8b49899a2d262a38b4989522d262938b4896a72d4c5c24033807600ce5d9803296a7134c5a9cb9d16a721845a9cb7316a71bd45a9c4dd16a72da45a9cb9f16a7287c5a9c85916a72b5c5a9c25116a7095c5a9cb3d16a725b459fc76f167f0a543bc496d889e2cfa430c4d310c30944430c25710c32d4c430cb6110c32e3c430cb8510c31e3c430cb3d10c325b44304b8f96a62e3e5628b828fc702343f1c5df0fc7178c3f1cb7d0fc71f8c0184b7b96fe2dee59d8b7b966a2dee3108b7b8ed219525bcc3f909952d862698b61973a2d865bf8b6193622d861d68b6193562d865c98b6186c22d865a98b6192ea2d862188b6196b62d862298b8496bf2e045afc36116bf0f745afc43b16bf047c0944b5d94ce187a5adc3e916b70f745664b5987d2151a555c0511741047e09e811f823e2aaa4bacad712e92d5e1ac843096ab2b5c4564b5390ae2e125a7c4b3058b116c4bb40db9712036e0cf80db86e6036e14080db858a036e06d8ba0945f0fd421b4887973a221e56f888796d212ca164c2c9110f0b0c443cb89110f221c5cf4977971225de070828290c321844bbc85717092186128886189ba21861f988618966218622d8861915a2186430897790d625de42f8977911a25de5c58977854e25de3d0897783c225de5c289778ef225de2a3844e90c325ac430c3f310c312cc430c4dd10c30944430c8ad10c32d3c430c40710c32e14430c86112ef086c395486187e6218630688618966218622d8861973a218653688619726218613a886192d621865bf886192ee21862d2886196fa21861288861850621865c48861880e2186456886184aa218626f886184ae2186517886181b221862f988618c2a21865c0886191f2) (ReplayFast.packedGroup 6 0x76294801d97160076292801d889200765c1801d887e007600e80218e9600863d380218cd20086338802188ea0086010805f8392017e0d5805f8cc6017e410805f8fbe017e296805f8086017e3f8805f972a017e076805f86ba017e262805f8a06017e04e853a8087077c263402196720b4200ec525003b2e0c00ecb89003b198c00ec1c9003b2ce459d401383ee004e5c1801389a6004e5ce801390c2004e5ba801396d2004e5cf801384a2004e12a801389be004e12b801389ba004e1f9801387ba004e03c8013804a004e00e8013802600860a2802187fa008649d802189de00865c98021972a00862a3802189fe008601080439712010e16780438cc6010e143804396f60722010cb8b00432e74010cb6900432e7c010c43f00432e14010c08100431f04010c73f00431274010c44d00432a5c086401d89a600765ce801d90c200760fb801d970600765b4801d96e600761ab83748027134c009cb9d00272184009c3dd002713fc009c255002707dc009c4d300272e74009c8610027010c009c1c90027004c00ecb93003b0fcc00ec257003b137c00ec251003b01e400ecb83003b2da400ecb9f003b0074010cb8900432dec010cb8900430a1c010cbe50501004e1f9801389ba004e12b801389be004e12a801389a6004e5ce801390c2004e0fb801380f2004e5c180138042004e02c8013970a004e4e58012803b095400ec1f7003b134c00ecb9d003b218400ec043003b072400ec3f3003b095c00ec4df003b01e400ecb83003b2e1400ec01d00bf017c5c9401d87e60076269801d973a007626e801d84ae007626f801d84aa0076128801d90c200760fb801d80f20076040801d96e60076021801d839200760cf801d971600763d3801d90be00765ba801d87ba00765c1801d96d200765cf801d887e007600e816d832e05b654b816d8a8e05b62248a1a810324dc5ce401d971600761ee801d887e00765ca801d86ba00762a3801d8a0600763e0801d8952007629d801d8ab200763a0801d82da007621a801d803a02060a5808185a2020604081a19742068634481a1824a06860238338832f067c0cbcb8b032f1e9c0cbc85f032f0fcc0cbc257032f137c0cbc255032f134c0cbcb9d032f21840cbc1f7032f01e40cbcb83032f2da40cbcb9f032f10fc0cbc1a1032f1fc40cbc197037321140dcc23b03732dfc0dccb350373188452241978e7e065a0d0c7e105a1067e269819f973a067e430819f87ba067e5b4819f973e067e21f819f8e96067e2248546832f0fcc0cbc4dd032f095c0cbc4df032f09540cbc4d3032f2e740cbc861032f07dc0cbc079032f04340cbcb93032f0084009410d8e6e04365ce810d927a04364aa810d8fce0436572849c8087134c021cb9d00872184021cb6900872e7c021c3dd00870094021c3f300871374021c2570087137c021c255008707dc021c07900872e0c021c10d0087067c021c5d500870494021c14b00870084021c19700872e4c021c0430343141c0d0c1b90075067e269819f973a067e430819f87ba067e27f819f89a6067e5ce819f89ba067e12b819f89be067e430819f83ee067e5c1819f87e6067e12a819f80f2067e5bf819f8c2a067e329819f85a2067e5b4819f973e067e1ee819f804a067e331819f9712067e2bf819f887e067e5c5819f8f4e067e3f8819f833e06864f181a18d2206863ef81a18042068647181a1972606862c281a1917200c20cfcb69033f2e7c0cfc43f033f1d2c0cfc4490d8904360fb810d97060436269810d973a0436430810d96d204365cf810d87ba0436012810d89ba0436331810d87e604360d0810d96fa04365c4810d87ba04365b4810d973e043621f810d89fe04365c5810d8f4e0436076810d8fe2043630d8b7e81db1b945c240258a4a151a009cb830027004c012c05f0391004e5c18013843e004e10d8013840e004e5ba801396d2004e5cf801387ba004e49d801387fa004e1fc801386c2004e367801396fe004e0dc801381da004e56b801396d2004e5cf801387fa004e1fc801396e6004e21f80138c2a004e46b80138fe2004e2d18012804307dc010cb830043134c010cb9d00432184010cb7300432dd4010cb850043120c010c36100430fcc010c4dd0043095c010c4df00430954010c251004301e4010c3dd00432da4010cb9f004310fc010c1450043052c010c14d0043017c010cb7f00431424010cad70043081c010c8ab00430dd4010c3a300430094010c11b00431854010c01300431764010c6e500431de4010c19f0fe1004e5be80138076004e0108012804b2e0c012c207004b2dfc012c14d004b052c012c145004b2e14012c3dd004b03b4012c6e5004b2df4012c0e7004b0434012c48f004b00943e1c00d01850e8e1b083a3973e0e8e34a83a388720e8e1cf83a390b20aba1bacb9f06eb129c28140ed970603b610380ed87ba03b65b480ed973e03b621f80ed81da0dd63f883758c360dd65be837586ea039e073812486eb06841bac5250a8d03b65b480ed973e03b621f80ed8b4603b203ccb7500f30f7403ccb7300f32da403ccb9f00f30eb403cc20100f30fe403cc69500f30ff403ccb3700f32e4c03cc36100f3124403cc43100f32e1403cc14b00f30dd403cc07907471b943e14079970601e65c98079890601e65be8079874601e602c807986a2))))) (q (q (q (ReplayFast.packedGroup 6 0x16162278b5a8673033c19c45638b4e2ab22abc8bb151114de0aa8537829214de4648537915214de40688bc8a5b3db4296c3691ed5141e5c68507944222aa27aca470999131e0ba837288eb1c8c23aca810e4d09961328475803a098a1fbc84d146d0e8e34a8570867318542b242cf97120b3e57382cf83da0b3e0f183f6832306445c242c997020b2634f82c98c4e174a161cc2b05872234161cb8b05870b2409841fb8d3e07ee0fd89f4855716e45bf42819e0a0a0644882819e4a3cea12bc5290a95095643285e884a3174c128c69f04a3040c2ab41f794022e320dccb8b03733a0c0dcca87135d065e5c0819793ae2cc20b6c7eb02db306c3f4405f8ed217ca010cb8b00432e7c010caf5004314a4010c175088d007600e8021971a008602f8021804205b65c0814c81db0d6c2f0405f8042017e5c0805f89a6017e5ce805f80be03b65138b7e80bf008402fc01d00bf134c02fc25100bf095402fc25700bf0fcc02fc05f01db2e14076cb8301db2b5c076cb9d01db2cf4076c95901db2e0c076c2dd01db2e34076cb3d01db2b5c076cb9d01db05b4076c4b301db25ac076c19701d905b65c1816d85ba05b65c6816d967a05b656b816d970205b65ce816d82da06e63f381b994c206e653681b9972606e60cb81b9971606e615981b981ee06e65cf81b996ce06e61ee8948832f2e040cbc851032f14840cbc563032f02340cbcc1311d505b65c6816d970605b616e816d857a05b659e816d95ae05b65c0816d973a05b6580816d988605b6394816d973e05b62de816d940605b60b681979716065e5c4819790a2065e57381978de2065e3f88197832e06e61f281b9972a06e65a381b9982606e604681b98bbe06e62b181b996fa06e64aa81b98ed606e65c981b9918606e64d18030832f2e2c0cbc851032f2b5c0cbcb81032f04a40cbc5d5032f02340cbc4d9032f2e540cbc547032f23e40cbc2a5032f067c0cbcb7d032f1dfc0cbc67d108d017e00e805f84362e32010c4d300432e74010c02100bf2e5402fc05f032f065c0dccb7f035726ac0d5c3ad035726c40d5cb9303570f645ab4197803a065e5c68197832e06ae10d8b82832f2e140cbc05f032f00740cbc4d3032f09440cbc255032f095c0cbc3f3032f2cf40cbc197035718545bf41978f06065e42e8197971a065e5ce81978fe2065e0b68197973e065e24a819794b2065e530819794da065e5c9819785ba065e0cb81ab971206ae15681ab971606ae29081ab8bbe06ae3f181ab96fa06ae02e8652832f12540cbc85d032f2e740cbc7a9032f11840cbcb3f12d905b65c6816d8b7a05b6501853680bf008402fcb9500bf134c02fcb9d00bf094402fc25500bf095c02fc4dd00bf0fcc02fc05f02db2e0c0b6c16d032f2dfc0cbc5e7032f18540cbc985032f194c0cbc5f3032f16ec0cbcb93032f28b40cbc08d032f2e140cbc85d032f2cf40cbc7f1032f06840cbc495032f1f9c0cbc45b032f20040cb41a18b42068638f81a0833f11240cfc5290a69065e56b82c282db2dfc0b6c01d02db2e340b6c4d302db2e740b6c3f302db095c0b6c25102db017c0b6c14d02db2e140b6c85d02db2e0c0b6cb3d0d0d04464cc8b7e821b11244da405f803a017e10d8b8c8043008402fcb8b00bf214c02fc05f021b0074086cb8d021b134c086cb9d021b0fcc086c079021b0434088c21b02232e0c088cad7022317fc088c5fb02232e14088c95f02231de4088ca97022320b4088c73702231684088cb470223289c5bf410d803a04365c6810d80be0532010c05f00430074010cb8d00430944010c021021b2e7c086c5bd021b0acc086c529021b0444086c5f7021b0aac086cad7021b214c086cbdf021b01e4086c5ff0ef1008602f8021803a00862698021804204365c1810d84362e32010cad70043244c010cb8d00432e74010c07900432e14010c85d00431dbc010c77900432cfc010ca970043086c010c82d00430534010c36700430af4010c2ad0043008427a405f80be043642e8b8480bf007402fcb8d00bf134c02fc25100bf0fcc02fc05f021b2e0c086cb7f021b1854086c5d3021b065c086cb9f021b04340b6c0790d3d04365ce810d96fe0436608810d93b604364e8810d8d6204360b6810d821a067e4cc819f83be067e3ef819f8cd6067e5c5819f8566067e29485f682db29840b6ca5902db1c740b6c71f02d9065e2698197973a065e02f81979706065e5bf81978c2a065e2e9819784a2065e12b819787e6065e0cb819f9822067e4e8819f8d62067e0cf81ab8e3a06ae2d081ab8e3e06ae3f881a183aa1de20cfcc11033f18540cfcb9d033f12540cfc999033f20bc0cfc7f1033f2cf45c2419796fe065e30a819780f21a7a0b6cb8502db1de40b6c52115c104362f9810d8fce0436107897881db2e2c04ec2ad013b0acc04ec833171102064d5860c80f3178c5c2405f803a017e10d8b8c80432964010c5a100431484010c9b708550076269801d973a0076430801d96d200765cf801d803a00862a38021970a008621f8021889e00865ad8b7e803b134c00ecb9d003b218400ecb69003b2e7c00ec013003b2e0400ec1f7003b2e0c00ecb73003b10fc00ec255003b095c00ec4dd003b0fcc00ec01d00432e4c010c3610043140c010cb8500431e64010c55b00431544010c21b004329f4010c88d1155) (ReplayFast.packedGroup 6 0x2e74202c3ab090d0d7e193835f9e4a0d7e072835f9e760d7e55c835f9e6e0d7e4aa835f911e0d7e45b835f932a0d7e7eb835f87860d7e7ea8337866e0d7e2b489c4843308641afc35f080b033c202c615080b0534202c3dd080b1754202c08d080b2e14202ca95080b1144592437d85620df6360843686bf08641afc40506bf2e341afc64706bf0d7c1becc2311550d7e5c6835f8c8e0d7e1bc8b028433249410cc76d0433186c10ccb7d0433033c10cc6150433182c10cc6210433101410cc7d304331f6410cc52d0433053410cc3dd0433175410ccb850433214410ccb8b04330ab410cc12904332e2410cc2930433152410cc6eb04330acc10ccb9f04332a5410cc08d043323e410cc7c704332e0c10cc5a304331e4c10ccb9304331af410cc35f043308641becb6b0d8d08663638219856208661be82198a7a086610c86b68a5b2e34492445188a22e1221bcaed0f01101621b8405973a10162968405880a154e5b982dc8a5b033c296c6150a5b0f74296cb850a5b23ac296c5d50a5b2a5448b44518f2617e221bc93d086f192c21bc931086f023421bcb85086f2a5421bc3dd086f218c21bc43708a30534228c40508a32e34228cb6d08a3308c228c77b08a32e7c228c8ab08a32e0c228c52508a314a4228c52708a32234228cb8b08a3141c228c9370a8910de49e843790c610de3258437926210de0468437970a10de54a8437889210de1ee84378c3610de5be84378c2a10de0678437825210de16e84378efa10de56b843796ee10de2f8843796e610de5b68437970610de3e48437973e10de294843788a210de44c84378a6a10de3aa84378cb610de21b852d925a14b62a9860e88a32e7c228c52908a32e2c228c52508a30504228c8ab08a3141c228c88d08a324dc2a241b988a206e2072c0e514110eee6b683ba878f14b41e3491f88a228d224cc0e5093314b424c43c588a20f1629683c4830b11440c2cd6d030b03940c2438f88a20e3e6b6838e877335b41dc43039ada0c0a1decd6d077905f66b6817c864735b4191439981ca0e6244dc52d11350c9e0728326919714b448f42b588a20ad66b682b480170394005434788a20d1a015c02b11971144465459388a2164e0158592936b114471849af81ca3bb24cac52d1ee101060208de6834b06946d84971808237a24b6c4511c6925ae2288e3892bb0394777495981ca3bca4aac52d1ee525262968f74928f06946d7493d970a24f642b893d971a24f60a682dc9263033c498c61512630f74498c5d512630534498cb8d1263218c498c64b1263308c498cb6d12632e7c498c52912632e2c498c84b126322ac498c88d1263141c498c52512630494498c14112631014498cb8512632a54498c931127b2e0c49ec545126f2e7c49bc8c3126f11fc1d04931970a24c636a89318eee24c641289318a8a24161f9890589a61fb2325c9050c972e14325ca950c9723ac48b453d973e14f6077853d971214f65c1853d819e14f6233853d8d7214f654c853d93ba14f6325853d8ca214f653a853d944614f638b853d88c614f61be853d91da14f6186853d8dd614f6174853c922f023448bc2dd122f2b5c48bc925122f17ec2034905819e241630a890587ba24162ea8905970a23ae0a688eb971a23ae42b88eb8f2e102a46bcf2311af3c143f0cf410fc1230e5c488c3899e230e26888c38b1a230e33188c394b60aba45dc9310a7919a6694866992d219a245cc08d0ef50bde17b835090c70f742a348619e1e218643b82808f0b1e145c148538122214e04982a68dd70c34375c9050dd71344346463987ca18e2369c1910da705fc3f6447b8dd611ee36982c6850314b4140cf0f05033c2c140cf2905033cfc140c89305030004140ca79050311ec140cf7305032c24140484786ba28c23cfc79f1705211632388a49067251c1b948219a0220865e88d02900329446d147e39e0a1f8678f87358a5a1cd21dac7a507691f0e4bd8b848f8306943e0cd6d0f8311443e0c0e50f8314b43e0cdaf0f8337243e0cde30f831d243e0ce350f83393c3e0c8490f830e6c3e0c5910f830eec3e0cdab0f8337143e0cddf0f831d143e0ce310f83392c3e0c7bb0f830edc3e0c32b0f833bbc3e0cb8b0f833a143e0c9690f8321ec3e0c1130f83220c3e0c3230f833bb43e0c3630f833c2c3e0c59b0f833c8c3e0c3470f833d043e0c3970f8300043e0c6810f830c9c3e0cf1f0e6b3cf455f46dd97161b7611a86dd97161b7607785f68d9f1b74367c7350d9d1b761fa86dc8f131d0c3c4c20317110d265c283498a420d26609877685f30d245c4402b808200ae0158dee80830694020c04105f336bc17cc78905f32e2417cc2f90f83069c6dd4789834a1e2602087899b5e1e2617c877f8e7a36f2228c86308a32b0c5c340e58f1203965c980e588a203960728b948e031b9c380cacb0cb11ac634a893a834b35b40d240e58e0203960728b7c87b73c8c1edcf0507b73d041edcf1f07b700041ed412f87ba04ba348c3f30a951a2652a88a883372bcc0cd468786d21a1e1ae8687972a1a1e2f186b68b7316e448d466b918e19ae00d88b28cd319f45c546278e9237ba2f4cf0f0bd33c9c2f4cf290bd33c542f4ca071e1117861f984d48b7b22dc2dec3c30b7b3f5c54d45b98eca41122d1cb830b4729a42d1c7930b471b5422a458590ae)) (q (ReplayFast.packedGroup 6 0x10e2006d043001b1f24006d031001b0864006c3eb001b2e34006cb9d001b2da4006c75d001b22a4006d013001b2e7c006c569001b22f4006c3ff001b2784006cb75001b3f4c006c3dd001b3aec006c615001b350c006c61b001b2df4006c0cf001b2e0c006cdbd001b2194006c647001b2254006c547001b1514006c501001b13fc006c859001b0054006c88d001b004c006cb8b001b2e24006ce5d001b3904006c1a7001b2e14006ca87001b006c006c361001b0164006c4cd001b13d4006c207001b087c006cdef001b345c006c171001b130c006c93b001b0e7c006c3a5001b0514006c2af001b1bac006c789001b039c006c53d001b123c006cf17001b003402bc30b0069006e720801b9716006e5c1801b8c36006e5be801b8036015e22886d280372e7c00dc0eb0037086400dc61b0037185400dc6210037182c00dc0cf003737bc00dce83003700ac00dc8cd0037002c00dcf15003736f400dcb830037069c00dc9470037372400dc97100372e2c00dca870037378c00dc395003725ac00dce53003721b400dc87f0037221400dc9590037235400dcb9300372e7c00dc0150037404c00dc569003722f400dc3ff0037350c00dcb7d00371d2400dc96d0037393c00dc849003721f400dc32b0037257400dc5e90037081c00dc21f0037006c02bc59100af0eec02bcdab00af371402bc1b900af220c02bc9af00af1f1c02bcf0b00af3d1c02bc3db00af209402bc8f900af18e402bc05709270ac4249c145092719a4249c2eb0927345c249c01109271e2415a40eb843203ae00a80eb970603ae30d80eb96fa03ae30a80eb8c4203ae30580eb819e03ae0c180eb82b203ae6f780eb9d0603ae01580eb919a03ae00580eb9e2a03ae6de80eb970603ae0d380eb928e03ae6e480eb92e203ae5c580eb950e03ae6f180eb872a03ae4b580eb9ca603ae43680eb90fe03ae44280eb92b203ae46a80eb87fe03ae6a180eb8e9203ae4b680eb9c9e03ae42480eb90fa03ae19580eb92ba03ae10380eb843e03ae02b80eb9e8e03ae3e380eb935e03ae44180eb837203ae6e280eb9b5603ae1dd80eb8b2203ae3db80eb81d6124a02bcb7d00af23e402bc08b00af015c31c4865971a21963e48865973a21965b48865973e21964f0886595ae22aa02bc14500ad129e27c87a081d70044075cd2901d703ac6934015894e00561ab84cc80232df4008c8b30023231c008c011002b00545d04825864e2096792882581ca19ae7a0882481eb19ac5be401b973e006e5be801b8f6e006e249801b9a52006e693801b9166006e463801b81d6006e07a801b8022006e00d88659742219629d8b7890c71644431c3bb1b5521865c4886192c20ac23e3cb930f8f17a43e3d0130f8f15a43e3c8bd0f8f3c2c3e3c2810f8f0f6c3e347c9971a1f263e48924904b000439a47c98f922e123f1cc2f11551f261ee87c9971a1f263f187c98f1e1f2645587c9904a1f265c587c98a8a1f2626987c8904b0f74412cb8d104b30bc412c4fd173d1f8e5c187e387ba1f8e5c687e38c361f8e5be87e38c421f8e3f1882595ae20964be88259156209643288259442209642f8825973e20965c48825804a20962a2882589a62096267882589a2209622888258cc620962c68825920a20963b488258a2a209602c882580b620965c988258a3219523f1cb8d0fc71f8c412cc2f104b2b5c45547e397161f8e1ee87e389fa2e7a3e4c6d50f932e343e4ca210f9311443e4c7ed0f9324143e4cb0d0a3d11463e484518f9a1146412845188a21f8660987788fab19a4158437d86fa2e223e3c8f505611ebe23e8b9c8137025404dc09b054d1e1e44789948efb404c3bec7bb0efb21ec3bec8830efb26bc3becf050efb3c7c3becf3d0efb2ae43bec7350efb0f8c3bec9550efb22f43bec9490efb22dc3bed00b0efb40243becfd70efb09143bec6e90efb25ec3becfd50efb166c3bec3c30efb0d1c3bec9950efb0e5c3bec3b50efb1a041cc46898d121d721e2c87d078b1d541e2476d90fa1d56195895c8d9b2e4c366cf150d9b1e1c36643db97260f6e78a83db919e0f6a375cd290dd703c469346cd9e461f8a1bdc3fd06f5196e195865b9106196e4ae865b935e218224cc4990cb70c9c32dcb090cb73c943f045f19bae17c66ea85f183ca17c2325c7451369152643e854990f615261958549910615264ae85488c93044c19146458d9a1eba307cdd70c1f2ac46ea46019a0218063208d02883b107426645fd89d61802273c4e7056d17e644189ae8987130c2fcc559087115de5f385768be307745d0455388fe154e32485fc883b10742b7412d80b204b602d812d972604b63228654824b04b4092cbd5024915264d782808a7b251c29ecdc90a7b25c429ec7a30a7b25ac29ece530a7b21b429ec39b0a7b164429ec3bb0a7b36ac29ecdc50a7b379429ec7490a7b25b429ece4f0a7b212429ec3bf0a7b221429ec9590a7b377c29ec7450a7b26d429ece4b0a7b1eec29ec3b70a7b0cac29ec95d0a7b3c3c29ecf270a7b00ac29ec3c10a7b002c29ec8d50a7b2df429ec1130a7b0c8c29ec3630a7b247c29ec8830a7b26bc29ecf0b0a7b3c8c29ecf410a7b000429ec7350a7b3c7c29ecf050a7b0c9c29ec6fd0a7b2bbc15a452d8cd2349a243c59b068d00ce0198b7c88a31ddc228c8250fd910de3ea8b9c880b) (q (ReplayFast.packedGroup 6 0x1d5214ccd0105331da468142458d2a10e210fcb2d01ad086601582198f6e08662c88219877608660d282199b9208664b882198f4608664b582199ca60866440821980160866787821990ee08660898219864608661a582199b8a08661b182198b3208663a28219936a086672582198f76086643d8219910608664d782199e16086614082199e52086679882199e5e08664128219863e08663408219802208661cb821987720d1a103c49d069103be5b782b881bf2e1406fcad701bf1f844a640af81ea02be1aa8010813f411448d4089916e02261e18a6e803f0a8c00fc09f0bed004e4a380139b92004e4b880138736004e2c880138776004e6d580139b8a004e6f28013872a004e4b580139ca6004e43680138c4e004e4b680139c9e004e4248013877e004e442801392b2004e1de80138772004e1c88013936a004e72580138f76004e1db80138656004e4ae80139e1e004e793801390f6004e4418013935e004e78580139e46004e7a080139126004e4a480138056004e1e080138016004e46a8013912e004e1a38013872e004e34080138932004e193801381ca004e79e80139122004e4aa8013916e004e7eb80138dd2004e7ea80138786004e4ca8013876a004e1cc8013830a004e77e80139df6004e18085f0801b0864006c00d0027186c009cb7d00271854009c6210027182c009c0cf00270f74009c14d00271754009c12900272e14009c013003f081c00fcb83003f244c00fc089003f2e7400fc3b1003f087c00fc7d9003f214400fcb8b003f03dc00fcad7003f082400fc68f003f2e4c00fc361003f1af400fcb27003f007c057c481015f1254057c057173d007e5c9801f81d2007e077801f86a2007e057801f8232007e247801f8d1a007e45d801f803e037e06f8310843f003410fc3dd043f086410fc14d043f033c10fc60b043f188410fc615043f186c10fcb7d043f004c10fc207043f022410fcb9d043f0ec410fcb83043f244c10fc5d5043f023410fcb85043f2b5c10fc5fb043f2cfc10fc779043f2a5c10fc4d5043f140410fc82d043f007410fcb47043f06843f6408987ba02260a680898baa02260468089970a022609480898112087e428821f9716087e0a6821f8a8e087e14982dc81132e0c044c91301130534044c3dd01132b5c044c20901132cfc044c7790113115c044c4d50113151c044c90501130504044c1d50113239c044c4d901132e4c044c31d01130d84044c71b01130eac044c4cd011306a4044cb2701130d44044c245011312c4044c089043f02cc10fc4f5043f046410fc4b7043f102410fc40f0979081e10d800c8027033c009c61500270f74009c00d00270534009c5d500270234009cb8500272494009c2070027087c009cb9d00270ec4009c29900272e0c009c91300271e3c009c77900271734009c4d900271354009c50100270754009429984360032009c0130fd9087e103821f819e087e30a821f87ba087e006821f829a087e2ea821f924a087e046821f970a087e094821f843e0a665c1829992260a663c782998ef20a6659f8299944a0a6626a82998a8e0a662458299920a0a660a08299915a0a66228829983aa0a6615e8299911a0a665c5829991ce0a665c4829981de0a6614c830b8d1a0c2e5c9830b88860c2e279830b96be0a0a10fc21b0019081e06782078c2a081e1ee8207801a081e0a682078baa081e4928207811a081e5c282079142081e103821f8902087e2a9821f973a087e1d8821f843e0c2e5c1830b92260c2e2f08b46843f086c0064207801a081e4508207819e081e30a820787ba081e0a682078baa081e4928207811a081e5c28207840e087e5ce821f96d2087e1d8821f973e087e10f830b97060c2e489830b91720c2e3bc830b967e0c2e54b830b8bc20c2e27e830b905a0c2e26a830b968e0c2e5c5830b80260c2e32285a0843f086c0064207801a081e4508207819e081e30a820787ba081e0a682078baa081e4928207811a081e10c8207840e087e5c1821f9226087e3bc821f967e087e2f0821f944a087e3f6821f83aa087e473821f9726087e1b0821f8e36087e1d5821f96de087e593821f89ea2e7a103c21b001b2e14006c207001b2e34006c857001b003410fcb83043f1e3c203400d971a0036006821f8aa6087e5ce821f840e087e1ee821f8902087e241821f9726087e4d8821f8a021832103c207043f2e7c10fc00d043f120410fcb8d043f2da410fcc2f043f2e7410fc47f043f11f410fcb93043f2b5c10fc8ab043f1f4c22a4207971a081e4f0820787ba081e5c28207840e087e10f830b97060c2e3c78406843f2e3410fc00d043f154c10fcb9d043f120410fc483043f2e4c10fc9b1043f1404306420787ba081e5c6820793c2081e00682078aa6081e5ce8207840e087e44a821f89fa087e5c5821f843e0c2e5c1830b8daa0c2e2a2830b8a020c2e009830b8fda114210fcbdd0019081e5c6820793c2081e56b88aa828b220c0a2c9af028b3c2c41240eb8fc21dda073c9b501cf1d146f7400d971a003600680e795ae039e203892480af0f7427e401b81ea2032006c3dd001b2e34006c7c9001b2e74006cb69001b2e7c006c9e1001b003400dc5450037140400dc4ff0037004c00dcb8b00372b5c00dc8ab00372e1400dc45100371b543f64015855e005634a8015873e) (ReplayFast.packedGroup 6 0x345c16643a18a5e198a180c30112b10e460b783918466098a000c897000300041c8c4b51e7d0dfe046863686eb377c3254355864e0d5607283559e4a0d5679e83559e6e0d5655c8355911e08164aa8205932a16f205ccb8b017308ac05cc20501730fcc05cc4df01732d3c05cc0b9064908165c582058cc208161028355836e0d56419832486931c1c5ce432b85220cae547832b9e620cae7a48280864b191c192c2af064b128c04b431f970a0c7e3b9831f980e1dda185ca590e99018e1158062860321fc44242ef8b160a0210fc21f11450426089810885db0b1c176c46112510b2e26e8564854b0f0c535413382660a9609e812884ff2e3413fc40d043f30ac452420d972a08367a4820d864a0a02103c591077507860c081e189da078633181e189f20dca0e1cb9303873a0c0e1c947038737240e1c97103872e2c0e1ca870387378c0e1c395038725ac0e1ce53038721b40e1c87f038722140e1c95903870e6c0e1c59103870eec0e1cdab038737140e1cddf03870e4c0e1c96d0387393c0e1c849038721f40e1c32b038725740e1c5e9038700ac0e1c8cd0387002c0e1cf15038723540e1c1b90387220c0e1c9af03873c2c0e1c82503873c8c0e1c68103873d040e1c397038700040e1c3470387166c0e1c36303870c8c0e1c113038734a40e1cd27038719ec0e1c6770d9906fe3248362832721ec0c9cdc503271eec0c9cddf0327192c725417183c20ada084c323021105260a4859680ef01dc340410b83321e82084c68102130d8c03bc487072d011e1dd80478b22011e1d980479a86011e33981128077081c5c2403191222552007c32306c50036067800d8c2a0036006800f972a003e30d800f96fa003e045800f801e00c65c68192801f003c018c8571709003e067800f8c2a003e006800f972a003e30d800f96fa003e045800f8326003e006800f972a003e067800f8c36003e30a800f8062003e007803b973e00ee5ce803b971a00ee5b4803b87ca00ee5be803b811600ee4ba85d4801f003c01dcad7080d003e5c6800f8062003e5ce800f8c36003e5be800f801a003e5ca800f8116003e30a800f8c42003e305800f819e003e5b9800f96d2003e1f2800f86ba003e34e800f8bca003e2fa800f8c6e003e02b800f85da003e177800f8a02003e47c800f8c72003e51f800f90b2003e152800f80ee003e0a5800f808e003e00e800f86fe003e272800f8216003e4be800f973a003e5c9800f9362003e5c5800f971a003e007803b970600ee536803b8b6a00ee3f3803b91ca00ee22d803b841a00ee158803b8cfa00ee3a5803b80e60422007cb7d001f140c007c375001f12a4007c53b001f05c4007cba1001f003c01d4031837e00c601881c38c36070e5be81c3801a070e5ca81c38116070e30a81c3819e070e1f281c385aa17520dfcb8d037f00c40dfc61b037f2df40dfc00d037f2e540dfc615037f033c0dfc3e5037f18e40dfc547037f0a4c0dfcb8b037f212c4be40318c3600c65be8031801a00c65ca8031811600c630a8031819e00c60c98031801a00c65ca8031806206fe30d81bf96fa06fe30a81bf819e06fe5c681bf837e070e47c81c38386087e42b8b8483872e340e1cb7312e906fe5c681bf837e070e42b8b84837f00340dfcb95037f033c0dfc615037f186c0dfcb7d037f00c40dfc1bf03872e340e1c97511f106fe5ca81bf971a06fe1f281bf96fa06fe5b481bf96ea06fe5cf81bf887e06fe02b81bf95ae06fe5c581bf91f206fe51f81bf8a8e06fe28381bf8a2206fe28981bf898610720ddcb8303771b543c64193829a290a029ce5d00a7204c72d4031819e00c630d80318c2a00c600680318062014e5be8053972a014e045805387ca014e2ea814c8077014c01d40ef8f1e03ba018cb8d006300c40c9c857170900c60188193801a064e5ca819387ca064e56b8193971a064e4558193911a151a096cb8d025b2dbc56340a183262e52018cb8d006300c4050c857170900c656b8031806202860968b9e806300c4050c0cf0143186c050c60b01431884050c61501430034050cb8501432e24050c4eb014302840ddcad703772e540ddc3e503772e340ddcb7d0377022c0ddc6d503770c2c0ddc35d0377154c0ddc4cd037718dc0ddc21f0377125c0ddc2ed03771cac0ddc02d0377147c0ddc285120900c606780318c3600c630a8031801a00c65c68031806206ee42b8b8480632b5c018cb95006300c40ddc12d173d00c656b803196fa00c60458031825a00c2050cb8d014302840ddc8571709028656b80a1814206ee5cf812d971a04b63f1840c81432e0c050cb9501430f94050cb7d0143022c050c12d014300c4050c301170900c656b803196fa00c601880a191f2028618f88aa80632e24018c4eb00632df4018c1bb0063070c018c1bf00630dcc018c27f006300ec018c031014301bc050c0a105970bac165c69505970b2c237431f97120c7e275831f8bfa0c7e1d0831f8a3e0c7e20d831f85960c7e567831f8a4e230a096cb89025b13ac096cb83025b2e54096c847025b0d74096c47f025b17d4096c637025b140c096c3a1025b147c096c2ed025b05c4096c8c3025b198c096c58d025b0014096c509025b1da4096430b972a0c2e1f2830b96fa0c2e045830b8b460c2e2f28b9286032e34180cb6d060323ac2ea42b9876e)))) (q (q (ReplayFast.packedGroup 6 0x13d410fcdc5043f2a3c10fc95f043f10ec10fc1b9043f04c410fc855043f0e7c10fc5f9043f1b5c10fc6eb043f3c2c10fcb7d043f2a7c10fc2cd043f3c8c1c640f7970603de05080f78e3603de5be80f78caa03de36b80f790221caa077c4cd01df156c2a3406394062e32017cad7005f2e1c017cb7f005f26ac017c21f005f1574017cb89005f0f74017c12d005f2e0c017c835005f134c017c3f3005f1d24017cb93005f146c017ca61005f1a2c017c4b3005f137c017c4dd005f2e14017c0ef005f2e2c017c6f7005f08ac017c0f7005f018c017c04d005f098c017cb3d005f0a0c017c72b005f1694017cb7d005f0174017c02f09af216c26bc76f09af1acc38d402f8baa00be4cd802f805e135e08b84d78256135a07bcb8701ef2dfc07bc9ab01ef087c07bc55d01ef2e2407bc12d01ef2e0c07bcb8501ef03bc07bcb8b01ef08ac07bc6f701ef134c07bc3f301ef146c07bca6101ef137407bc3dd01ef20d407bc74901ef2e4c07bc68b01ef248407bc4df01ef138c07bc99b01ef03dc377c3610ddf1bbc3e3cb5f0f8f10ec3e3c27d0f8f04643e3c9d30f8f0d443e3c3130f8f2df43e3c5a91479087e56b821f843e1af65cf86bd97161af61ee84fc843f2e1c10fc12d043f2e0c10fcb7f043f2e1410fcb9f043f26ac10fc835043f146c10fca67043f0fcc10fc4d3043f1a2c10fc4dd043f087c35ec3f70d7b2e2435ec2bb0d7b265c35ec53b0d791ed65c487b58f6a0b1a271c85b09c50ed631c82ae82630ed45c2412d843604b63e3812d971604b6098812d970a04b609687c9973e1f2629487c8825b2e34096c12d0fa721ac3e947c98f92152a3eac43d0fab05842b847c984361f265c387c996fe1f2609887c98f8e1f261f987c989a61f2634587c984ce1f265c587c9973e1f265c287c98a521f2626f87c9971a1f263e487d5914e1f4e61088a48f932e7c3e4cb870f93191c3e4cacf0f931b7434a47c782621f1e5c287c784361f1e5c687c7909a2b523d1c39f08751d963cb83f68e973f543a5c39d07851d2653680808bfb031c2fec24f0bfb20cc15743b58ede0ed660f8774826317f4098cb8902632dfc098cb8702631d24098c74b02632e2c098c531026314bc098c131076b05bc1dac181076b2e141dac3b50ecb191c3b2c6f70ecb0ab43b2cc21114d0ed65c483b58cc60ed65c383b584560ed61da876586e61d9641987658d161d961f987f282632e24098c1310ecb2b5c37b474b970a1d2e4268ac48e93152c3a4cb890e932e1c3a4c74b0e932e2c3a4c22b0e931d243b2cb850ecb2dfc3b2c3f30ecb134c3b2c68b0ecb2b143b2cc210ecb1bdc3b2c1b706e51d2e5c2874b909a2b123a4cb7f0e932e1c3a4cb890e9326ac3a4c7490e972e2c3a5c60b0e9719843a5c0cf0e97031c3a5c4d30e972b5c3a5c6f70e9702e43a5c21b11491d265628749909a2e12396c29f0e5915761f9855d89a6221a126c24d17090f461e8855c8e8b0c9c072424d8ede09363b9824d849a1272344c689173d1c6e2d2871b8b6a1c6e5be871b81422e4a07dc7b701f70e6c07dcd2901f7349c07dc0fb04051c063808b828e0f2e4c383cf170e0f0bec383c3990f491c064f58964810302045ce46f7855a211233ec2f3062d15de5cf85778a7615de2bb850a871b390c1c6cb87071b350c1c6c38d0cfb003c33ecb950cfb3d1c33ec59b0cfb162c33ec3470cfb19f41e346e997061ba63d586e98b6a19de408872687a70f7c1e9c67707a73f5c1e9c221073b1e1c1cec39d07a51b4e41a8b7e8d7b120435eca6d0d7b133435ec36117250a963c382a5854a22a233ec3970cfb3c7c33ec681064d19ee45b867b8f0e19e656986788adb226c2b64679919615b233bc89b113919a6465889c87a70f4c4ca439592e20e52020c0410cd119ae4b88668834b06946e54363834a37221a5c9471b910c8e191834a82fb05f41b14321864226ba1f1c3e312910f7e1ef895486670ccc4ac4395872a25aa334c7a312d50e4e1c9896c8c931d244b640f1970203c607881288c8b2adc5c2464196aa0b72031c2ad00c50bb61768b9c84a309445c044cb89962e7a0f0c1e1171111d623a8b8283431c740d0404383c6010a31cc90f173d09565b6825487c32dd41f044f189e22dfa313c7ef170d18865788b9c87230e445c3461b93562dfa305c6f7170d17f610d8b8c8beb17f45ce40ef909a03ba2f8c701170d173e2e78b868bc3086c5c645bd80b2268a113cad7044d04960928b808b472bac5cf416d82da2e1a2cbc21b171911ce0c7847282470fa40914591902a2d4a288cb930a233c5c288c2fb11ad0dd672583759b8a0dd2283cfc10a0f0fc47e144f382560a22278c9ab0ca513965bf84e58c32139632984e5933e1b0225ac40d0f1112c679384b18bd23c5a254c6190953201439544998ed20a1a249c467052d123e1aa848f867a1d9214bcb9f052f2b7c14bc29710e10bbe4a782ef858e0bbe17788bc8917224c4a44487910a2562237cf0b08df3c14237cf0d08df3ca4237cf2308a33c7c33543b597120ed633183b589e20ada102cab9040b0ed4102436986d20c4220ec6410561103e6f7840f970a103e0dc840f923e103e4b481be881b0c1c204cd010813340c204c601081318c415841d993ee07664f981d9974607660eb81d88777349c1ddc6790fa90ece007859a859b) (q (ReplayFast.packedGroup 6 0x27a21f2c3f108650f5e4088654866f1e9419bc3df066f22dc19bcfd7066f1d2c19b43d39012396a1e8c02f07a30f5c1e8c3a508610f1e34a8576876b26c45c94341829a0d065c3834184fe0d06452834197160d0634d8341846a0d021c6caad16f90d3e10d8b8c85a7378c1ca427d9b56069212fc6cb04bf2e7412fc44b04bf118449a424388d22e720cacb89032b06440cac6d9032b150417c40af9e1a02be43e80af90f602be79380af8eaa02be2fc80af800202be78488d6805f1354017cad7005f2e1c017c02f015f134c057cb9d015f2dd4057cb8d015f02bc0a6410d8a520436119810d846a0ed207bcb8701ef2e7c07bc3d101ef137c07bc4dd01ef2e2c07bc52901ef13f407bc6dd01ef03dc077c2af01df08cc31c40e58f4a0f4a057cb87015f00bc057c4d3015f2e74057cb7f015f2dd4057cb8d015f086c057cb83015f30e4057c835015f00bc057cb87015f134c057cb9d015f2dd4057cebd015f2d9c057cb9f015f1674057ce83015f018c057ce5b015f390c057cdef015f2e14057cb8b015f2a1c057c041015f394c057c86d015f21fc057c487015f00ac057c8cd015f002c057cb8d015f2dc4057c21b015f36ec057cb83015f2e24057c73d015f0d2c057cde3015f1924057ce4f015f2124057c87d015f1d54057cf0f015f21dc057c367015f0b04057c2bd015f0434057c4df015f0f44057cb7f015f1e24057c223015f0824057c3eb015f40c4057d043015f1a24057c4dd015f03bc057c191015f1b5c057c6d9015f1504057cb7d015f0654057c1ad015f112c057c009015f162c057cd17015f02bc072c39b01cb0d0c072c04701cb36ac072cdc501cb06e4072c5f901cb3c2c072cf2901cb090c072c85501cb350c072c8f901cb003c072cf4701cb166c072c34701cb0e5c072c68101cb0c9c072c0e504bf3c941e342439716090e5c28243970e090e4af8a48835b2e240d6c24311fd02be07a80af916a02ba077c02f01df2e1c077c4d301df2e74077cb7501df2e34077cb7101df086c077cb8301df2d9c077cb9f01df018c077cb8901df0af4077cb8b01df2dfc077cb8501df06b4077c48101df2c04077ca5901df2984077c0ef04bf1ed412fcb9504bf2a3c12fc131149106b65c181ad970a06b65c581ad970e06b62f681ad8e5206b65be81ad832a06b611481ad82622922086c02f021b2e1c086c4d3021b2e74086cb75021b2e34086c14d021b00bc086cb87021b134c086cb9d021b2dd4086cb8d021b086c086cb83021b2e14086cb7f021b2e4c086c68f021b1b64086ca6d021b16d4086c725021b0fcc086cc39021b1f9c086c27b021b1aa4086cb7d021b032c086ca3b021b08dc086c475021b2d9c086cb9f021b1674086c367021b018c086cb8b021b0af4086cb89021b1274086c811021b04340d6c855035b1d840d6c763035b23e40d6cb95035b24e40d6c8e1035b22bc0d6ca13035b0f740d6c739035b0d3c0d6c65f035b23c40d6c83d035b06b4430410d970a0436086825f8a8e0f72114ca8f04532a5c23140ef87ca03be1ad80ee844f2e14113ca59044f2984113c521044f00ec113c5df044f06545be414b9bae052e6ea814b94ee05c2017cb87005f00bc0a5cb9d0297134c0a5c54507b904b61178afa821f097c5c3402f805e043e2a283dc815311ac266402f95ae00be01780a98152053207bc10f01ef150c2fb40a996fe02a64d580a9970e02a626980a9825a02a65c180a987e602a628d80a994c202a65c280a989ba02a649080a9896602a634580a994ce02a601780a981ee02a613380a9871a02a63a480a989be02a65c680a9914a02a613f80a987ba02a632380a9969602a634d80a9971602a62a380a98a6202a643780a9885e02a621680a9829602a626680a98152089e1138229845209f6169827d816209f61a8827d862609f65be827d8b5209f636b827d971209f65c1827d8caa09f6395827d81b209f64e9827c871b2d441c6c8a5029903de56b80f7805e03de0a680f784fe1af2017cad7005f0f74017cb85005f2dfc017c9ab005f2e1c017c4d3005f04b4017cb83005f0fcc017c275005f146c017ca61005f03dc017c267005f2e24017c02f071b2e341c6c1f7071b2e2c1c6c49d071b0d9c1c6c2bd071b018c1c6ca67071b01341c6c749071b2e4c1c6c921071b13741c6c835071b0e3426bc5d509af04a426bc36109af023426bc4cd09af1dd426bc96f09af0d3c26bc19109af151c26bc6b509af050426bc9f909af1e8c3a3438d970a0e3642a838d8ffe0e36126838d96fa0e362f180a0843f1edc43140f7805e03de5cf80f781ee087e2ce8b8a81ef2e7c07bc3dd01ef13f407bcb7f01ef2e1c07bc4d301ef04b407bcb8301ef0fcc07bc74901ef3c5c07bc02f01ef3af407bce4301ef26ac07bc27501ef146c07bca6101ef2e1407bc97b01ef37bc07bc04101ef394c07bcb9f01ef018c07bce5b01ef21b407bcdbb01ef2e2407bc73d01ef0d2c07bcde301ef192407bce4f01ef212407bc3bf01ef121c07bce8301ef21f407bc75501ef3c3c07bcf2701ef0f7407bc02b01ef0f0407bc00b01ef235407bc74301ef2e4c07bca6701ef1a2c07bd03101ef12cc07bc92101ef137c07bc4dd01ef0fac07bd04301ef1a2407bcd1701ef03dc10fc39b043f011c10fc6b3043f0d8410fcdab043f03bc10fca1f043f) (ReplayFast.packedGroup 6 0x2e4c01ac93b006b0d8401ac6cf006b13d401ac431006b11ac01ac30f006b0c2401ac2b7006b005c01ac1770069036e5c180db8f1e036e5c380db89a6036e1f980db8fce036e26f80db89ba036e2da81868173120405cc6f5017313d421a4097970e025e03080979706025e2d4809789a6025e26e809787e6025e5c280978f1e025e1ee80978316025e28d80979242025e25980978dea025e22d8097812e02e62ae80b9971202e62a380b9835202e626680b992fa02e645680b9932e02e62448932812f00bc04bcb87012f0f7404bc061012f2e0c04bc5a9012f146c04bc921012f1bd404bc435012f13d45cf406180c2025e1ee854480c30d3c030cad700c302e4030c3dd00c3025c030c06101b72e1406dc0db01d32134074c4ff1715036e5c380db87ba036e5b480db973e036e01280db829a036e12580db9156036e32380db83c2036e42f80f6812f018404bcb87012f02e404bc24b012f060404bcad7012f0fcc04bcb87012f134c04bc4b3012f116c04bc14d012f137c04bc3dd012f09fc04bc8a5012f191c04bc065012f157404bc88d012f025c5cf4065971601965c4806586e6019633180658a5e151a030cb8700c302e4030c25300c3137c030c17f00c32df4030c16f00c30604030c19100c32e14030c3dd00c3177c030c06100cb2da4032cb9f00cb14ec032c02500cb13b4032c31d00cb036c032cad700c9036e5cf80db90b6036e42680db9716036e4cd80db89ee036e1fa857680cb2dcc032c76f00cb13fc032c50300cb2e2c032c35d00cb1484032ca971729018656b806187e601865c3806189a6018613a8061970a018605c806184a601860bf806196fa01862ef8061849601860c8806180c201962ae8065973e019603280db909a036e02b8b8a80cb1dbc032c77900cb262c032c49d00cb1cec032cb8b00cb2bd4032c52900cb0de4032c647054d01861f98061970e018626980618966018622d806184ea01865c2806181720186129806182fe01865be80618bbe0186125806189be01860c0806183220186017806187ba0186032806190b6018642680618baa01860948061807a01865c5806181d20186346806181fe018603080db86ae036a032cb8900cb1dbc032c77900cb262c032c49d00cb2e2c032c45f00cb01940e7c3a106e502e605c81cf87ba15120c5c6d3170d04ce2948133911a04ce5c58133909a22aa05cc34f01732e1c05cc4d30173062c05ccb9f01732da405cc55d017304cc05ccb850173086c05ccad701732e2405ccb870173031c05cc0cf0173073c05ccb8b0173229405cc6f70171073e426853883172e1c0c5c02f031704cc0c5cb7f0317031c0c5c4df03170f740c5c36b03172e4c0c5c3610317216400a4133970a04ce5c381338266062e0a6818b971a062e0c581cf973e073e5b481cf8aba073e5c481cf8c16073e13181cf9716073e34d81cf909a229a0c5cb8703170f740c5c133031705340c5cb8d0317062c0e7cb69039f137c0e7c4dd039f2e140e7c1cf04ab2e2412ac4ff04ab2e3412acb8b04ab213412ac85f04ab2b5c45541cf8c16073e4ab8254812f2b3c04bc3f5012d062e1f9818b970e062e269818b8966062e22d818b8266062e0a6818b971a062e26f818b89ba062e5c2818b84c6062e0c581cf9712073e2ae81cf839e09ee5c5827b846a09ee11983c6839f2e340e7c84d15a9062e5c6818b8c16062e5c5818b909a25d2099c59702672e1c099c4df02672e14099c02f02670f74099c1cf02672e4c099c93b02670d84099c0ff0267062c099cb9f02672da4099c13304f7216c562418b805e062e1ee818b970a062e0c5827b839e09ee5c9827b927609ee1b0827b890613d20e7cb87039f0f740e7cb85039f134c0e7c3f3039f073c13dcb9f04f72da413dc55d04f7125413dc34904f72e2413dca5f04f7182c13dc26304f72e2c13dc23704f71a6c13dc84d04f7286c13dc4490a8d073e1ee81cf839e09ee27f827b970e09ee5c2827b839e09ee5b4827b89be09ee26e827b971609ee426827b84aa09ee5c4827b90be09ee10d827b95ae22aa12ac26304ab2e1c12ac95b04ab08bc12ac53b04ab1a5412ac97d0995073e5c381cf84c6073e26981cf89be073e26e81cf87e6073e25981cf88b6073e0e78255846a095630582558722095634a8255971209562ae8576839f073c5c2418b970e062e269818b89be062e1f9818b96e6062e0c582559726095649d825584f609565cf82558aba09565c482558c1609565c58255909a095213dc6b104f70fd413dc3ef04f50e2642d850484f72e1c13dc26304f71d1c13dc23504f72e2413dc7651715073e5c581cf909a2b120c5cb730bb9061e5c181878caa061e0c68187839e061e3928187841e061e0c3818b84f6062e408818b9712062e1c4818b81b2062e016818b95ee062e57c818b8972062e25d818b8e12062e0c58642871b016c1c6c059071916a65b985a994ce146a099c263026704a4099c1330c050fae34483ea8a6f14dc1f544e38eba0faa26bc8c907d5103e721840f8696103e169840f9ca6103e436840f9bc6103e6f7840f8c92103e727840f9092103e1df840f890e103e015840f8782103e005840f8736103e017840f9fa6103e103840f9b56103e6e2840f9bbe103e325840f9c96103e3dd840f876e103e207865a88eb296449a44699e0a))) (q (ReplayFast.packedGroup 6 0xd1c03fc59b00ff003c03fcb7f00ff345c03fc74300ff0d0c03fca9f00ff01fc0a0c55f02830afc0a0c357002103de1ee80f78f6e03de37580f7945e03de08b80f79a2e03de680839a81d31754074c08d01d32e2c074cb8301d304c4074c72901d308a4074c80701d31ff4074cb9501d320f4074c0f101d30d7407f40a78196029e22480a7812e029e01780a7806a029e5c680a7829a029e03080a79706029e5c280a787ba029e5c380a79712029e03180a783ee029e5cf80a79716029e1b380a790aa029e05380e9825203a60a080e98a8a03a626e80e989be03a626980e981d203de24080f794da03de53080f794ce03de37a80f7835203de26680f7972603de21a80f7870603de05980f7870203de4b780f78c3a03de08f80f78a7e03de117836c81d300d4074cb8701d32e34074c14d01d32e24074c06301d32e7c074c3f301d3134c24a40db941a036e0c280db81ca22f2065c3dd0a8d025e0178097806a025e5c68097829a025e03080979706025e5c2809787ba025e5c38097812e032e06d80cb818e032e06580e996fe03a65be80e98dae03a656b80e98d1e03a630e8b9281b72b5c06dc0db01d30f742a240db812e036e01780db806a036e5c680db829a036e03080db9706036e5c280db87ba036e5c380db87e6036e26980db81d2036e53680db9726036e30e80db81ee036e5c480db81b605f636b817d84be05f65be817d814205f6359817d92be05f65c5817d846a2cf206dc0f701b700bc06dc03501b72e3406dc14d01b7025c06dc3dd01b7018406dcb8301b703a406dca6d01b72e4c06dc61d01b71bd406dc0ff01b7036c0becb0102fb29840beca5902fb2e1c0bec4df02fb2e140bec22702fb2e2c0bec99b02fb1f5c0bec77902fb2cfc0bec82d02fb1cec0bec1a102fb1b240bec2bd05f103de01780f7806a03de5c680f7829a03de04b80f787ba03de03080f7970603de07480f794da03de5c980f78c3a03de5c280f7970e03de0fb80f7845e03de5c580f7967a089a074cb8701d3134c074c3f301d303a407bc495173d03a604b80e9970e03a626980e987e603a622480e9806a03a65c680e9829a03a603080e9970603a65c280e987ba03a603180e98a5203a65c480e9971603a623a80e98fce03a607480f78dae03de36c80f7889603de5be80f7893a03de38580f793c603de04680f7811603de4af8b9481d32e34074c14d01d3018c074cb8901d32e0c074c3dd01d31c8c074c72901d3201c074c7fd01d3067c074c9e301d30234074c1d101d31c6c5bf40db812e036e5c380db89a6036e1f980db805e036e01a80db971a036e0a680db80c2036e5c180db970a036e1ee80db8966036e06d80e994da03a653080e994ce03a605c80e9972603a65cf80e98c3a03a656f80e9971203a60fb80e9845e03a65c580e9809a03a659e864481b7146c5c3409787ba151a01ac035012f0f742a24035970a00d61ee8035812e00d64268035971600d627f8035970e00d6269803587e600d60308035970600d656880359e2e00d60178035806a036e0a680db9d76036e5c280db812e036e42680db9d0a036e72180db9b76036e42d80db9a86036e5c580db92d2036e3db80db840e036e1b180db8a36036e53080db84ea036e4bd80db85a6036e72980db8b52036e3c780db914a036e25980db81b603a62ae80e99cba03a643680e990fe03a624380e99bc603a626e80e9971203a64fd80e99b5603a66e280e99bbe03a61c980e99c9e03a642480e990fa03a63aa80e99e1e03a679380e9805603a644080e9801603a646a80e9941a03a680980e9a06203a682180e996a203a626b80e9915203a645e80e9969a03a67e180e99a2e03a65bf80e989be03a61ee80e99fa603a62a380e98a6203a63c480e98f8237ba06dc64701ed025e6f78097970e025e017809787ba025e01a809780c2025e5c18097970a025e3c780978816025e2d4809796d2025e5cf8097804a025e1ff8097a086025e2698097a062025e1f58097829a025e45580978c8e025e75d80979a2e025e5bf809789be025e26e809787e6025e6dd80979fa6025e72180978056025e27f809781ee025e2a3809790b2025e7418097950e025e42f80978f12025e02080979712025e72e80978736025e02380979ca6025e4008097919a025e1b1809790da025e6d580978016025e6f1809790fe025e6e280978c92025e24380978372025e72780978bf2025e424809790fa025e3aa80979e1e025e785809790ee025e7948097904a025e00080978d02025e1cb8097868e025e2cd8097812e036e24080db94b2036e53680db94c2036e37a80db899a036e24e80db8a22036e50f80db8aa2036e37580db8656036e0be80db863e2a7a04bcb7f012f1e2404bc02f012f2e7c04bc3ff012f345c04bcb83012f3f4c04bc7e7012f0cfc04bc45b012f061c04bca9f012f16d404bc17d012f1444375403580c200d65c18035831600d65c28035806a025e42d8097970e025e017809787ba025e42680979716025e03080979706025e269809787e6025e09480978d8e025e5c9809789fe2b4201acb87006b018401acb83006b1b4c01acb7f006b2e1c01ac02f006b0f7401ac097006b018401acb83006b16a401acb69006b2e7c01ac025006b137401acb85006b1e3c01ac859006b02e401ac33f006b2df401ac0db006b) (q (ReplayFast.packedGroup 6 0x3ac5c2415b8c8e056e15988aa82832234456412f90ae0dba094c1e702e1049639c8125824a23ca093c177164504961748b9282371c0c5be410b96fe042e4d4834c81ef1a3406240f1973e03c627580f18ff203c60858284818b04a4062cbb7018903a63dd80e98cae03a672e80e9868e03a639e83b280473f4c011cb9f00470fac011c3ff0045036e5bf80db85a2036e02c83b481a3060c4a140cd96fe03362d88652818b049c062c125018b0f3406240cb8bf2032e6d58192818f0eb4063cb2d0ca5030e386881a814302845bf40b99f8202e61fd8fc2816724ac5ce40a7839a029e5c580a78482029e3fa80a7838a029e44480a7870a029e208888a807b2e0c01ec3ab007b2cb401ec03d172502862f980a19816186204bc80b0be5022e3d387ea81071edc041c207010736ac041cdc501070ef4041c64b0107392c041c3b901070d1c041c657010721ec041c5f901070e5c041c68101071d14041c36301073794041c6490107393c041c849010721f4041c75501073c2c041c32701073c94041cf3d01070e54041ce53010721b4041c87f0107121c041c02b01072334041c00b01073c3c041c87701073c9c041c0010107183c06d4017970e005e00b808389a62e7203fc85f115501965c180658e4a019639180658db2274a030c88d11490146028806187ba151201ec03d1705014600b8051973a01462698b86807b29a43cf403586ba00d627780358ab2140a019c9070067056c28e402f9152135a011cb93004717a4011c00100473c54011cf0b00470a04011cf23004723ec011cf410d99005e017801787ba005e0118017875a005e00b8033986a00ce5c98033806600d62488b8c806700cc01ac3dd0a8900ce3628033805e00ce00b8033804600ce58a8033986a00ce5c98033875a00ce1ee8033892200ce1b08033886200ce0198035911a00d65c48035889200d64378035894600d6323803596fe00d64d28035840200d65828035890200d65c3803589ba00d626f8035806a00f65c1803d970a00f6331803d8f3200f62fe803d881600f613f803d868200f64ad803d858600f6028803d856e00f60b3803d837a0c4a01ac481006b298401aca67006b133401ac4f5006b2e7c01ac96f006b0fc435d403395ae229200bcad7002f008c00bc02f002f0f7400bcb87002f00d400bc14d002f2e3400bc01700670344019c0c700670804019c6c300672e7c019cb6900672294019c27f00670d04019c647006721ac019c9bd0649005e1ee80178a8a005e0118017805e005e1ee80178402005e01e80178276005e01a801796fe005e4d880179726005e1b080179332005e4d28017829a005e75d8017971a005e68b8017970e005e26e801789be005e26980178f12005e8188017a086005e5c2801780c2005e5b4801796e6005e27f8017973e005e1f580179716005e1ff80178ab2005e29280178d2a005e27a80178266005e54380178a06005e001801788d6005e5c480179cba005e5c180179b76005e19f80178562005e15b80179002005e5be801782ee005e00b8033814200ce019806591ea019608d8065811601966a180659e8e103a030cb8500c300bc030c03500c3008c030c3dd00c30804030c03d00c32e1c030c4df00c3134c030c4dd00c30fcc030c14d00c32e34030c8a500c309fc030c61f00c30d04030c64700c32234030c86f00c3116c030c05100c32e0c030cb3d16a501461ee8064807b0f742a34035804600d61ee803587622dfa011cb870047008c01ac061006b2e0c01ac83516fd008e56b802387ba008e2a28023805e008e1ee8023806a008e5c68023829a008e03080239706008e03f802394ce008e53680239726008e5bf80238196008e37a8023886a008e09d80238c3a008e1e8802381fe008e24080238352008e5308023814e008e2248023812e008e5c28023970e008e26e8023899a008e05c80238412008e1118023973e008e56f802392de008e01e80238d8e008e3708023846a008e09780238d32008e2f380238ca6008e2f9802396fa008e31f802380ba008e06180238046014600b8051819a0c5a01ecb9f007b02cc01ecb7f007b04ec01ecb83007b2e2c01ec383007b215401ecc1f007b21e401ec53f007b04a401ec03d00a303c4028c90300a30d14028c11f00a301c4028c83d00a327f4028c9ff00a30fec028c4b700a302c4028c16500a30144041c05501072df4041c6d701071694041c609033501fe03f808387ba151203fc06100ff36ec03fcb8300ff029c03fc73d00ff0d2c03fc0cb00ff112403fc09700ff00bc03fc03500ff2e3403fc14d00ff3af403fcb8500ff0f7403fcb8700ff3f4c03fce4300ff00ac03fc3f300ff137403fc4df00ff134c03fc7e700ff40c403fc49500ff410c03fc45b00ff2e7c03fc4e300ff0ffc03fc06300ff14a403fc8a900ff396c03fcb8b00ff3a0c03fca8700ff215403fcc1f00ff233403fc2d300ff378c03fcd4300ff175403fc12900ff002c03fce5300ff21b403fc87f00ff121c03fcdef00ff192403fce4f00ff212403fc87d00ff1d5403fcf0f00ff21dc03fc0e900ff1b5c03fc25f00ff2df403fc08300ff23e403fcb9500ff3d1c03fc58b00ff03dc03fc20700ff36ac03fcdc500ff06e403fc5f900ff3c2c03fc28100ff3ca403fcf3f00ff122c03fc35f00ff1a0403fc39700ff) (ReplayFast.packedGroup 6 0x22e5c1808b95ae022e4be808b806a022e455808b973e022e437808b8a52022e275808b8cc618d202bcb9d00af2e1402bc05100af2dfc02bc02300af154c02bc85700af2e2402bc05701172e0c045c75b01172e7c045cb6f1589015e5c2805790ae015e5ce80578f1e015e01a8057973e015e275851e80470144011cb7f00470034011c02300af2e1402bc85700af011c02bc3dd0a89011e1f98047803a1962011cad70047060c011cb830047086c011c023008f0144023cb85008f215c01ac7e3080d008e5bf8023973e008e02b802395ae008e1ee80238a8e008e5c4802381b2008e5ce8023973e008e045802380a2008e5c2802390ae008e0c180239706008e1ee802396fe008e00680238a52008e29380238386008e5c58023839e008e1f98023803a008e0b680238f66008e01a8023829a008e45580239086008e17e8023904e008e01180478906011e1b0804789ea011e28180478402011e21c80478aa2011a011c14d00473aec011c05100472dfc011c18300472e14011c08b00472e7c011c3dd00470364011c52700470fcc011c52900472e2c011c01d00470034011c16d00471ecc011cdef00471ec4011ce4100472e74011cb8300472e4c011c9b10047008c066c35d019b140c066c551019b1564066c439008f03044bb4035830600d65c18035843600d61ee8035830600d65c18035811600d65cf8035839e00d60238035806a033606c80cd973a03365bf80cd8936033602880cd970a033642b80cd87e6033629480cd9716033600e80cd801a03360b680cd9bde03363d880cd9c82033675d80cd9156033642180cd85fa03364138022808f24ec023c483008f0d8427a40239e8e008e5ca8023973e008e29480239d06008e72e80238306008e6de80239706008e5c48023834e008e1a58023970a008e5c58023950e008e16980239ca6008e436802390fe008e6f180238c92008e72780239092008e43e80238666008e293802396fe008e07d8023a086008e271802381b2008e81880239152008e045802387d6008e1ff802380a2008e42b80239fa6008e00680239a2e008e5c980238316008e0de8023819a008e60980239b8a008e01180479b56011e6a18047808e074602181d18d5607464e88408839f0f742a2418b81b2062e5ce818b96fe062e5c9818b9362062e72e818b8306062e6de818b9706062e5c4818b834e062e1a5818b970a062e5cf818b8a52062e5c5818b950e062e6f1818b8c92062e727818b9092062e741818b85a6062e72a818b90da062e43f818b890e062e7a3818b972a062e293818b96fe062e07d818ba086062e271818b81b2062e818818b9152062e045818b87d6062e1ff818b80a2062e42b818b9fa6062e006818b9a2e062e5c9818b837a062e066818b9b8a062e011818b9b56062e6a1818b808e062e4c184b481b32e7c06ccb7f01b303640c5c057171103661ee80d9839e03665c280d980a203665bf80d98aa603665cf80d9804a036637280d996fa03660c180d99706036600680d989d6036633180d98a2a036602c80d99726036628c82d081172e14045c79701170144045c8570117022c06ccb6d01b3060c06ccb8301b3086c203408b96fe022e5cf808b80ae022e04580d996e603665cf80d980a203665c280d98f2e036642b80d9830603665c180d987ba03665bf80d9801a03662a380d9973a03665c480d989d6036620280d99726036629280d98a4e03660e180d9814203660c580d9899e036626880d981b216320c5cb9d03172e240c5c4eb0315022e028808b970a022e42b808b8f2e022e0c1808b9706022e10d840680af0f7402bc05100af003402bc05701171514045cb8b01170fcc045c01d0117212c0454193832622f20e7c4cf0a89070e32387da837f345c0dfcb7f037f1eec0dfc657037f39740dfc347037f1d0c0dfc1bf0b3506f674181bd805606f65c581bd950e06f602081bd9ca606f644081bd801606f643e81bd8eaa06f678781bd90ee06f65c981bd8bd206f600081bd9e2a06f637381bd837206f61e281bd8bf206f62c581bd9e1606f622681bd9e4606f64688468832719a40c9c8b71fad03ee68b80fb96fe03ee3db80fb81f6064e1cd81938a5a10320c5c75b031714740c5c47903170eb40c5c3a7031703842c6402387d6008e74180239716008e54380238082008e729802390da008e43f8023890e008e01580239102008e00580238696008e6f180238c92008e72780239092008e43e80238eaa008e787802390ee008e5cf802387fe008e7a38023972a008e7e980239a2e008e5bf80238046062e0e1818b8bf2062e300818b8406062e0dc818b860e062e6e2818b8776087a0c3c5a5030f16d40c3cb7d030f2e4c0c3c05d06a5060e1ee818380a2060e5bf8183801a060e5c28183825e15120bec04102fb164c0bec8cd02fb002c0bece5302fb21b40bec87f02fb121c0bec8d502fb1edc0bec20702fb09f40becde302fb19240bece4f02fb21240bec87d02fb1d540becf0f02fb3c9c0bec00102fb36ac0becf4702fb2e540becd1702fb2dfc0becf0902fb3c8c0becf4102fb122c0bec73502fb19a40becf1f02fb3f5c0becf0502fb22dc0bec5f902fb00c40bec87b02fb3cec0bec7bb02fb23d40bece4b02fb10240bec64b02fb044c0b8cddf02e3003c6e3412f87e604be00e812e81d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65611a81958466065611581958d2a065615781958aee06565c481958c72065627b819588b606563238195856e065640f81958012065638881958e1e06563868195860e2e1203ccb9500f3005c03ccad700f30e4403cc19100f301e40cac263032b2e740cac565032b13740cac3dd032b2e040cac84f032b024c0cac3d5032b0f2c0cacb69032b0e9c0cac195047308e41c6c2af071b0e345bf4195832206564be81958742065631c81958f42065644c81958e8e065622d8195970a06564af8194874f0f741d3cb81074f178c5c243a191560e864be83a190be0e865c483a18c721d1a03cc3dd00f32e0403cc84f00f30fa403cc0cf00f31a7c03c4093973a024e1ee80938796024e1f4809396d2024e5cf80938a52024e5c5809381260e861d083a794f60e9e5bf838c8743033c1d0cb810743213c1d0cb7d0743176c34f4093973a024e5b48093973e024e2a180938722024e2b280938882024e04983a183220e861ee83a197020e8629483a197160e8642783a18a4a0e861d083a7856e0e9e18e83a3901e00ea1d0c3dd07432e041d0c84f0743063c1d0cb8507430ba45be4391970a0e462c28b7e870f20ac4554327973a0c9e193838793320e1e57187e6802f2e7400bcb69002f2e7c00bc025002f2e5400bc4ff002f216400bc545002f2e2c00bc01d002f005c1c3c4df070f13741c3438d97020e36186838d864e0e362f18b84864f2e04193c84f064d0e1e5bf838797020e1e4278387970a0e1e3c7838785d20e1e2f1838796fa0e1e1c08387863a0e1e15b838787060e1e186832687070abc1c1ca7b06ed0e064af8381970a0e06225837980760de611f84d886ef08e450741458d0205161d781448683137c1a0c3d508b10c9e1a0832797020c9e4278327864e0b2214cc9ab0533269414ccfd305330a641a4436f80460dbe1c68b8086db181c541436b8b6a227a0b3c16706a10d9e1b08367802a0d961728365874a0e1a1abc44f0a890d3e34a834f8a76132a0e7c18b039d0d365c0834d9a520d36693834d93920d3630b82508693141c084434596fe0d165ce834593620d165c1834594da0d162da83458e4a0d165ce834594da0d162be87aa8683185c16443278c0e0c3e1878b80864b008c192cb81064b1e3c1c4431f85fa0c7e15f8b8482130e6c084c20702130d8c084cde302131924084ce4f02132124084c87d02131d54084cdab02133714084cddf0213192c084ce4b02131eec084c87b021317e4084cf0b02130104084ce53021321b4084c87f0213121c084c02b02132204084c00b02133c3c084c8770213060c084c00102131444084c82502132a7408440a18fea0282187c7df13d90bf65c282fd85fa0c3e5bf830f80460c3e5c0830f89a60c3e19c830f963a1512184c9c91a4d0c1e36c86be85fb0bf45c241f9970207e65bf81f996fa07e630981f98d3e07e60fc862c85fb0bf4183cb83060f0644183cb7f060f1e3c183c457060f0bf4183cb83060f008c183cb81060f0644183c307061316cc184cb95061300f4184cb7f0613134c184c187061320ec483430796fe0c1e17e830797060c1e3c7830783220c1e22b830785d20c1e5be8307831e0c1e0bb830789a60c1e1838309965a0c262da830997260c261b0830986a20c26266830982c60c2615b83098352152a183c2fd060f2e0c183c78f060f0644183c72b060f008c183cb81060f1c8c183c249060f178c183cb95060f134c583424984ee09263b782498ef2092659f824984922072174cb7f05d3008c174cb8105d32624174c5d905d3184c174c5a505d3179c174c62d05d31864174c1f305d10bf60bf82fd96fa0bf65bf82fd80460bf65c282fd93120bf61f4832c83f318640fcc65303f307e4174c20b12f10b4601882d18f4a0b4607282d18f0e0b467e982d184420b464e3867885872eec22042bf90b60afe42b827f80a22e0213dcb8504f71dbc13dc5e304f70d745ca425f8aa2133212ac19104ab033c50e42538dae094e59e825381922df2113cb89044f2dfc113cb9f044f25f4113c1ef044f098c113c283044f033c02f421f937e2e2a0bdc17b0d3904f62fb813d827a10e2100cf3b040300c4100c3e304033cdc100c9bb0cf507be1168a4a83d72e040f5c5db130d07865c081e183d607860f781e18c0e24520d7c705035f0d940d7cb89035f069c5c1419d833a06be0d78b8283a317640e8c6130c59073e0f389e683171d0451c41839e1e12c2077cb8b01df0a9c077c66d01dd04be29d83a281f70f2c2c140f3970603ce36580f38db21c02078c023171901865cf80618c8e018603080f1899e03c206cc5250a9903362d280cd80ba2df202bc3f300af00740b64023819a008e5c180238436008e02880238046015e02b80d996ea03665c280d990ae036656b8406819b0144066cb7f019b0034066cb85019b04bc26a405780ae033606680d984362e0a066c051019b2dfc066c00d019b28ac066c12f1709022e11c80f280c3133c030c01d00c30fcc030c52500c314a4030c66300c32e2c030c37700c3212c3f540578d8a015e011805780ae01860458061973e01865b7806195ae0182045c0510117015c045c52901172e2c045c84b01172b5c03f4057973a015e5bf805780a2015e00680579712015e5c2805790ae015e02b808b87e6022e00e808b899e022e097808b82da) (ReplayFast.packedGroup 6 0x10e5c3804386e2010e32c804382da010e2f880439b7a010e0e480438da2010e0e280438696010e0cc8043899e010e26d804382b2010e8188043820e010e10d80439152010e1f58043840e010e75d80439156010e6f780439b56010e0e680438cd6010e6e280439ca6010e6f2804390da010e32480438782010e72780438016010e4248043877e010e24380438086029e0de80a7906e029e41380a790fa029e5c580a7814e05f63aa817d848205f60c4817d9e1e05f61c2817d90ee05f63e2817d82fa075e25f81d78fae075e56681d7842a075e33f81d783ae07be27d863a83af2e7c0ebc32712ed06f631681bd8ba60dfa0becdef02fb07140becb9f02fb3a140bec0a702fb21f40bec1d702fb1d540becdd702fb060c0becddf02fb032c0bec64b02fb392c0bec7bb02fb21ec0bec5f902fb3c2c0bec32b02fb0f6c0bec77302fb0f141bf4043838a010e3688043973e010e1ff80439a82010e5c0804396fe010e1b0804386ba010e5c980439e2a010e5ca80439e8e010e021817d8ba605f62f1817d878a05f60de817d906e05f6413817d869a05f6467817d814e05f60be81ef83ae375a0ccc19903df2e7c0f7c66303df14ec0f7c00903df05240f7c50303df11340f7c45b03df14340f7c36103df09cc3f3419f95ae067e15f819f9712067e0e1819f80b6067e17e819f89ba067e012819f8cc6067e0e4819f802e067e390819f86ba067e3f3819f8a06067e22d8a7c82df2da40b7cb9f02df2dfc0b7c02302df2e040b7cad702df0afc0b7c0cf02df18540b7cb8702df098c0b7c12f02df2e240b7c19502df070c0b7c16f033f08bc0cfc4dd033f137c1a7412f804604be5c0812f96fe04be30a812f970e04be067812f84c604be11b812f8c0e04be30b812f96d204be5cf812f857e04be1e6812f89ba04be26f812f83de04be097819f9132067e430819f83da067e002819f821a067e5c5819f8fbe067e29a819f833e0f4610983d18d460f462278546821b2e7c086c2b3021904be5cf812f95ae04be15f812f915604be03f812f826604be323812f971604be119812f846a04ba1e6c023079b2e041e6c33916fd0b4e5bf82d380460b4e5c082d387e60b4e16983cd96160f360ca83cd86720f361f983cd80460f3615f83cd8be60f362bf83cd86ae07ea169c2bf158903b60768b94856b1a0415ac2b505a719cc742427394ae2e4a128c55504a30db4128426b87e609ae26984b282df05bc135c22d04c5032e78a80cb8056032e46680cb8016032e1b180cb85a6032e72980cb90da032e43f80cb890e032e46a80cb9bc6032e32480cb9c9e032e42480cb90fa032e3aa80cb8306032e00080cb858e032e0d780cb819601e20f7cb9f03df09ac0f7c27303dd0f1e4d8894a878b2e041e2c5e3164106565b48194877b10c41dec433077b16041dec585077b0f541dec3f507050c261848d28877717241ddcaa70af50ed61f4854487671cf41d9cdbb02110e9e5ae8b9c8743390c1d0c01d1c810e4669483919366349a1c6cf0d071b3c141c6cf2708a10b7e3a282df9e7a0b42142cf25050b3c8c142cb091e09097e5cf825f89ae097e506825f9152097e4e2892283f30ffc0fcc507173d06de8098536832b03445cf415b879e153a06dcaff1715036622d843c81a3034406cc21b01e103465bf80d1971203465ee80d182b603464e680d196e603465c080d1836e03465b480d181b203460ca80d183f203465c380d18c2a03465c280d18bc603462ec80d1889e03465ca80d196fa03463eb80d181a2036e5c980db81b6097e2dd825f8cc614220fccb8503f306540fccb8103f306dc0fcc5e303f3113c0fccb9503f307e42a641b7836e15120fcc9cd03f32e240fccbdd03f3056c0fcc52903f32e2c0fcc84f03f32dcc0fccb7503f30d740fcc97d03f313340fcc55103f3130c0fcca7d03f30eb40fcc0d103f30b7c0fccb7d03f3158c5c941b7939a06de5c081b78a9606de29481b7971606de42781b7836e07e61f481f983f2097e5ad8b7e83f32e040fcc84f03f315940fcc0cf0d3d036606c81f98a4a07e624b81f98b4607e620a8502836f2dfc0cac9cd032b2e240cacbdd032b056c0cacb73032b07e40cac191032b2e240cacbdd032b056c0cac9cd032b2dcc0cacb87032b10fc0cacb81032b18540cac7cb032b2b5c0cac21b032b06dc0cac97d032b22ac0cacb85032b0a140cac19504bf161412fcb9504bf153412fc35d04bd07e65c081f9832207e60bf81f9830207e60b781f996fa07e65c281f98a7607e62ec81f9857e07e60fc838d8b4e0e365c9838d86c21332193c3ef0ae508e65c08239856208e64e78914832b2e040cac75f032b2c740cac5d3032b209c0cac8030a99056e3ad8b9c812708dc1304079972601e678a807991a22ba200bcb95002f005c03ccad700f301e4049cb9d0127024c0adc3dd02b7152c0adc4dd02b70fcc0adcb8502b70afc0adc44f02b703ac0adc80f02b7073c0adc15b032b0e040caca59032b0c9c5bf415b973a056e2a5815b89ba056e1ea815b8796056e5b4815b973e056e5c5815b82b603ba03ccb9d00f3005c03ccb6900f32e5403cc39100f32b5c03cc09300f301e40cac19504732e1411cc0cf04730f7411ccb8104730afc58e4195971606560c8819587aa06561e58195973e06562b2819584c6065626e8195846e)) (q (ReplayFast.packedGroup 6 0x1ee146807b951e01ee162807b890201ee38e807b94da01ee5c9807b86b601ee266807b871201ee03d8139827209ae1cf826b85fa09ae53d826b8e8e2b0203dcb8700f70eb403dc26b00f70fcc03dc1ef00f70b1403dc71d00f7137403dc64100f70eb403dcb8700f713c403dc65500f7263c03dc25500f7202c03dc99700f71a6c03d438997260e261ad8389973a0e265c38389858a0e26240838989ba0e261f9838991b60e265bf838986a20e2634583898c360e260b183898c820e2632a838984d60e264c78389856e0e264058996858b0fcc162c2c50a350dbe1f9836f973a0dbe52c836f858a09d203ac5ff00eb2e1403ac38700eb0e1403ac2d700eb0b6c03a42c587060b1630d88da80eb014403acb8100eb2e1c03aca9500eb2e5403aca8d00eb2e7403acb7300eb1d9c03ac19100eb2dfc03ac1ab00eb17ac03ac2c500eb159403ac26300eb096403ac4df00eb16a403ac92100eb1a6c03aca6500eb294c03acb8300eb2e7c03acb9300eb11ec03ac5ad00eb0dbc03acb7d00eb131403ac2e100eb01d41c4c2af071304141ac42c5973a0b165b982c580a20b165c082c58bd60b165c382c5819e0b1634f82c587d20b1609182c58a8e0b162a282c588060b1644682c589460b1626f82c5849e0b121c3c5ff070f2e1c18f4385857e2e121c1c3ad14650dfe289849483330fcc0cc434d80a20d361a6837f801a2dfa1a6c051069b2e2c1a6c34d06ff21445c2434d869a0dfe028837f808e13521bac00d0fe10d3e0068626869b0d340f140c3818618621a6cb83069b086c078423f801a2dfa02bc00d00ad06766d0819d833a368a0d7c23f035f091c0d742859e160a121a0cad707110ba615f82e8838b07a40e241d983b22e7a193c6e916fd0c965338a1e860f2aa41dd42fd87062e1a169c307170503160628b8084fb0c9c5cf407f80fe2e3211ec475173906b611e81ac84e72b5c1fb4241892203c2106c325171908061f981d283df0eb428741e3922601420e2c1ed0389075e1b181d78efe09f20e6c10f171507265c181c98e46072636d865c838b14b40e2c3911701003630a800d801a2e020e1c60d0759067e3fd861882e321240b8c86902e339740b8ce4b02e31cf40b8c1710c95012602080498b2601261918049834a01266f180498c92012672a80499102012600580499b8a01266ef80498c960126728804990e6012643f8049890e012646a804983120126725804990f6012643480498bf2012643e80498eaa01267858049841a012614280498092067e37e838c833300743f44195973a065656f83a683130c8c0c4c37501d105f672e817d9cb605f6410834282df2dfc0b7c4e502df1ef40b7c99306d905b61eb872482b33cec0acc04102b3394c0acc34b02b3378c0acc64902b3393c0acc87302b321fc0acc48702b321240acc87d02b31d540acc18302b33d040acc48b02b3164c0acc88102b3002c0accf0f02b321dc0acc00102b308040acc2d102b302ec0acca9d030904ce5be81338dc604ce4608586820f28344d340d18982061a050cb7f01432e0c050c9b1014329b4050c5b501431f9c050c6770ca902263d2808987be02261ce808880df0534037c5e7170101860f4806183c601865bf806186da194a02dc06f1341010e13180438aca010e119804389ba14ea01ac0a7006b010c01acb9d006b016c01ac0d1006b0fcc01ac16d006b2e1c01acad7006b0afc01ac21b006b00d4030c8ab00c30284030c5f300c31fd4030c061171102865bf80a1857e028656b80a1804602865c080a18436028601a80a1973e028645580a18c8e028606880a1808602865ce80a189a2028605380a187e6028621080a196fa02865c380a188fe028602d80a182da02861d680a18142041e2fa8107972a041e5c481078ba6041e2f1810780fe041e3d68107911a041e41781079716041e18681078c7617da050c5f5014325fc050c0a11711034610d80d1804603465c080d1857e034602180d180b6034658e80d195ae034628280d1806a034645580d1973e03460688107911a1532053c043014f2e7418f405b973a016e5bf805b8046016e5c0805b8c2a016e309805b970e016e5be805b89a6016e0bf83388087008c021cb8100872dfc021c04300b7016c053c615014f184c053c839170d016e15f805b958a016e021805b96fe016e15f805b8322016e02d80a78cb2029e0bf80a796fa029e01180a79702029e2ec80a795ae029e4c480a787d2029e3bc80a78c5a029e27f80a79716029e10d838680b70fcc02dc02300b70afc02dc12300b71a7c1ab4043857e010e562804385a6010e5bf80438046010e5c08043857e010e5ba804396d2010e5cf804382de010e58e80438086016e1d6805b9332016e4d2805b9362016e1e3805b8872016e5c9805b8906016e4c0805b8d3e016e4b9805b8c5a016e417805b842a016e5c5805b8fd6016e158805b8682016e00186948087008c021cb8100870afc021c16f00872c74021cb6900872e7c021c04300b7151c02dcad700b7086c099404396fe010e01180439702010e0b780438ca6010e02d80438be6010e15f804396ea010e58e804396d2010e5cf804387fe010e2718043a086010e7e9804396e6010e16980439a82010e68b804395ae010e5c480439cba010e0ca8043834e010e0e180438742010e0158043833e) (q (ReplayFast.packedGroup 6 0x38e24080e394b2038e53680e39432038e1d180e38e76038e5c980e396fa038e07180f996fe03e607780f981f21902066c017160d00f610d803d80ea00f656b803d819a00f65ce803d807a03fe5c980ff8d1e2dfa01ecad7007b0b6c01ec2d7007b01d401ec21b007b033401ec2bf007b00f407fcb9501ff037c07fc0ff16fd03be0778b8a81ff2e5407fcb9d01ff0fcc07fcb8301ff0afc07fc07b01ff137407fc4df01ff007407fc01701ff014407fcb8101ff178c07fc76f01ff190407fca9701ff073c07fc09701ff296407fc38101ff2e2c07fc0f901df2e7c077c52901df13f4077c2a301df04dc07740f9971603e65c080f992ce03e634d80f984a20aa204bc729012f2d0430f403d85b600f616b803d80ea00f610d803d807a025e0668097973a025e1f980979706025e15f809786b6025e04b80f991b603e61ec80f9873e03e61d680f9818203e62a380f9927603e65bf80f985d203e622480f98c3a03e609d80f980f603e65be80f989ba03e600e80f985fa03e607c80ff856e03fe0d480ff804a29ca07cc46b01f3133407cc99101f305ac07cc16501f32e2407cc22f06e5025e16d809780ea025e0668097973a025e04b80f983562dfa04bcad7012f0b6c04bc2d7012f01d404bc21b012f00f404bc0cd012f2e7404bcb75012f0fcc04bc2bf012f183404bc5cd012f12cc04bc46d012f025c07cc0ff01f300ec07ccb8b01f30f6407cc54701f313f407cc44901f32e7c07ccadd01f304bc07ccb8101f323e407cc9df01f3175407cc05101f32df407cc0f90273270c09cc01d0273011c09cc6290273184409cc1b10273242409cc9190273119c47b412f857e04be2f1812f93ae04be320812f8ede04be5a6812f9222288a04bc3f3012f2e7404bcb75012f12cc04bc2bf012f033c04bc0fd012f196404bc24f012f190404bc12f012f151c04bc3cf012f025c5a7412f894604be4468b4e81ff2e7407fcb7501ff0afc07fc64101ff0f6407fc35b01ff2e7407fc92101ff133407fc3f301ff12cc07fc45b01ff173407fc60d01ff2e0c07fc2bf01ff151c07fc9c101ff06a407fc88d01ff1de407fcb3f01ff263407fcb8901ff20b407fc46101ff2e2c07fc1a101ff0c1407fc4fd01ff1fb407fcb9f01ff137407fc489126503361f980cd857e033626980cd80f62dfa01ec2bf007b01d401ec0cd007b0fcc01ec03d01ff134c07fc07b16fd00f6066803d87e600f601e80ff952a03fe5ca80ff843603fe5c180ff85b603fe5ce80ff96e603fe53380ff8c1a03fe0d58b7e819b2c4c01ec075007b0afc01ec21b007b2e0c01ec2db007b2b5c01ec03d019b2dcc066ca67019b04bc066c0cd01ff0fcc07fc38301ff183407fc0ff0273007409cc05102732e0409cc76f027309ec09cc61b08a5033603a80cd8a8a0332097c31f025f01d4097c2bf025f04e4097c12f170d04e61f9813989a603fa097c357025f0afc2fd403d80ea00f615f803d843600f65ce803d807a04be097813981fe04e61f981398992241a097c31f173903fe03d8b7e819b0afc066c3d9019b113c2f7407b970e01ee006865880eb01d403dc38700f72e1403dc38500f70b5c03dc2db00f72b5c03dc21b00f717fc03dcb8300f72e1c03dc05100f701ec066c4df019b1374066c0cd01ff150c07fc3e901ff2e0407fcb8501ff1b6407fc44f01ff2c7407fc3d901ff0f2c07fc77301ff1a8c07fc25501ff005c07fc1cf01ff190407fc69b01ff20ac07740cd8bfe03365c380cd85b603361c280cd970a03361c380cd843603365c180cd80a2033603d80cd89ba033626f80cd87e603365c080cd973a03360c880cd85ae03365bf80cd8762033606680ff819e03fe30b80ff84aa03fe07f812f96ea04be345812f84b204be320812f896604be38e812f8d3604be32a812f9016089a07fc5ff01ff2e1c07fc2db01ff2e1407fc38701ff086c07fcb8301ff0e1407fc05101ff01ec07fcb9d01ff2dfc07fc3b101ff033407fc25501ff2e0407fc61701ff033c07fc4dd01ff137c07fc3f301ff064407fc2d701ff03fc097c017025f0964097c641025f12cc097c71d025f1a6c097c45b025f1954097c80b044d03fe06780ff970e03fe1ae80ff8a8e03fe07f812f886a04be09d812f855e04be3a3812f846a04be5c4812f971604be0978272819b2dfc066c4df019b0fcc066c6d7019b2df4066cb9d019b0644066c5bb019b194c066cb93019b1c74066c0cd0273146c09cc49502732dd409cc01702732e7c09cc93b02731ac409cc69702732c7c129407b970201ee36d807b963a151203ac38700eb2e1403ac38500eb0b5c03ac2db00eb1d9c03ac07500f7086c03dc5ff00f72e0c03dcb8700f7014403dc07b02731b6c09cc6670a8901ee5c1807b8dae01ee5be807b8d9601ee5c3807b84d201ee5ce807b87e601ee26e807b80f604e65ca8139951e04e6225813988c204e618e8139802e04e6176813984ea04e61c181398c3e04e65cf81398c3604e622d8139829204e65bf8139856e04e61e383bc80f72e1c03dc4df00f71d4c03dcb9d00f701ec09cc89902732dd409ccb6902732e7c09cc35d02730f6409cc5ad027313f409cc547027303fc09cc2af0273112409cc96304a501ee5c3807b89ba01ee26f807b8dae01ee5be807b8d9601ee134807b973a01ee0c8807b86de01ee163807b8012) (ReplayFast.packedGroup 6 0xafe01182bf90ba188a14ec0f30e4507265c381c98322072636d81c984c2072633081c9846e07265c481c98186072632781c88403150c100422f845e1102149c2fd056d0a2e5c4828b812a281213fc2bf1709082e5c2820b857e082a042c08506f5082e56b820b807a14120f9c02303e718640f9c20b03e727d40f9c1f30d3d071e1ea81c789be15120e0c1c7038307044974241829a09065bf82419356179a0f1c5290a95035606a8b9e833f22c40cfca9111d906660118d40829b008c5c040af869602be33580af9bc602be32480af9caa02be72880af90e602be43f80af890e02be2c980af910202be00580af91a602be72580af90d202be0df80ae81e303c445e403b970a00ee0a1803a81ef1ce413f4047972a011e4a080478bae1ada011c023008f2e0c023c04707b9008e01189cc81e3299c8094051973e01465b38492808f2dfc023cb85008f011c028c0f100a32e74028c1e300a3008c028c14d00a31e0c028c05101ef178407bc24101ef022c07bcb8b01ef0ab407bcb8901ef151407bc3f301ef007407bc37101ef003407bc19901ef134407bc19f01ef169407bc5b501ef2df407b424180a209061528544829b03c40a6419b903e066e17c819b84f21cb2062cb85018b0afc3bd404b8082012e2c9804b8f6e012e103804b86c6012e6f1804b8c92012e72a804b9102012e005804b8226012e191804b9b8a012e6ef804b8c96012e728804b90e6012e43f804b890e012e46a804b826e012e0c4804b82e2012e008804b90f6012e43e804b809603162fc80c58eaa031637e846e80af04542b740478046011e5c68047829a011e02380579716015e0fb8057971a015e04580578436015e56b8057970a015e5c4805783c6015e2a38057808e015e5c580578a52015e5cf80578892015e02880578a02015e2a28057857a015e14980578856015e16b805794da015e23080579726015e02b80c596ce031639880c58516031614e80c5929a03163ba80c590ba249a02bc05100af007402bc24100af0e7c02bc3ad00af2dfc02bc00d00af015c062c371018b03140cdcb7d033716940cd42d780a20b5e53882d7858a0b5e48682d797260b5e12082d797120b5e56f82d796ce0b5e59482d7944e2dfa162c3ad06fd0b060a18b84808f0144023c545008f2dfc023c00d008f078c02342b5970a0ad60a182b58da21efa152c00d054b17fc023c047054b30940cc42a391ea0d520acc28502b30d2c0acc39b02b3081c0accdab02b337140accde502b30e540acce5302b300ac0acc86d02b30f040acc00b02b323540acc28102b326ec0acc01902b303fc0acc74502b103de5c980f788fa03de1d580f786c203de07b835084ff1adc13fc12506d109ee5c3827b82860d3a13ac2a509ad03de5c080f787ba03de0a680f7964e03de08c80f684e70bfc0a540d581aa10f2135cad704d717fc135c21b0ae9097600685ce833f067c39542598c9237ba128c6310839042e23f810b88fa042e5c1810b82162e4a0adc53102b5092611b883e84872e1c121c66104872eec08741d183a22e02113c3411719080620b843c839b0ecc5c141b19b8a06c66e381b19b7a06c639e800e82172dfc085c00d021506ae09881ab84ba14820d4cb81035321741e24145801a05120d2cb83034b16ec0d2c6db0d1d051602881459702051606781458c2627ba02dc66d00b7016c0a2c045028b01c4555414390a2050e42a827e82832b5c0a0c21b02830e045c1413b973e04ee0a9813b828604ee159813b8a521e8209cc49d046104de02081378f6e04de1038137822604de1918137834a04de6f181378c9204de72a8137860604de6e381379bbe04de32581379ca204de439813790fe04de24381378b2604de4408137801604de2cd8137868e04de726813790d204de43e81378eaa04de787813790ee04de0c18137831204de0a28135860604d62cd8135868e04d61cb8135871e04d639e8e5c825f0ffc097cfd3066d02ce5ce80b396ca02ca07fc34301ff003c07fc59b01ff0d1c07fc397056903e616080f9828e022a06ac66d0d29025e5c180978b6a1e12045c03d05b901361f48b18807b2e1401ec03d009b0134045cb8701172dfc03ac5850a89013604b804d80ea013656b804d8402013606a804d807a01361da804d96fe013610d804d9706013615f804d8a8a01362a5804d826a0136026808b9132022e5ba808b96de022e066808b973e022e22b808b84ae022e292808b87c2022e483808b9542022e28f808b869a022e05e808b855e022e22d808b9312022e5be808b94f6022e04580f9848603e600380f9831e03e62328564809b01d4026cad7009b00f4026cb7f009b025c026c2d7009b0b6c026c3570099035604b80d5807a035610d80d580ea035616b80d585b6035656b80d596fe03565c180d5863e03565ce80d5819a035634780d59726035602680d5811a035622780d58fae0352026c123009b0afc026c76f009b1de4026c04d01f3151407cc54b01f32e0407ccacd01f3050407ccb1d01f31a8c07cc64101f32e2407cc0cf01f320ac0e64097812e0c7a071c72301c70924395409780ea025e15f809785b6025e10d80979706025e01e8097819a025e5ce809785ae025e56b8097960e025e26a80978a8a025e5ca809787aa025e4078097889e025e06f8097967e025e04b80e3905a)))) (q (q (ReplayFast.packedGroup 6 0x2b5c03ccdef00f309fc03cc0b700f3137c03cc0d300f30bac03cc36700f32e4c03ccb7f00f3345c03cc1bb00f31e3403cc79100f316d403cc07f00f325f403cce4300f3098c03cc26900f31b2c03cc72700f32e2403cce5d00f301e4042c0cb010b3684042ca8f010b0294042c26d010b06cc042c637010b068c042c0850add03365c280cd9706033606280cd863e033600b80cd87b203365ce80cd96d203365cf80cd812e03362a380cd85d2033668b80cd96fe03362a880cd8ab6033627f80cd9716033654380cd8806033629380cd9d0603361ff80cda086033681880cd957a03361f580cd807a033675d80cd9fa603366dd80cd9bde03360e380cd819a04e63c48139874204e626e8139953e04da085c3f305890316062810b96ea05f2062cb83018b2e14062cad7018b09fc062cb9d018b0c7c062cb87018b1b54062cb7f018b042c062c20b018b0034062c25d018b2dbc062c197018b1d7c062cb95018b00f4062c8ab018b04e4062c4a9018b1fd40624139973a04e60858139973e04e65c4813989d6147a062c5f3018b0eb406b40978272025e04b80c5970a031601a80c597060316062826f874e09be5ca826f87e62c1a053c44f07b5025e04b80a7970a029e053826f970609be1b88b7e814f00d45c24097970a025e04b80a7814e2e0a04bcb85012f029c04bcb85012f04e404bc0c5012f0e9c04bcad7012f09fc04bc6d5012f1ddc04bc08d012f0c7c04bcb9d012f0fdc04bcb7d012f09bc04bc2b5012f1cfc04bc461012f113c04bcad7012f03b404bcb93012f025c5bf426f863e09be5ce826f971609be227826f89fe082a09ccb8502732e1c09cc31f02732e7409cc20b0273029c09ccb830273005c09cc3d9027313fc09ccb8b02732e1c09cc31f0273082c09ccb850273029c09ccb830273005c09cc26f02730fcc58340799d0601e672180799bde01e65c28079950e01e602080799ca601e620180798f6e01e6103807986c601e66f180798c9201e6727807990e601e643f8079890e01e6424807990fa01e63aa8079830601e60158079910201e600580799e1e01e643b8079800201e65be807987fe01e67e98079970e01e66d580799b8a01e60dc80798bf201e67858079904a01e63408079872e01e61a380798b3601e60078079822601e616680798f1201e625a8079803201e60698079869a01e61b3807984c601e603c813884df2e14137cb8704df0c7c137cb9d04df082c137cb6904df2e7c137cb7504df2b5c137c27f04df005c137c3dd04df0f64137c35d04df2df4137c54704df1124137c52704df1494137c03504df11bc137c77304df1dbc137c73f04df0644137c44b04df0c74137c47504df0adc137c26f08f3098c23cc6ad08f3032423cc0d308f300545c9426f863e09be5ce826f846e09be116826e88eb1374583446f96fe11be5c3846f863e11be5ce846f95ae11be13f846f87b611be5c9846f868a11be356846f8b7611be3c8846f8f1a11be5c4846f86f611be131846f8ea208c2137cb8904df22340cc423f8a4a151a110c23f018d076e24281db88c6076e13781db8a66076e0ed88f281cb044c072c00f01cb166c072c34701cb0e5c072c00101cb1a04072c74501cb2094072cf3d01cb0394110c9bb044300640c2409f9e6e027e3c3809f8442027e7eb809f8ada027e45e809f9152027e26b809f813e11be1ff848e880f0e9c1bc43cd8b560f320bec27f02fb2b5c0bec03d080d03a66dd80e9970603a63dd80e982fa03a2234c7dd08d32e14234c7e508d30fcc234c04d0a89119e026854488cb01342a2445f94b2117e10d8b82824f14bc093c127056d11663ac845982460bb2113c38f16f906660d6844a82b30fcc0acc7d102b3024c0acc237058502be0cc80ae80970664025414d829a05660cc815881ff066407fc0ff02990736113814c826f066409b4135833204d20d8c14d036306640e641a9833206c2011c0230351074601181d0831306640c4406180c205320b7c16f02990c26184814c826704cc0a641bd804606f20b8c19902e101260cc804888a726cc0a6436d86da0532228c7950299078601181e083d7008c0f54349829a0d260cc8348861f008c187421f843e053211cc02304710a660a6829983320a62084c14d0213066408440db81b605321c8c391029903a60cc80e8837f06640df40838332020a007c199001d0c8e0cc8322840f066410340138332004a226c1990a7908660cc8218887f1a1c0a64339867205320cbc023032d07ee01181fa8593008c16444358b0e0532219c0230dd910ae01189f48843293c0a6441d9452053220aca9d02991046474814c881f008c48a440d8bce0532205c5e702991016011872e880719cc0a643fb939205321fbca1502990fbe01185ca87c3008c4c44185833206121dcc19907710dc61b8814c87bb1ffc0a643db8fae05321ebc7bd02990f463ef814c879b170c0a643c5804616521dec9db02990eee01186a4876b19940a641df83be05321d9c0230d410e9e2f1814c8747273c0a6438f8bb205321c4c61702990e1e607814c870b181c0a643838c2605321bfc85d02990dee341814c86df19d40a643698cde05321a6c67102990d06342814c866f008c316430380461a8a176c0230d3d0b6e01186a68113122c04442d796fe0b5e36086188127024c5c342bf829a) (q (ReplayFast.packedGroup 6 0x40c4093c867024f134c093c523024f1fdc093c4e709ad0146023805194c201460cb805184fe01460a18051971601461bf8051970e01465bf8051971a014672180519d0a014675e805184ee01464bd805189fa01466f78051838e014626b8051973e01465338051831a014638b80518106014668b805194da01465c9805186c201468218051a026014653080518e320146240805183f201460288127875a049e4d581279636049e58a81278872049e818812787e2049e09388a8831b13742a241279356049e7e98127973e049e6dd8127941a049e03a8127917a049e093818d9712059e72e8298824f118c093c743024f06c4093c3d3052d0146041805183f2014626b8051973e014668b8051972601461b08051a086014632a80518ca601460378051831a01460298051819e01465be805188e601465068051824e014681880519152014645e8051829a01462318051900a014602881678e86059e7e981b0829b2e240a6c9d3029b08ac0a6c2ad093101d639e8074824f2e4c093c3ab024f134c093c5c5024f148c093c167024d020e4d28060808f1c3c023c715008f2984023ca6d008f2e4c023c197008f09fc023c387008f050c023cb8b008f0dfc023cb87008f2dfc023c361008f1c5c023c1f7008f2e24023c463008f011c041c3b101071954041c80501072044041c083029b2e7c0a6c14d03371dd40cdc52b0337071c0cdc1b503370cb40cdc48d033724ec0cdc06107e105365cf814d9712053632a814d902205363fd814d900a0536231814d84f2053614f814d83360536481814d96ce0536218814d927605361d2814d80c20fc2041c4fd1715011e38780478e2a011e530804794da011e5c9804784fe011e1c380478286011e5c5804786fe011e5c3804796fe011e5c6804783ee011e5c480478e86011e23180479cb6011e68b804786c2011e72180479d0a011e75e8047a086011e13b80478e2e011e1f4804787b2011e5ca80478452011e3ba80478e76011e1508047853e011e35b8047808e020e57a8083846a020e36f808389e2020e50580838682020e47b80b6808f0fa4023c3d9008f2e54023c229008f2984023c463008f1c54023c70f008f1dd4023c2a1008f23cc023c279008f402c023c29f008f09dc023c45d008f162c023cf47008f0f54023c6fb008f1cf4023cdef008f299c023d013008f25ec023ca6d008f2e4c023c719008f36ec023cb9f008f135c023c04701073f4c041c14d010722f4041c8a9010740c4041c3ab0107020c0454047973e011e56f804796ce011e02381b383b21ae20a6c39b029b081c0a6cdab029b37140a6cddf029b192c0a6ce4b029b1eec0a6c87b029b17e40a6c34b029b378c0a6c649029b393c0a6c849029b21f40a6c755029b01040a6ce53029b21b40a6c87f029b121c0a6cf17029b05340d9c8bf0691020e5cf808395be020e26b808394c2020e23180838e2a020e387808387b2020e5ca80838452020e3ba8083853e020e13c808384ee020e4bd80839bde020e02080839ca6020e436808390fe020e24380838e32020e6dd80838e7a020e1a580839bc6020e32480839c9e020e424808390fa020e3aa80838306020e1cd8083840e020e6d580839b8a020e6ef80838c96020e72580838f76020e43d80838bf2020e14280839e82020e7a380838916020e1ea80838796020e53680839726020e533808386c2020e80980839e2e020e15e80838e62020e0d980839206020e5b38083962e020e5be80838e66020e7e98083a062020e2398083855e020e20a80839152020e00c80828367118c0d9cb9f036702740d9c2bd03670fa40d9c3d903670f540d9cb95036708a40d9c775036709e40d9c2a103670a7c0d9c731036723cc0d9c90303672d9c0d9c8bf07c904061a18101822604060808010832f29b40cbcb93032f1c540cbc70f032f1c5c0cbc719032f029c071417d820a29ea09cc13902fb309c40d41398a82208a066c08d019b0e9c066c36b1729032e3d380cb88d20dd205bcb7f016f0e2405bc6c1016f02dc1b640c596fe031616b80c5934a194a05bc9990ca902d61a78b86814b14a421e40978176025e05a809786ba025e1ec8244810b0ffc042c951173d01fe1dd807f87d206f203cca7b0e8d01d64fd8b8880af1d1404f4017970a005e01a8017970a005e5c18017802e015e5c380578daa015e13f805796fe015e03d80578b0a015e1f98544802f2e0c00bcb85002f00f400bc20d002f2e0c00bcb85002f0ba400bcb7f002f01e400bc0c5002f0c7c00bcb83002f005c02bc35d00af025c02bcabd00af033402bcb8500af2e7402bc3d900af13fc02bcb8b00af2a1c02bc40300af2da402bcb9f00af151c02bc52700af3a0c02bc3ff00af410c02bd03100af0fac02bc03d00af3aec02bcfd300af36ec02bcdef00af09fc02bc78900af25f402bc05700eb006403acd1700eb04dc03ace4300eb0e8403a4057973e015e34a8057855e015e02b843880f32df403cc0c500f30c7c03ccb8300f3005c03cc35d00f3025c03ccabd00f3033403cc4cd00f3120403ccb9d00f30f6403cc4ff00f32e2c03cc40300f31edc03cc20700f32e1403cca8700f32da403ccb9f00f3151c03cc52700f3112403cce8300f340c403cd04300f3138c03cc8a900f30ffc03cc3eb00f300f403ccebb00f33f4c03ccdbb00f3) (ReplayFast.packedGroup 6 0x37146f241a1842a0cda06cc0d90343049c0d0c1a103ab15140eac2a516fd06865c281a18daa06860ea81a181b2068656b81a186fe06861f481a1889e06863bc81a196fe068600681a18ebe068641883b281b3075406ccb8501b31b5406cc37f01b303640d0c7cb034300345bf40d9844203665ce80d9824e03661d680d9834203665c280d986fe03665c580d981b2095e5cf8257892a095e28082578f9a013206ccb9d01b30eb406cc52901b3095c06cc4fd01b30acc06cc69101b30b1406cc41301b303643f341d5844207561d681d58342075623481d5892a07565cf81d5824e075600e81d5970a07561ab81d586fe075601e81d5960e07562a281d583c607565ca81d5884607565c581d580c607565c481d5847a05020d0cb85034308840d0cb9d034329b40d0cb93034329840d0ca5903430dfc0d0c6d5034309a40d0c1a103ab0b1c0eac0a703ab17ec0eac29503ab08940eac0a70ef1068612e81a1844206865ce81a194da06865c981a196fe068600681a18daa06861bf81a1875a06860ea81a188d2068600b81a18fe206863d481a1971206860fb81a18846068632981a187b606820eaca6d03ab2e4c0eac7cb03ab0754136c0a704db08943bc425d844209765ce825d8daa09761bf825c84d32e3400b425d94c2097652c825d97160976536825d972609761128249814e1482107c0cf041f0034131420d90ee083646a820d96123c32105c3d1066d03ce07989dc823f047c14441d988122dfa0e1c0cf03871f3c3b741bd8aae285a0ddca850377070c06b41b3828606ce1d3830e835f0dfc2fd40a5973e029615980a4833b2dfc0cec653033b19540cec20f06d9066e2db88c4832f050c0cbce85032f1edc0cbc207032f29840cbca59032f25ec0cbc37f032f390c0cbc113032f06240cbc87b032f17e40cbc01f032f368c0cbc34b032f378c0cbc649032f393c0cbcdab032f37140cbcddf032f192c0cbce4b032f21a40cbc87d032f1d540cbca6d032f3c5c0cbc041032f39540cbc593032f22040cbc00b032f21cc0cbc87f032f121c0cbc8d5032f04dc0cbc32b032f0e2c230406994c201a652c80698a4201a659f8069834201a20adcb8502b70e9c0adc14307010536023872a824f2e3400b40bf9b4602fe6d080bf833a18ca05ecb93013f2e7404fc3ab120d01a65c58069857a01a604e8069855a0be202cc05d00b301643954047803e011e5ce80478902011e023806994c601a65c9806996fe01a60298069920e0eaa029c3f300a7134c1b84047803e011e5ce8047808e014e1f9805389a6014e1b88b7e808f1204023c01f008f241c023c3ad008f1c5c023c04700a710845c340478902011e00f8047920e011e0238053874e014e5ca8053811a014e0298069817e01a61ae833480a72dfc029c48100a7007c029c90700a70eb4029caa100a7011c029c3a700a72e54029c38f00a72df4029c38700a709dc029c71700a7014c034cb8b00d31274034c1d300d3194c034c41d00d30dec124405396fe014e0298069801a194a029c15b00a30abc028ca7b13b1011e00f8047973a011e38a80478e1e011e38b80478e32011e240804781c6011e0a1804786fe011e5c3804789a6011e48380479542011e1d68047970e011e26980479716011e2a580478a8a011e2988047817a011e1578047846a011e5bf8047883a194a00fc197003f09fc00fcebd003f050c00fce85003f0dfc00fce43003f00ac00fc277003f298400fc97b003f2e2c00fcb87003f37bc00fc041003f394c00fc881003f002c00fcb8d003f410c00fc387003f299c00fd013003f29b400fcf17003f2e4c00fc719003f36ec00fc715003f1c3c00fc717003f120400fcb7f003f345c00fc047003f020c00fc051003f0fa400fc427003f0f6400fc423003f0f2c00fc3d5003f3f4c00fcb95003f3d1c00fc789003f07e400fc309003f0e6c00fc113003f081c00fc323003f062400fc363003f371400fc87b003f378c00fcddf003f096400fc5f9003f192c00fce4f003f392c00fc873003f05c400fc87f003f21f400fc487003f1d5400fc8d5003f060c00fc285003f000400fcf41003f014c00fcb1b003f40c400fc01f00d32e7c034c4d700d322a4034c2ef00d30c14034c1af00d31bc4034c6f300d3003c034cb8900d33974034c77d00d308ac034c2ad00d30a64034c2ff00d30bec034c28700d314dc034c2af00d301a404fc2b7013f1374087401f94da007e5c9801f94ce007e1b0801f970e007e5c5801f8902007e159801f8a52007e266801f83c6007e24f801f892e007e26e801f856e007e429801f803e027e021809f87f6027e06782da80a7390c029cdef00a70104029ce5300a7345c029c39b00a7081c029c36300a7378c029c30900a7044c029c32300a70964029ce4f00a721cc029c87f00a7121c029c17100a721f4029c75500a7060c029c18900a721ec029c5f900a70a14029cf4100a7122c029cf1700a700ac029c88100a7002c029c8d500a70004029cf0b00a707e4029cb8700a72e4c029c65500a7194c029c06f00a7014c04fc0cf013f2df404fc473013f01d404fc14d013f042404fc00f013f118c04fc229013f166c04fc009013f162c04fc775013f0d1c04fcf3b013f09e404fc397013f00c404fd00b013f1a0404fc8bd013f1d1404fc355013f027c093c33d024f))) (q (ReplayFast.packedGroup 6 0x57e0af82b683cf2e1c0f3cb8b03cf08ac0f3c01703cf2e340f3cdef03cf2e140f3cebd03cf390c0f3c00503cf033c0f3c41d03cf083c0f3c38303cf09540f3c3f303cf137c0f3c4dd03cf2df40f3c77503cf080c0f3ca1103cf05fc0f3cb8303cf01cc0f3ca6703cf2e7c0f3cab503cf1c8c0f3caf503cf19440f3c12903cf079c137c7e704df13e42c841c3801a070e0f681c383e2070e0118b84817b02f45c2407980f22e1a0dfcb9f037f0aec30240bd817a06fe5c6801682d30eac0b4ca9502d32e2c0b4c2ad02d30e9c0b4c43702d3145c0b4cb8302d311dc0b4c79302d32dfc0b4c169037f0dfc0dfcb87037f0a5c0dfc661037f08ac0dfc133037f06440dfc2a9037f073c3ba416983860bb205ec169017b0d3405ecb8b017b0ab405ec21d017b07a405ec1ed017b114c05ec1f1017b077c05ec287017b02f40dfc26f037f06fc14fcb9d053f0a7c15acb87056b08ac15ac5f7056b0aa415ac21b056b14a415acb9f056b2d9c15ac2b5057f0fcc15fc4dd057f0afc166c481059b10bc166cb7f059b1334166c68b059b099c26342bf973a0afe5b382bf81022dfa15acb83056b05a415ac34d056b2e2c15ac243056b09045be429f83da0a7e0f8829f80460a7e0068b7e837f07b40dfc1f1037f05a40dfc0bd037f0d340dfcb8b037f06fc14fc297053f008c14fc00d16fd0a5e5c3829789a6090a0dfc03d037f0d340dfcb8b037f0ab40dfc3ed037f2e0c0dfc1ed037f07c40dfc1df037f07a40dfc453037f0a1c0dfcb7d037f0afc0dfcb87037f08ac0dfc4d3037f05e40dfc2a9037f1e2c0dfc091037f254c0dfc241037f145c21640bd83da02f60b480bd869a02f60f480bd88a602f614380bd971602f615680bd874e02f66f780bd96fe02f60f580bd86fe02f61a080bd970e02f611580bd82f202f615480bd843602f65c180bd837e02f65ce80bd80a602f63c580bd848602f60c880bd812202f62e080bd92a602f20dfc21b037f2e0c0dfcad7037f2dfc0dfc1bf052f2df414bc6d7052f0cfc14bc5a5052b007c39541bf83da06fe0f881bf83be06fe0b481bf869a06fe0f481bf88a606fe14381bf971606fe01e81bf9bde06fe0f581bf86fe06fe5c381bf843606fe5c181bf868206fe15681bf8b7606fe5c981bf86c206fe75e81bf9d0a06fe72181bf805606fe0e281bf8f6e06fe10381bf9b7606fe1b181bf8cd606fe72981bf910206fe00581bf841206fe56b81bf845606fe15481bf82f206fe68b81bf829e06fe0a381bf9fa606fe10e81bf874e06fe7a381bf91ea06fe04281bf800a06fe12181bf88e606fe26f81bf817e06fe10181bf9b5606fe08981bf834e06fe00781bf9bca06fe12c81bf8b3206fe72781bf8c9606fe43981bf9c9606fe43f81bf90d206fe24381bf90fa06fe10681bf8eaa06fe14081bf8bf206fe43d81bf837e0a566eb829582960a5630782958e9e0a563ab829583ca0a56179829588d60a562368295824a0a562de831683d72e2c0f5c2ad03d7345c0f5cb7f03d700f40f5cebd03d70e9c0f5c1ed03d707c40f5c1df03d700140f5c2ed03d707ac14ac0cf052b003414acb7d052b043c14acb87052b390c14ac4df052b134c14ac4dd052b08ac14ac203052b095414ac265052b2b5c14ac21b052b284414ac0eb052b01cc13a428797160a1e156808a84ff2e0c13fcdbb0311069e6e281a79b8e069e6dd81a7834e003a13acb8b04eb0ab413acb9f04eb2bd413ac52904eb024413ac4a7025105a600b816984ea05a67218169970e05a61d381699bde05a60f6816983e205a60ef8169800a05a65c681699d7a05a65bf81699a2e05a613b8169971605a67428169855a05a6115816983ee05a60a38169829e05a656b816985b605a60678169883a05a61078169870605a612a816989be05a6269816989ba05a65be8169840605a65ce8169942205a60bf8169970605a66dd81698d1e05a65c981699e2e05a60398169973e05a657a81698a5205a605181698bee05a60b4827f952e09fe236827f8eea09fe394827f825209fe0f3827f805a09fe27c827f823e1f520b4c1f102d307a40b4c08502d307140b4c44502d3012c0b4cfd302d3109c2a34073973a01ce56b8073970601ce34780739e2e01ce5c980739b7601ce1c1807396fa01ce20e807387e601ce0a78073828e01ce742807383e201ce0f48073810a01ce0e28073800a01ce13c8073890201ce52c807394c201ce37a807392f601ce1048073809601ce7e98073891a01ce216807388b601ce56f807386a201ce141807386e601ce095807382d201ce1578073856e01ce039817884f31c8c13cc651092909de0f6827783e209de0f481b284eb0e9c13ac1ed04eb07c413ac1df04eb0dfc181426f874e09be54a826f927e1ada12ec4d31739095e1ac80148273064409ccb7f0273050c09cc3a70273095c09cc25d0273033c09cc38902730e1409cc30f027307b409ccae7027302dc09cc70d027109b65ce826d96fe09b60a1826d84ba09b61c4826d870a09b6187826d83da09b6088826d95ce09b605b826d847a09b63f3826d8e3e101a134c229162109762bf82c880af22dc02bcfd700af404c02bc74500af015c12ecf3704bb15a413a42578286095e31e82578c5e095e1648257871206ca110cb7f04430034110cb8504430dfc110c01d08cd0856023872a83ab) (q (ReplayFast.packedGroup 6 0x2e4c0534073973a01ce536807394fe1832016cb9d005b2dfc016cb83005b16d4016ca7f005b0d14016c725005b1954016c7e7005b00b4039c76900e7116c2c7402f82860742011c073004707b4011c1f10047077c011c1e900472e14011c3a70047005c011cb8d0047410c011c02f004703c4011cb8b00470ab4011c0bd00470bb4011c2db0047008c083c453020f0874083cb87020f08ac083c5f7020f05e4083c529020f1d8c083c4d7020f2e7c083cb8b020f2e1c083c22b020f0644083c2ad020f2dfc083cad7020f1984083c4df020f134c083c0db020f2e74083d031020f22a4083c21b020f2e0c083c6cb020f1b64083c5bb020f253c083c8bd020f10fc083c15f202502f60f680bd83e202f65c280bd805e02f605e810780462e1a05ec017017b2e3405ec073017b07b405ec1f1017b077c05ecb85017b0e9c05ec02f017b03c405ecb8b017b0ab405ed043017b07a405ec221017b0b6c05ec453017b0ed405ec22b017b2b5c05ec5f7017b02f4083c529020f2a54083ca97020f2e7c083c4d7020f404c083c21b020f04cc083c243020f0a5c083c4dd020f40c40834133970604ce809813396fe04ce5be81338b8204ce21a81338b4a04ce5c98133921604ce2c4813385b204ce1b081338266055e2408157899a055e1838157a016055e45e81579152055e8188157a066055e58d840c826717b45be40bd95ae02f65c280bd874e02f60f680bd83e202f60ef80bd805e02f600b80bd971a02f607880bd971602f63ba80bd83d202f616d80bd88a602f611080bd855a02f65bf80bd817a04ce003813389ba04ce3308133848604ce0c0813382ae04ce5be81338b8204ce1548133972604ce39d8133813e04ce22f85ec81e30d34078c143076502f656b80bd802e02f65c680bd844202f601780bda08602f603980bd970a02f61d380bd83da02f60f880bd83be02f60f480bd855a02f65bf80bd836602f616d80bd88a602f610e80bd8eea02f62fb80bd855202f60bc80bd8a5202f60c580bd839e02f605e80f1a06203c681980f1852e03c623680f196fa03c610d85ec817b135c05ecb9f017b0ab405ecad7017b088405ec8a9017b086c05ec80d017b10fc05ec8bd017b2e0c05ed013017b04cc05eca5d017b090c05ec297017b0fcc05ecb9d017b067c0af402fa08600be039802f802e00be5c6802f970a00be1d3802f819e00be0b0802f971600be5bf802f817a00be1c1802f801a00be1f9802f96fa00be5c3802f852e00be115802f89ba00be5ce802f942200be56b802f841e00be12a802f82fe00be5c1802f805e03c63ba80f181e2058e530816384f209d2078cb8301e340c4078cb9d01e3073c078caf501e32e7c078c4d701e309e4078ca0d01e303c4454402f973a00be5c1802f8d1e00be5c9802fa06200be54a802f951e00be809802f87d600be406802f86c200be13c802f917a00be192802e82c32e140b0c1e902c307b40b0c1f1036502f61c180bd801a02f61218b7c80e72e14039c073017b02f40b0c2ad02c309dc5c540bd802e2e32039cb7f00e7070c039cb8700e701cc05ecb9d017b02f40b0c3d9065901ce0e18073970e01ce05e807387b201ce1968073838601ce5c38073802e01ce5c68073817a01ce5c2807384ee01ce5c5807383ee01ce0b48073843601ce5c180739a2e01ce115807383d201ce0f6807380e6058622981618bee05860bc8161855205866dd816195ae05867428161874e05866f781619d7a05860f88161810a05860e28161800a05860f581618a5205861ec8161868205860e38161973e05860da8161831a0586101816182c2058e5be81638266058e36b81638482058e19f8163839e058e3ba81639fa6065a0b0cb8702c3005c0b0cb8d02c3086c0b0cdbb02c307140b0c7b702c3081c0b0c0bf02c336ac0b0cd1702c300140b0c20302c3044c0b0c1a702c3003c0b0c59902c3192c0b0cb8302c316ec0b0cf1702c32e4c0b0c35d02c308ac0b0cebd02c3390c0b0c1f102c307a40b0c08502c30b840b0c0e102c3052c0b0c2b702c30bf40b0c09502c320cc0b0c2fb02c32b7c0b0c0af02c312347e940e19726038623580e1899a03860b080e182ea03860b180e18512038618d80e1875a0382039c1c300e72e1c039c01700e72e34039c0bd00e72e14039c27700e72e2c039c1f700e7086c039c22b00e70e9c039cdef00e73af4039ce4300e707b4039c1f100e7077c039c00500e70b6c039c0cf00e71074039c38300e70954039c4df00e71374039c4d300e72df4039c20300e72844039c3d900e713f4039cd1700e701cc5cf4169838605a65c38169802e05a65c68169970a05a60f6816983e205a60f48169836605a65c58169845605a61d3816983be05a60f38169973a05a62698169852e05a63c58169883a05a60c8816985b605a62e0816988a605a60b48b9283cf02f40f3c1c303cf2e1c0f3c3d903cf0cb40f3c1c303cf2e1c0f3c01703cf2e340f3c0bd03cf2e140f3c1ed03cf07c40f3c1e903cf06cc0f3cb8b03cf345c0f3c79b03cf08ac0f3ca9503cf0e9c0f3c1df03cf079c137c2db04df114c137c2a904df05e4137c5f704df14a4137cb9f04df0d74137c26f050f086c5c1426f970e09be115826f8b7609be583815f94ce057e5b2815f87e6057e26e815f858a057e315815f832a057e145815f86e6) (ReplayFast.packedGroup 6 0x2460f4809183da0246059809188a6024606d809182f2024604880bd856e02f62dd80bd972602f61ad80bd96fe02f60af80bd81c202f60de80bd85c202f6053811a815f2e1c057c017015f2e34057c02d015f2e2c057c2ad015f08ac057cb85015f033c057c0af017b135c05ec529017b17dc05ec36f01670eec059c38705b502be06780af970e02be00b80af9d7a02be01680af9d0a02be72180af805602be6f780af838a02be3db80af840e02be5c680af971602be15680af973a02be04b80af87e602be10d80af9b7602be1b180af8cd602be72980af910202be00580af970602be11180af841202be56b80af85ba02be00280af89be02be10180af89ba02be11580afa06202be5c280af804602be7a480af972a02be0f880af83d202be04280af83da02be1ae80af828e02be5bf80af9a2e02be2dd80af822602be5c980af9e2e02be19180af834e02be05380af9bca02be12c80af85b602be17680af9c9e02be22980af843a02be06d80af8eae02be3b180af90e602be0bc80af9e6202be0af80afa08602be6eb80af90fe02be80980af915202be13f80af82e202be24380af90f602be43e80af841a02be2fc80af8eaa02be48e80af830602be14280af9e1602be79f80af9e7602be24580af806202be05780b39fa602ce02480b380ae02ce45e80b38d0202ce40680b3941a02ce09a80b388da02ce2f680f4815f2e74057cb67015f26ac057c267169d025e0118097972a2c1a039cb8700e71104039c26100e7033c039cbbb00e7089c1d9402d804600b65ca802d960e00b600b802d971a00b610d802d970600b65c2802d828600b61a6802d805a01ce0398336805b00b404bc0af012f00bc5be402d812e00b6741802d970e00b600b802d971a00b626e802d89be00b61f9802d805a02ce5cf80b3965e02ce5c280b3828602ce1a680b3845a02ce11880b3894202ce43c80b39cba02ce56b80b396fe02ce68b80b3843602ce5c280b38e7e02ce39b80b3805a02ce5cf80b3950e02ce81880b3973a02ce00b80b39d7a02ce6f780b39c8602ce5c180b39b7602ce23080b384f202ce24a80b38db202ce22580b394fe02ce03a80b3863a02ce05980bd853202f682180bd836e0ada057cad7015f2e1c057c0cf015f098c057c17f015f2e0c057c255015f0fcc057c02d015f2e7c057cb85015f050c057cb9d015f02bc05ecb3f017b1de405ec737017b118405ec27916fd02be5c380af819e02be13180af82fe02be12a80af970a02be5bf80af973a02be34780af814e2e4a04bcb87012f0fcc04bc02d012f2e7c04bcb85012f050c04bcb9d012f08ac04bc02f012f2b5c04bcb7f012f2df404bc097015f0954057c20f015f05fc057cb83015f09e4057ca6d015f2984057ca59015f09245c94097802e025e5c28097971a025e0a18097869a025e19b809780e6025e10d8b8280e72e74039c5bb00e7029c5c9402d804600b65ca802d805a01ce1ec84fc805b2e1c016c017005b00bc016cb7d005b2e14016cad7005b00b4039c73f00e71cdc039ce8300e7050c039ca8700e70d34039d03100e72e74039cebd00e737bc039ce4300e7008c039cb9500e70714039c7b700e7081c039c1f100e707a4039c08500e7410c039c073012f064404bc18f012f05fc04bc177012f2e0c04bcdbb012f118404bc3d9012f2dfc04bc23f012f1a3c04bc0bf012f0adc04bcb93012f3c5c04bcdab012f0c7404bc2ff012f371404bc49d012f377c04bc64b012f025c057c3c5015f0cdc057c131015f06ac057cfd3015f2a4c057c279015f02bc1f540979726025e0538b84805f2e14017c34d005f00bc5bf4073970e01ce00b8073970a01ce0a18073869a01ce5ce8073804601ce5ca807383e201ce0f48073800a01ce0f6807380e6025e06780978472025e2198097866e025e1c7809796fa025e064809781a6025e12b80979726025e2dd8097939a2e0a039c073012f2e1c04bcb85012f00b404bc143012f0d3404bc023012f2e5404bc263012f159404bc22d012f128404bc3f3012f137404bc097017b2d1405ecb51017b02f4078c54707b102f65ce80bd802e02f65c680bd970a02f629280bd856e02f618e80bd893a02f6236861e812f001404bcb87012f005c04bcb8d012f159404bc747012f13ec04bc4dd012f098c04bc22d012f0aec04bc3f50a1501ce5c38073802e01ce5c68073857601ce5c28073828601ce002807383d201ce0f68073889201ce1098073965e01ce2a58073881e01ce26e8073819e025a016c02d00e711240394097970e025e13180978e8e025e116863880e7008c039cb9500e70f642a3402d970e00b600b802d970a00b65c6802d857600b60a1802d869a00b6011802d972a00b6002802d83d200b60f6802d83e200b6385802d846200b6016807384c601ce0678073847201ce19b8073871e01ce5be807380f201ce27d8073850601ce08b8096805b2e1c016cb85005b2b5c016c34d005b050c016c841005b20fc016c231005b0644016c779005b0e3c016cb7d005b063c016cbbb005b0564016c17f005b05dc016c441005b2e1c016cb85005b137c016cb83005b2b5c016c073005b2d14016c02d017b2e4c053402d802e00b65c6802d8a7600b615d802d899600b65c1802d80c600b65ce802d83d200b6536802d882e00b6012802c80e72e14039c073017b))))) (q (q (q (ReplayFast.packedGroup 6 0xa65cf8029971600a61568029845600a6294802989be00a626e8029804200a605280298bee00a634a802980da0a22013cb87004f005c013cb8d004f00b4013cb8b004f0ab4013c22b004f2e74013cb85004f008c013cb95004f0014013cad7004f0f64013c08b004f2dfc013c147004f053c013c02700532d94014cb6700530194014c35d0053086c014c20900530634014c54700532c1c014c1c700532e0c014c09100530fcc014cb7d00531a74014c08f00532e4c014c0ed00530b84014c081005301f4014c03700530eb4014c39f00530b14014c693005301e4014c2fd00531334014c029012b05cc2704037972600de21c8037815600de5d08037813200de02a8037851200de01b8318811f2e74047c9b10df10206040808f85fa023e1cf808f823a10e2040c2b7010305ac05440658a5e151a02cc817054d009e02c80278422009e7988027a086009e1d180279fa6009e5c38027802e009e5c68027805a009e5c5802795ae009e5ce80278046009e5ca802786ba009e15680278116009e0a78027828e009e68b802796fe009e1ec80278456009e7428027a062009e75e80279bde009e5c280279c86009e01580279e92009e0e280278f6e009e103802783e2009e0f48027810a009e002802787ce009e10d80278412009e27e8027831a009e2a3802780ca009e0e380279706009e6dd80278122009e26b80278a5e009e80980278406009e1b1802796fa009e4548027817e009e08980279482009e33580279b56009e0078027834e009e5c980279e2e009e72980278b32009e6f2802784b2009e17080279102009e32580279c9e009e0d180278016009e725802790e6009e37e802790d2009e43f802791a6009e43e8027890e009e48e80278eaa009e0c180279e12009e79f80279e46009e24580279e76009e013808180620206406819280b32e1c02cc01700b32e3402cc02d00b32e2c02ccad700b30164040cb9d0103008c040cb9501030d74040c2ad0103022c040c14f0103051c040cd1701032dfc040c3d9010308ac040ce85010340c4040cebd010337bc040cb850103390c040c1c501031edc040c207010307c4040c1e901030214040c0050103410c040c21b01030824040c4fd01030634040c1c7010306d4040cb83010336ec040c0910103135c040c20301032df4040c8a90103044c040ca4101031a74040cb9301033c5c040c2e10103068c040c0650103404c040c08f01030254040c48101031304040c46b0103020404bd009012f052c04bcfd3012f012445e4095972602560118095972a02560028095899a025605680959742025604c809580aa0256144809583de0d4a047c08f012b11ac04ac165099901965ce80659706019656b8065899201965338065832a01963158065837601960328372810f2b5c043c017010f2e34043c0871709023e5c3808f802e023e5c6808f9716023e156808f8456023e5c2808f83d2023e04a808f81b6023e153808f8166023e297808f819e023e15b808f811e098a04acad7012b005c04acb8d012b2e2c04acb85012b025404bc129012f0adc04bc179012f0dbc04bc0b3012f0954043c94d010f0e1c3ba400792f6001e003814a80b3001402cc09700b32e1c02ccb9d00b30fcc02cc4df00b3080c02cc4dd00b3005c02ccb8d00b300b402ccb8b00b30ab402cce8500b340c402ccebd00b337bc02ccb8500b3390c02cc02b00b3008c02ccf4900b32e5402cc1c500b31edc02cc20700b307c402cc1e900b3021402cc2dd00b32b5c02cc21b00b3082402cc22300b336ec02cc36300b319ac02cce5300b3220402cc00b00b30164043c3e9010f0e8c043c211010f13f4043c547010f3f4c043d043010f3cc4043c4d7010f14bc043c147010f22a4043c0bf010f2dfc043cd17010f36ac043c113010f3714043c00f010f3794043c259010f1664043ce4f010f192c043c873010f392c043c87f010f21a4043c487010f21f4043c20d010f1d54043c91d010f060c043cf3f010f122c043c091010f009c043c80d010f0adc043c0af010f404c043c8bd010f19a4043c219010f3f5c043ce5d010f22dc043c0a1010f00c4043cb93010f3c5c043cf3b010f0bfc04340af970602be5ce80af95ae02be5b280af957602be54680af952602be26480af83760b8a013cb7d004f2e54013c35d004f086c013cdbb004f2e0c013ce43004f3d24013c1f1004f07a4013c085004f0714013c005004f054c013c0f5004f2844013c2fd004f052c013c135004f03a4013c137004f033c013c3af004f0c84013c681004f16ec013c285004f3c2c013c745004f1c1c013cb93004f3cec013c3df004f03b4013c39f004f015c013c4c9004d02465c180918dae02462f680918b4a053202ccb8700b3005c02ccb8d00b300b402ccb8b00b3025c02cc3f300b3086c02ccb8300b32b5c02cc4dd00b308ac02ccb8500b3008c02cc0af00b32cf402cc09100b32dfc02ccb8300b32e7402ccb9500b30e0c02cc27900b31a3c02ccb7d00b3120402cca6700b3011c02ccb9300b3284402cc059017b0b8405ec35b017b0c5c05ec4cd017b05cc1e44091970e024600b8091971a02460168091971602461568091973a024604b8091843602465c18091970a02461158091815e024659e809184c6024656b809189ba024626f8091804602465ca8091800a) (ReplayFast.packedGroup 6 0x1a61d68069873e01a6053806996fe01a60508069812201a65be8069878a01a634e806985fa01a617080698bca01a61eb8069807e01a615b8069804e01a6235867c806b00d4034c21b1719017602e8069970e01a606c8069970601a6034806d84362e32034c05d00d32e1c034c0d900d300d45c1405d805a017600b805d80ba01a62ce8b8a80cb050c032cb8300cb038c032c13100cb1de4032c26900cb1cdc032c5a10e51017600b805d971a0176016805d8b2e01765c1805d80ba01965ce806580c601965c48065844201962ce8065811601964ce80658f060196034806580ca2dfa035c3cb11b101a60a18069832201a636c8069812601a60d68069833201a61ab8069893a01a650d8069851a1dc2032c14300cb2e0c032c68f00cb2e4c032c0a700cb038c032c13100cb1de4032c06900cb09a43a6405d802e01765c6805d8b2e01765c1805d875a0176596805d83fa017602e8065842a293202ec01700bb165c02ecb8300bb1b6c32940539706014e1c780538dae038a016c423005b00b42a2402f970600be5bf802f8d1e00be36d85ba805b00b4017cb83005f0364017cb7f005f10a4017c423005f106c017c3ad005f1034017cb7d005f00bc029c54700a72e1c029c01700a72e34029cb8900a70aec029c4d300a72e74029c4df00a71374029c3f300a70eb4029c52700a7014c02ec53b00bb132c02ec62100bb1a4c26640539712014e5c38053875a014e116805382ee014e17e8053841e014e08a8976805f00b4017cb83005f0364017cb87005f134c017cb9d005f0eb4017c3f3005f36ec017c42d005f10a4017c423005f106c017c0a1005f2e4c017c39f005f00bc029c4fd171500be5c9802f814e00be1f9802f970e00be269802f847a00be206802f96fa00be26f802f89ba00be0a1802f80a600be017805d9d060176294854680a72e74029c01700a72e34029c2bb00a72b5c029c14100a72e54029c5ad00a701e4029c2fd00a70644029c53b00a71484029c4cb00a711b424a402f9c8600be39e802f869600be68b802f96fe00be3a1802f873600be103802f9b5600be6e2802f9bca00be1ca802f9ca600be5c3802f89be00be20a802f822600be007802f8b3200be1c9802f9c9e00be439802f950e00be269802f9bde00be0b8802f877e00be0c4802f876e00be199802f802e00be75e802f8eaa00be0c1802f90f600be2fc802f850a00be7a0802f8b3600be1a3802f971a00be012802fa08600be5c9802f814e00be78b802f881a00be5be802fa06200be26e802f87e600be0a3802f829e00be7e9802f87fe00be72d802f821200be1cb802f8d0200be3a2802f9e7a00be1f1802f805e014e5ca805381da014e03e80538b5a014e10480538dfa014e17e80538732014e29d8053856e014e097805388d6014e4548053899a014e31084e2805f2e74017c13904d900b601a802d84362e32011c3f500471a5c011c56705f9008613b8021828600861b68021874e0b2200acb85002b049c00ac01500430084011cb7f0047086c011cb83004717fc011cad700471154011c04704d500865c980218042008e1a68023802a008e1bf8023804600b65ca802d86b600b6017802d96fa00b6170802d96fe00b6006807e80530b1c014c49d11dd00860148021971a0086010802d973a00b65c5802d804600b65ca802d87b200b627f81cc805300f4014c02100532e74014c01500532dfc014c02d00532e4c014c02900a716d4029c9cd170500b600a802d96fe00b6006802d86fe00b6053802d83420bb2014cb7f00530034014c9b10ca5009e155802780ba2e4a010c12700432dfc010c02300432e54010cb070043014c010c21b1705005600a8021970e00862698021804600865ca8b06802b00b400acb87002b005c00acb8d002b2e2c00ac2ad002b008400ac027002b2e7c00ac529002b214c00ac5bf002b137400ac9cd002b2e0c00acb9d002b0054014ca7f00530fcc014ca6d00531e84014c45b0fcd00865c38021802e00865c68021805a00865c58021855a00861158021804e00865cf80218a5200862fb8021800a0086131802184c2008607e802180d60086157802189f606fa00acb93002b2dfc00ac02d002b2e2c00ac027002b2e7c00ac5bf002b005c00acb85002b008c00acb95002b0054010c9cd00430d6c010cad700430cfc010cb7d0043009c010cb9f00432e1c010c02d00432e2c010c22b0043005c010cb8d0043008c010cb9500430014010caf50043137c010c4dd004300a4010c3d9004305ec010c4fb004313e41494015802e005600a8021939a2e0a00ac481002b009c00acb9f002b2e1c00ac017002b2e3400ac02d002b2e2c00ac2ad002b08ac00acb9d002b2e1400ac023002b2e5400ac005002b299c00ac9cd002b0d6c00acad7002b008400ac4fb002b019400ac35b002b2e2c00acb87002b0f6400ac529002b137c00ac4dd002b024400ac5f7002b0054036c4cd00db2df4036c06b00db0ddc29d4065802e01965c380659716019656b8065939a01961f98065973a01965c280658d160196294806589be019626e80658122019627e80658bee019615780658b3e01965be806581ba0dda010c02700432e7c010cb870043005c010cb8d004300b4010cb8b00430ab4010c22b004314a4010c4df00431374010c02100cb0294032c11f0bed)) (q (ReplayFast.packedGroup 6 0x58e09381639886146a0a4c093029316ec0a4cd1702932dfc0a4c0150293299c0a4ca5902931c740a4cdef0293404c0a4c15b0293194c0a4c0b7029322f40a4ce8502cd01b603d806d970e01b60ab806d970601b6115806d84aa01b62dd806d972601b6129806d832201b609d806d95ae01b65bf806d812201b65be806d848601b626f806d87e601b6016806d814201b61b0806d813601b627d806d829201b603681638e3a058e27882448137023c04dc2ad013701ec04dcb870137055c04dcb83013716ec04dcb9301370d8404dc529013700b404dcad701372dfc04dc09101372df404dc2430137137404dc22b01370e9c04dc5790137130404dc53b01370d4404dcb59013713f404dc405013701b404dc09b09e50526016814989f60526312814980da05265b3824482772e7c09dc07b02772e1c09dcad70277055c09dcb7f0277024409dcb7d0277090c09dc4dd02770fcc09dc16302771a3c09dc16102772e4c09dc361027704ec0a4c45b029305940a4c0cf029319440a4ca110293047c0a4c127029314ec0a4c481029330fc266413b811e04ee5cf813b8a5204ee5c3813b848604ee26f813b855a04ee13e813b827605260a48169837e04d20b2c52902cb01ec0b2cb8702cb13ec0b2c06d0a8d058e0478163973e058e03d8163970e058e56b816382ae058e5bf81638122058e5be81638486058e26f81638456058e0c8816384aa058e0508163814a058e27d816380da13f20b0cb8302c30a54391415f805a23720abc21b011d054e1f9815384ba0dc20a6c999029b2b9c093414583360c4202cc12900b1050656f811e826f183c5c2411d823a147209acb87026b29ec09ac2fd026b02fc15b41338ca604ce36d872280cb019430f413180ca2402096c0650c19049e03287e6823f0194259411d89d22e7208dc3a91739045e2388b9c822b01940af40c583922dfa02ec05d0ca901b6227806c80a301445c3404380862e1a029c053170902de05b80c4819707cc329408381062dfa05ac0cb0169035e06b8016820f219c083c0af0b71002e049800b8782002a081c0930207220400540fd812603f643a800a81f3024c07cc8cd001503c61cd820681db1edc103407f812601fa074c0930601038e04982b881c3024c3b640dd87e6037603d856481b7019406dc3f315f9036632788188193106c7e040c78126152203dc08f00f5030603289d4817f063c16540bd972a02f61ec85e4815f40c4057c065206502ae03282e6815308d4054c0c904c5028634a80a18d2e028611a826481330f6404cc3590871025e04780979716025e1158097855a2c3a04ace43012b08847204093807a3af2047c03d1719022e00a808b896a2dfa00bcb83002f005c045c21b171901fe1df848680fb0d8c03ec66b00fb394c03ec86d00fb21cc03ece5d00fb393c03ec73d00fb192403ecdab03a901ee5c2807b843601ee5c1807b844201ee03d807d835e01f61ab807d87e601f61b88b7e80f72e1403dc5ff00f72b5c03dc37f00f7086c03dcb8300f7088403dc07b00fb1de403ec35700fb0fcc03ec37116fd01ee5bf807b970a01ee1bf807b843601ee5c1807b844201ee006807b88b20dc2039c14300e708dc039c83100e501965c2806580ca2dfa036c01700db2e34036c3e900db0f54036c3cb00db02cc036c40500db0abc036cb8b00db040c036c52900db0acc036c2350bed01a64a288de80cb01a4032cb8700cb134c032c06d00cb2e0c032c07b00cb1b6c032c41d00cb01f4032cb8b00cb050c032c35700cb2b5c032c45700cb019403fc0e300ff071c03fc6af00ff2e2403fcb2d00ff04b4291407d80f601f61c1807d96fa01f6034807d970e01f6269807d883a01f6036807d846a01f6034807d970e01f6269807d81f601f6221807d95ae01f601a807d972601f61b0807c80f701b403dcb8300f701a403dc0c700f701fc03dc07b011716ec045c3c701170444045c9a501172e4c045c0a701170204045cb8b011701f4045cb7d01172b5c048407d970e01f6269807d81f601f65c9807d88fa01f6291807d80fa022e1a8808b846a022e090808b838e0aba040c143041501fe5c1807f80d201fe5c3807f802e01fe0fe807f85ba01fe048807f96fa01fe03f8081971602061608081809a0cb203fc06900ff2e1c03fc07d00ff0a3c03fc4d30a9501f65c3807d89a601f6161878a80f7031c03dc06900f72e1c03dc01700f72e3403dc4d300f701bc03dc98500f716ec03dcb7d00f72e4c03dc36100f711f403dc31300f7148c03dc31100f7048403dc2e500f701ec03ec14300fb2e2c03ec0fb00a101ee5c3807b809a0cb2036c0170b2d01a61bf806980d201b65bf806d801a01b6026850080d32dfc034c12700d30884034c37f00d317fc03d4061970601863c9829c807b00f4093405d96fe0176329805d80c20176228805d84a20a0a01ac1a516fd00be5bf802f805e00d60a285ba805b00d4016cb83005b0364016cb87005b005c016cb8d005b00b402ec05d00d32b5c034c3ad00d30fcc034c4d300d32e74034c06300d32e24034c23d00d31674034cb8b00d3056c034cb9500d30d74034c3d900d303e4034c08b00d31044034c22300d30824034c4dd00d30304034c85900d308fc034c55f00d301a4036c0a1172501a65ca806986ba01a61ec8069973a01a65c1806981b2) (q (ReplayFast.packedGroup 6 0x8a4052c64d014b18bc052c6c1014b056c052c42b014b077c052c005014b23c4052ce85014b1d3c052d043014b02cc052c2af014b064c052c23b014b0bec052c8ef014b2acc052c17f014b0614052c151014b2d0c26b4057815e015a047c0a5011d00f601e81f6813b02740474093812603920cac2a5011d03fe04980fe8327024c0d8418f8436023a037c06f011d01260498048821b0434047418d815e097a0c5c09306910426049810880c700f40314185815e0faa0c0c0930bf1037e06f808e82ff024c3be40138126004a0bdc093089905e6049821882eb2bd4047416b807a165a0b4ca4d011d059e01e89cc82cb0af40474161807a27320aac0930309054605788a8829f024c340414b8bfe023a0a4c03d0b39051e159808e828b088c047413b8412023a095c46d011d04560a7808e821f051c04740c785aa023a042c2bb011d01de10d808e80630f54018c4df06c9001e05780078126001e8098007812a001e01580078696001e33580079ca6001e436800781fa001e0748007841a001e07880079b56001e6e280079bca001e12c80079c9e001e424800781c2001e0c180078002001e0f8800783d2001e0e2800791ea001e04280078226001e79f8007801e001e24580078b32001e07380079c96001e3dd800790f6001e06380078bf2001e45e8007850a001e7858007a016001e80480079e76001e5528007894a001e0188007800e01de03b805681e70e9c079c22901e71c4c079c70d0edd022604980899e12022679180899e0a022678f80899e7a0226015808981f2022646980899b7602265c1808980fa02261a3808981d202261cb8089830602261c680898d0202267a0808987320222077cb8700f503665c3807a813f266404fcae7026101a65c18069971201a60988069813601a611480698df601a6032806983ea01a64cc8069874e01a604f8069838201a61588069842e01a611d8069843a01a61da806986d201a65b1806980d21ada04fcb83013f1e4c04fc999013f0e9c04fc303013f02cc04fc651013f0db404fc0f3013f09c404fc161013f2cac04fc8f1013f1d3c477409b81b21c9a036c08f00db2e7c036c2b301dd0166365805988960166230805995ca049a025c157009701ec025cb870097012c02cc25d00b3198402cc24300b3043c02cc0cf00b3064402ccb8300b30164036cb9300db1ebc04f40679706019e10a872280b30f345be404b807a012e057804b811e012e03d804b970e012e0fb804b80ce012e56b804b8456012e0ab804b9706012e0a3804b96fe012e048804b96fa012e121804b89ba012e09d804b80da012e347804b82c2012e013804b80b2012e045804b812e012e025809b813604560b1811588da045637a8115a0860456454811589ae045657a8115839e04460438111951e0c9204dc03d013702bc04dc08f013701ec04dcb87013707dc04dc0670137051c04dc15701372e0c04dcb7f01372b5c04dc09101372df404dc2430137137404dc13b013701b404dc68f0137058404dc0270137022c04dc0590137025c04dc04b0137137c04dc0150137044404dc9a50137194404dc2b10137000c04dd043013722a404dc4d701371a5404dc1650135025e04780979726025e1f98097a012025e506809788da025e3b5809786c2025e260809782160512045c08f01172e4c045c3f30117375c045cdd5011704dc045c14b01170794045c1dd011711b4045c76b01170bcc045c10b0117066c18a4059874e01660a18059804201661bc80599332016652c81628097023c025c06d009704ec025c07b00972e1c025cad70097055c025c2ad00972dfc025c09100972df4025c24300971374025c3f300972e0c025c22b00970e9c025c04b00b32a5402cca6700b32d9402cc06500b3030402cc45b00b32d4c02cc15100b3055402cc0590ee9012e047804b807a012e742804b80f6012e5c3804b95ae012e0ab804b855a012e5bf804b8122012e5be804b9706012e036804b82c2012e013804b8d1e012e78b804b9726012e09d804b8486012e26f804b87e6012e68b804b83ee012e0a3804b80ce012e115804b9c86012e1b0804b80be012e1c4804b934a012e1de804b91c6012e059804b81b6012e0b1804b8336012e4f2804b820a012e20d804b885a012e20a804b843e012e7e0804b9fa6012e298804b8116012a02fc08f00bf2dfc02fcd1700bf0ab402fc01500bf076402fc1f900bf0c2402fc04b00bf3f4c02fc9ab00bf2d9c02fc14100bf047c02fc45b00bf2b7402fc28300bf0db402f406d807a01b6057806d811e01b609d806d80f601b65c3806d95ae01b60ab806d855a01b65bf806d812201b65be806d848601b626e806d89be01b61f9806d970601b668b806d83ee01b60a3806d80ce01b6115806d9c8601b600a806d9b7601b60c8806d84aa01b6129806d8d9601b636c806d8b7601b64dd806d929e01b603a806d826e01b6821806d972601b678b806d80da025e26b80979152025e0a480978216025e0b180978222025e4d280979356025e010809783b2025e18480979fa6025e74280978096025e5b2809780ca025e060809786c2025e264809788b6025e56d809786a2025e14180978896025e09580978012025e03c8097822a025a025c08f0097024c025cdbb00972e0c025d01300970824025c8bd009737bc025416387e6) (ReplayFast.packedGroup 6 0x22e78b808b804e022e0a4808b8ad2022e087808b94aa022e04580a1820e02862cd80a1867a02861a380a1872e02860a780a18e8a028679e80a187c6028610280a1873202860aa80a19dfa028677d80a185ea004202dc02b00b703e402dc20d00b70d2c02dc0f100b736ac02dcdc500b7379402dc25900b7393c02dc84900b7038402dc28500b73c5c02dcb9300b7042402dc2730719010e5bf80439332010e0ab804395ae010e5c180438096010e5c48043800a010e03380438042010e26e804387e6010e048804396fa010e34780439726010e0188043804e010e1108043952a010e53380438e52010e37f804380ca010e5cf8043828e010e29480438292010e08a8043821e010e0438043808a010e11a80438496010e12780438d2a010e0218570808b2e7c022c529008b051c022c175008b17dc022c0a3008b011402dc12900b71f5402dc2f300b71a5402dc3f900b50196533806596ca030202bc9ab00af2d9c0a04035935600d65b38130800b0644002c221000b2b5c002c157000b2dfc002c091000b2df4002c0a9000b2e0c002c6d9000b1b2c002c04b000b2e24002cdef000b0194002c035000b1204002ca6d000b2964002c6f5000b1184002c71d000b2e4c002c15b000b1f0c002c009000b162c002c031000b11cc002ce85000b015c002c653000b02dc002c0cf000b0014050ca1101430abc050c2b701430e7c17b409b917a054202bce5b00af025402bc15700af36ec02bcb8300af2e2402bc73d00af0d2c02bcb7f00af1d0c02bcd1700af03c402bcdab00af371402bcde500af096402bce4f00af212402bc07d00af01fc02bc0e100af060c02bcf3f00af377c02bc64b00af392c02bc7bb00af21ec02bc18100af0a1402bcf3b00af0f8c02bcf0b00af00ac02bc0fd00af083402bc00100af26ec02bca6d00af2e4c02bc6f500af299c02bc48100af0eb402bc9ab00af269402bc35100af3f4c02bc30900af064c02bc11300af003c02bc59b00af0d1c02bc39700af053c02bc74500af3cdc02bc3df00af3f4c02bc9bb00af02dc02bc00500af0abc02bd04300af046402bc057013702647a340658442019622d806595be01960478065973e019605080658d2e019626f8564806b2b5c01ac157006b2dfc01ac091006b2df401acb83006b012c01ac065006b0fcc01ac159006b026c01ac131006b00d4052c81f014b1c340994035832200d6110803595ae00d60ab803596fe00d6048803596fa00d6054803581ba00d60698035970600d61f9803581f600d61578035861a00d68218035937600d61308035846600d619c803582b200d66f78035809600d65c480358e8600d668b8035812a00d672d8035874e00d609c8035818600d601a80a59d0a02960fd80a5972602963a780a588e602966eb80a5901a029608680a5968a02965b380a596ca029626b80a59fa6029680980a582a202960c988bc8137064404dc2210137019404dc3f30137098404dc23301372b5c04dc15701372dfc04dc09101372df404dc0dd0137034c04dc159013702a404dcb8301371b6404dc04b013726c404dcb93013711cc04dc0c5013726c404dcb9301370f1c04dc9a50137266404dc3ad01370fcc04dcb8301372e2404dc3a70137026c052c781014b0be4052c229014b18bc052c6c1014b0024052c1df014b0014052c8f1014b2c1c052c2b7014b0abc052c125014b11ac212406582ae01965c180658096019672d8065812a01965c4806596fe01963a180659a2e019607880659b7601966f7806580fa019639e8065869601966d580659b8a01966f2806584b2019672780659092019603f806583220196110806595ae0196048806596fa019605480658db2019603280a5824e02960a680a5875a02964d580a5936202964d280a5878e02961c880a59726029608980a58062029623980a5801e029609b80a58b3602960c480a5868e029607180a5923e02961cb80a5830602960c080a5850a02967a080a5814a02be11b80af841e02be82180af815e039604d80e58e1a03963fd8618815f04dc057c9bb015f3f4c057c095015f055c057c165015f20a4057ce85015f064c057c14f015f1d14057cf3d015f0f8c057c0af01cb0abc072c3cb01cb14c409e40af9e2e02be5c980af9fa602be17d80af8e0e02be1cc80af87be02be1ce80af916e02be1e180af9fae02be7ea80af831a02be5a280af825e02be0a884e2814b055c052cb83014b012c052ce5b014b0254052cdbb014b2e24052c73d014b0d2c052cb7f014b1d0c052cd17014b03c4052cdab014b3714052cde5014b0964052ce4f014b2124052cdef014b01f4052c07f014b2694052c391014b044c052c6d9014b04dc052c189014b038c052c183014b003c052c91f014b0604052c285014b3d04052c02b014b03f4052c20d014b0004052c599014b039c052ce4b014b26ec052c9b1014b2e4c052c3c7014b0eb4052cad7014b0244052cb7d014b0294057c0af01cb030c072c81b01cb033c072c36d01cb118c072ca1101cb0014072c00901cb0adc072c2af01cb11ac17b40af8c9e02be4028726814b2e0c052cb89014b1cf4052c743014b2694052c391014b044c052c00f014b26c4052cf17014b2e4c052c9ab014b3f4c052cdef014b1b64052ce5b014b0e9c052cdbb014b026c052c781014b06b4052c2f9014b)))) (q (q (ReplayFast.packedGroup 6 0x6632580199c9600663dd801990f600660c08019882a006615780198032006e0aa801b81fe0b7a003c01f000f001c00dc1e3173d001e00f800783c6001e0ab80079706001e02580079712001e5bf8007808e001e56f8007806a001e7e98007800a001e1148007810e001e00f800795ae001e07d8007a086001e6f780078076001e74280078122001e5be80078d1e001e5c980078062001e03380078e86001e68b80078e7a001e72d8007874e001e6dd800789ae001e0a8800788e6001e58380079e8e001e01c8007a026001e003801b8036010e0938043808601161de8045959201160ff80458ba223ca021cb7d00872e4c021c4730087396c021c0950087055c021cdbb00872e0c021cb8900871cf4021c34b008703c4021cdab00873714021cde500870964021ce4f00872124021c07d008701fc021c0e1008700c4021cf1700870884021c309008707e4021c1130087003c021c5990087039c021ce4b00871eec021c91f00870604021c05b008722f4021c80d008703d4021c25b00870ee4021ca7b00870bec044401b9cb6006e04a801b8056006e07c801b9b76006e5c1801b9712006e39e801b8696006e3a1801b81e2006e6d5801b9b8a006e6f2801b84b2006e727801b9092006e03e801b80fe006e106801b81c2006e0c1801b8002006e78b801b9726006e4cc801b934a006e158801b8612006e0fc801b8006006e089801b855e006e007801b85f6006e2cc801b81ce006e784801b9c96006e3dd801b923e006e0c0801b8a22006e044801b917a006e00d83b880732e2401ccadf00732e0c01cc2290073011c01cc5af00732b5c01cc09100732df401cc02700730e9c01ccb650073019401cc4c9007304c401cc09f0073048c01cc3ad0073269401cc65100730fbc01cc0b3007303dc01cc0690073072c01cc2a103b5007e6f7801f89ba007e0ab801f9706007e025801f9712007e002801f8076007e56b801f96fe007e048801f96fa007e347801f9726007e018801f803e00e65cf80398072010e39480438256010e52c80438dea010e03680438e76044201dcad700772e0c01dc06700770e9c01dc14300771dbc01dc0df0077056c01dc0f3061500e65cf80398a5200e60a38039808600e626e803987e600e656b803982ae00e65bf8039812200e65be8039970600e60258039971200e600280398d1e00e65c98039806200e60338039804e00e60238039845200e637f8039824e00e622d80398f3a00e606a80398d2e00e634a803987fa00e611a8039810e00e62fb8039808a00e60e7803980e200e602780398ed600e60cd8038803f055c00fcb83003f012c00fce5b003f025400fc02b003f2e2400fcb7f003f1d0c00fcd17003f03c400fcdbb003f01f400fc0fd003f1cf400fc34b003f36ac00fcdc5003f379400fc259003f393c00fc849003f01fc00fc20d003f010c00fc4dd003f0fcc00fcad7003f024400fcb7d003f001400fc68f003f2e4c00fc031003f3c5c00fc067003f009c00fc163003f036c00fc141003f015c00fc0ab003f025c00fc12b003f296400fc01f00771bd401dcfd30077404c01dc03b011704dc045d04301173a14045cddf01170384045c64b0117060c045ce4b01171eec045c87b01170604045c28501173c2c045cf410117022c049c3bd01270e24049c8e30127066c049c9e501270414049c02d01271054049c4d701270544049c8bd0127024c04dc48b01370f8c04dcf47013727c479d408b82ae022e5c1808b8096022e72d808b812a022e6dd808b9712022e39e808b8696022e5bf808b8e86022e68b808b81e2022e6d5808b9b8a022e6f2808b84b2022e727808b9092022e03e808b80fe022e070808b8306022e6ef808b8c96022e725808b8f76022e43d808b8302022e142808b9e82022e785808ba086022e56f808b95ae022e048808b96fa022e002808b8d1e022e5c9808b8062022e033808b8612022e0fc808b8316022e089808b917a022e007808b820e022e0a8808b8b36022e19e808b89ae022e1a3808b805a022e5a2808b872e022e0c3808b935a022e167808b829e022e7a3808b8562022e24582a280871374021cad70087055c021cb7f00870244021cb7d00872e0c021c04b00872e24021c00500871a3c021cb93008700c4021c0670087009c021ce5b00870254021cdbb00871cf4021c34b00871d0c021cd17008703c4021cdab00873714021cde500870964021ce4f00872124021c9ab00872664021c9a500873f4c021c309008707e4021c0210087044c021d04300873a14021c00f00871664021c0e70087392c021c7bb008721ec021c1810087010c045d013011737bc045c07d011701fc045c05b01170614045c08b0137025c04dc09b09ad022e021808b96fe022e0ab808b95ae022e5c1808b8096022e5c4808b800a022e033808ba086022e6dd808b9cb6022e39e808b812a022e68b808b8e86022e347808b8122022e5be808b9726022e018808b89ba022e4d5808b9fa6022e4d2808b83f2022e4cc808b8042022e742808b81e2022e6d5808b9b8a022e184808b8226022e007808b8b32022e073808b9c96022e3dd808b90f6022e0c0808b9bde022e1a5808b9bca022e12c808b9c9e022e424808b80fa022e03f808b80b6022e0c2808b81c2022e142808b8306022e7a0808b8276022e0a2808ba026) (q (ReplayFast.packedGroup 6 0x8e0ae8023804600e620f8a8a80470b84011c25700470264011c0bb0047008c01cc135007305cc01cc525088d00d60a18035936200d64cc8035934a00d65c9803586da00d60408035809a0f6a00dc01b10b100a65c2802994b200a6112802982b600a62d68b9480372e1400dc01b005900965368025890200965c280258b420096013802582fa033200dcb8900370fcc00dcb8500370dc400dc25d0037137400dc01b004b00d4012c16b004b2b5c012c091004b2df4012c029004b0534012c021004b2e54012c35d004b0fcc012cb85004b0dc4012c25d004b26ac012c4dd004b05ac012cad7004b0244012cb7d004b00a4012cb85004b0fcc012c371004b0974012c14d004b0084012cb95004b049c012cad7004b05ac012c091004b2df4012c4df004b0074012c16d004b0c9c012c3d9004b10ec012c187004b2e4c012c02500730fd401cc46b026900a65c28029828600a62408029808e00a6533802994c200a6536802994b200a65c9802982b600a65ca802981ae00a61ad802985c200a63958029864a00a6266802982de00a63658029895600a61e28029966600a604680298ece00a6014803991fa0cea01acb89006b0fcc01acb85006b0dc401ac25d006b006c01ac057006b137401ac4df006b007401ac143006b00d401cc4810073299c01cca61007329b401cca590073127401ccb9300732b5c01cc15b00732e5401cc0d700730d6c01cc18f0073014c01cc3250073133401ccb7d0073002401cc49f00730d4401cc135007305bc01cc1210073046401cc34d00732ccc01cc08f0e1500d65c28035971200d61f9803586e200d612e8035803600d602b8035935600d60a68035824e00d60108035972a00d622d8035883e00d656b8035818e00d603b80358ade00d6068816c80370e8400dcdef00372e1400dca870037010400dce530037396c00dc86d0037100c00dc0ed00372e2400dc1d70037378c00dc6490037393c00dc849003701fc00dc73d003736ac00dc74300370fcc00dc3710037097400dcfd300370ffc00dd0430037006c01ac10f006b045401acd17006b044c01ac1a9006b377c01ac64b006b392c01ac7bb006b038c01ac183006b00d401cc4e30073054401cc03900870534021c02100872e54021cf4900870d74021c3d9008713f4021c43900873a0c021c1b900870fe4021c18100870584021c28500873c2c021cad7008704ec021cdbb00870244021cf41008705e4021cb7d00870044021c48b00870614021c69d008703fc021c35f00871324021cf310087061c021c061008723f405b4039971200e639e80398e8600e672d803994ce00e65368039844a00e603b8039827600e60c28039972600e678b80399b7600e6048817a806b0fcc01acb85006b0dc401ac25d006b019401ac0350073120401cca6d0073296401cc6f50073133401cc22500732e4c01cc15b007315ac01cc099172900d61f98035970a00d61b8803584ba00d60a6803582c600d60108035936200d65ca8035972600d61ec8035813200d62b0854680372e2400dc3f300372e1400dc3710037097400dc143003705ac00dc8db00372b5c00dcb9500370e9c00dc03b0037056c00dc95f0037006c01aca59006b016401ac64f05a5007e56b801f8286007e01a801f803e00e65ca80ea803f007c01cc195160d00d60a5801f806a007e0c8801f8286007e56b801f8ef2007e00f8039970e00e612e803983a600e61c7803996fa00e65dd8039888200e611b8039907e00e61bd8464806b2e1c01ac25d006b050c01ac339006b1514026401f970e007e12e801f803e00d613080358536152a00fcb87003f097400fc143003f2b5c00fc191003f1de400fc38f003f2df400fcbbb003f110400fc29b0a95006e36c801b8896006e231801b95ca006e40d801b984e2062003c15b000f2b8c0104005803e00165c98005803600160028007800e00d612e803582ae00d65c18035809600d65c4803596fe00d62da8035806a00e60c880398db600e61308039846600e601c8043875a194a01cc907007300cc01cc4810073045c01ccaa305a500d600f8035972600d60ab8035970600d65bf80358b6a00d656b8066803f055c00fcb83003f001400fc007003f097400fc01b003f1ebc00fc907003f2a8400fc3ad003f046c00fc40b003f2df400fc051003f14c42a5401b8442001e03d8b86800b0364002c157000b2e0c002c04b000b396c002c095000b36ec002cb89000b1cf4002c34b000b2dfc002c743000b345c002c0f1000b36ac002cdc5000b3794002c259000b393c002c849000b2b5c002c091000b2df4002c02b000b0014003c067000f1a3c003c027000f2e4c003cf17000f00c4003c03b000f3a14003c0f9000f0384003c01f000f37bc003c07d000f410c003c0fb000f01fc003c20d000f060c003c001000f001c00dc7290037120400dc12b0037299c00dca5900371bd400dc7c30037404c00dcddf0037051400dc13b003711cc00dcb070037192c00dcf470037392c00dc7bb003721ec00dc18100370a1400dcf410037122c00dc1e300372e7c00dc4d70037283400dc151003722f400dc01900370e7c00dc2fb00370c4c00dcf0500370bc400dcf1f0037040400dcf3d0037003c00dc2d10037166c00dc39900370d1c00dc397029d006607880199b5600666e280199bbe) (ReplayFast.packedGroup 6 0x2e2c001c0d90007002c001c4fd00072e7c001c5450007058c001c3b10007031c001c0950007001c001cb8b0007055c001cdbb0007002c001c4fd00072e7c001c54500072e0c001c0d90007058c001c99900072694001c391000703b4001c1c70007151c001c53100071e24001c3c700070024001c10b0007345c001c11300070c8c001cdc500070ec4001c1150007043c001c439000707e4001c9b100073c5c001cb930007410c001c4d700070544001c4dd00073f4c001ce850007005c001c73d00070194001c00f0007404c001c5990007039c001ce4b0007000c008ce5b00231eec008c87b00230604008cb85002337bc008c005002301f4008cf49002303a4008c05b002322f4008d00b00234024008c4ad002312bc008c0130023004400ac2250121000e00380039716000e06c8003838e000e00580038a8e000e298800389fa000e5cf80038a8a000e0ab80039706000e0b180039332000e4d280038012000e0858003878e000e21c8003802e000e1d88003822a000e08780039362000e5c98003802a000e1158003816e000e15880038276000e2d280038006006e5c2801b96fa006e200801b800a006e34e801b817a006e5ca801b8662006e01f8036802f2e2400bc015002f08ac00bc2b1002f26f4557400b800e002e5c5800b87b2002e5ca800b800a2e12004c00700132e2c004c9ab0013055c004c00900172e14005c00500172e54005c3d90017002c00bc11f002f027400bc45b002f003400bcb93002f036400bcad7002f024400bcb7d002f00c400bc5c7002f13f400bcb9f002f015c00bcadd002f2e2400bc015002f08ac00bc36d12ed002e5b3800b89fa2e7a004c00700132e2c004c9ab001304b4004c12700132d9c004c45b00132e7c004c08f0013106427e4007800e00265c3807a800f2b5c003c00b000f005c003c009000f2e4c003c007005d0036536801680130024006cb7d001b2e14006c16b001b2b5c0484009800e0026004800d960e2e52004c00d00132e1c004c03100132e14004c00b0013001c004c0770013005c004c02100132e1c004c30d00131abc004c009003729ec00dcb8900371f3c01d400d81de0882005cb850017001c005c00b001b0fa42a2400b8286002e005800d970e0036006801b809a006e00385448017050c005c3e100172df4005c1e10017002c00dcb9f0037001c00dc2210037007c00dc0730037151400dcb0700371abc00dc1c70037113c00dc04d00372e5400dc30300370e2400dc021003709dc00dc82b00370c3400dc00906f9002e0a1800b800e002e0af800b805a002e5c4800b8066002e08e800b8016006e13d801b816a006e035801b803600761f0801d96fa007653d801d8aca007605f801d82ee007615b801d8a4a152a00dc3e90a89002e003800b8286002e0c8800b8672002e0268544801329ec004c22f055d001e00b800787e6001e5c2800786e2001e12e8007800e00265cf80098012002e4d8800b94da058a004c0070013135c004cb9f00130fcc004cb8500130dc4004c25d00130e84004cdef00132a1c004c0410013394c004c4dd0013050c004c02b0013100c004c0ed00132e4c004c01b00132e24004ce5b00131d0c004c1d700131cf4004c05700130194004c87900132b7c004c86d0013378c004cfd30013404c004c00b00131924004c3610013029c004ce4f00132124004c07f00130834004c01d00131204004ca6100132964004c4cd00130894004ca0d00131ed4004c15b001301dc004c145001304ec004c96f00130244004c24d00130024011cb9500473d24011cdbb00472df4011c29100470f64011d04300470b84011c69d00473cc4011c5470047345c011c1510047068c011c0ad004704fc011c113004722f4011c3290047003c011c27f00470cbc011c91f0047038c011c4bd00470604011c0b100470a04011c4e10047015405c401d970a00765c9801d800e00765cf801d87e600761b8801d84ba007600d801d97120076053801d90f200760b1801d829a00764d2801d81020076067801d8ca20076326801d925e00763dc801d967a05a200dc00700372e7c00dc3f300372e1400dc3710037097400dc01d0037005400dc01b004700d40b1401b802a006e5c9801b970a006e0a1801b94c2006e52c801b893a006e56b801b82b6006e5ca801b86b6006e0c7801b8122006e5be801b8036008e03380238322008e011802580f200961e780258d3a009609f854680472e4c011c30d00470db4011c3d900470f6c065401b970a006e38e801b8ef2029a003c3f3000f2e14003c371000f0974003c4dd000f137c003c01d000f050c003c01b000f0054003c085000f2b5c003c035000f001c011c4810047299c011ca6d00472964011c02900472e4c011c15b0047059c011cb9500470244011c35b00472df4011c32500471334011c2e10047091c011c0090047127c011c53b004704d4011c22d004705dc011c4fb0047009402e4007970a001e1f9800786e2001e12e80078036001e00a8007806a001e56b800790b2001e0938007800e008e5ca802387e6008e1b8802384ba008e093802388b6008e0b1802380c6008e0428023802a008e26e802389be008e00e8023805a008e03780238402008e0ce802396fa008e2da8023804e008e0c380239726008e1ac802385c2008e34e80238632))) (q (ReplayFast.packedGroup 3 0x2964000ca6700032984000c6f500031334000cb9300033c5c000d01300031f0c000c07500032834000cb85000337bc000cad700030514000c13b00030d2c000c8bd00030014000c66b00030244000cd170003378c000cb9500033d24000ce5300032df4000c0f100031924000c10300031a74000cdab000301f4000ce4f000302b4000c0e900030404000c20d000309fc000c171000321ec000c0e300030604000c18300030a14000c001001f3d04007c48b001f003c008ce5b002300f4008c22b0023043c008c05f0023020c008c049002303240c3400f9e2e003e04a800f8212003e00c800f817626ea001c0070007) (q (ReplayFast.packedGroup 2 0x6000800387e6000e5c28003800a000e5838b948003001c000cb8b00030364000c1c70003002c000c547000314c4000c7890003410c000c4fd0003135c000c15100031514000c4dd00032e7c000c00900033f4c000c095000300ac000c15700032e0c000cdbb00033a14000c00300031204000c00d0003) (ReplayFast.packedGroup 1 0x5bf8001800e00065c58001970a00060008003970a000e0028003972a2c1a000c0010007055c001c1531705000600380019716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000010000000120021002000000001102100001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000010000000120021002000000001102100001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000010000000120021002000000001102100001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 44, 49, 56, 60, 97, 108, 113, 125, 128, 160, 184, 252] 0x1000000000000000010000010000000120021002000000001102100001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)

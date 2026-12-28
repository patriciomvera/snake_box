import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x144858)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1842e84d) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c16f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23dc74879)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x16fed829e)) (leaf 0x1822fc5c841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x157ea854e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c28821) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1e43b857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1161fb)) (.fork (leaf 0x15a29442825) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1ca33462885)) (.fork (leaf 0xde1ac3182b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc58871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x42004)) (.fork (leaf 0x16a2cc51893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x15069928c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfe1842f84f) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1a23346588d)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c629c528a3) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x20230450841)) (.fork (leaf 0xd219424829) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x164ec2298)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21d434859) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f47687d)) (.fork (leaf 0x1762b45588b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2bd)) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21bc3582f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3105209411821441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x7f07e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x14be9028a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21c434867) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15eeb6294)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc216428821) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x158880)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1c43684d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x60040)) (.fork (leaf 0x1722d4598a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 44 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1546a128e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10915f) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d2394718c5)) (.fork (leaf 0x340580a012223044010) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1816fb2a8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1161b1) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x14e86c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea1a432863) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b232462849)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18e25c47887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59897) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14968b288)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1f43085d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c688a1)) (.fork (leaf 0x1962ac4788b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x172ede2a0)) (leaf 0x2023045f8a1)) (.fork (leaf 0xde19c31847) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x102a03) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2b45288d) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14a864)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c51887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15787e)) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e234458871)) (.fork (leaf 0x1422744d895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5602c)) (.fork (leaf 0x10f1b3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x152e9e28e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x15e27c4780f) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120810))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17def42a6)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1e2304588ad) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x14d8ea)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619431823) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14685c)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0x15a27446885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844c821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x152874)) (leaf 0x2023045c841)) (.fork (leaf 0xf21c434865) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c819) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x161ebc296)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610b816028020) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21dc3a869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2b45582b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2b5)) (leaf 0x1ce32463847)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1ba2844e895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1c23746689d)) (.fork (leaf 0x14a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x6604c)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x156ea6290)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2e851) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x121812))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b452885) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x15587a)) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4d81b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023e4788e1)) (.fork (leaf 0x16e2d459833) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x16ced229c)) (leaf 0x1171bf)) (.fork (leaf 0xda19431825) (leaf 0x1c23745089d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b817) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b4558a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x1d232444849)) (.fork (leaf 0x10616f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x9211404805)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148689288)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xd20c414825) (leaf 0x1c237c6e861)) (.fork (leaf 0x15626c4788b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc36851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1822844f899) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1706d95b0)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433863) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225c4a889) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x15aeae55a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c21842f821) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xced96242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d19b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59893) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 54 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x14785e)) (leaf 0x1f23045c899)) (.fork (leaf 0x1be1fc3085f) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x13e2444780f) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1538f6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434829) (leaf 0x119882))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x165ec4298)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619c32863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13225c49887) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762b45582b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x63e)) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1c437867) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(finish h)⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b434831) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x176ee62a2)) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21a433829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b22644a819) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14b8e6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842c821) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234464851)) (.fork (leaf 0x105177) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff182b0)) (leaf 0x1ae32463847)) (.fork (leaf 0x1da1c43684d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a89d)) (.fork (leaf 0x10ea1b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc3)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1488e0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10c15f) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xde1b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x16bed029c)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xea1b432863) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1131ab) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19231444849)) (.fork (leaf 0x1de1c43782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19226444887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x3205404805)) (.fork (leaf 0x17e2dc59837) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 53 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14585a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x15a23445885) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc28831) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c22844e899) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x173ee02a0)) (leaf 0x2023045f841)) (.fork (leaf 0xee19c31827) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1722644b889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15deb4294)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217428821) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18c7112ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc216424819) (leaf 0x5b036)) (.fork (leaf 0x1141b3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 49 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x153ea028e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x16224447889) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3344684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x154878)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1d21c434829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a26c4981b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1e22c456831) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235469895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232463889)) (.fork (leaf 0xfe1c43784f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1722dc53897) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14f69728c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1842f857) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0x19a2b446885) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1151cb)) (.fork (leaf 0xe21a428831) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x179eec2a4)) (leaf 0x1822c450841)) (.fork (leaf 0xf21a432849) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c868)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x380400610bc17028020) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a25442815) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc34859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f47a87d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2b9)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1c43786b) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18a25446885) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(start h 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1576a754c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2c821) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a626c49883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1be33c6388f)) (.fork (leaf 0x10c175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1121fb)) (.fork (leaf 0x16a2b452825) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x184f022aa)) (leaf 0x19231442845)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x114a27)) (.fork (leaf 0x17626c4581b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762d459893) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14f8ee)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea19431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc4b837) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1448d8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742681d) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19623c45883) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc36869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15a6ad558)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1c21842f851) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1d239c718a7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1181fb)) (.fork (leaf 0x1ca2d452885) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1887092ac)) (leaf 0x1ca33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a458871)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4c018)) (.fork (leaf 0x1762dc598a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 48 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe1842f81f) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x153876)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21c434849) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822c4578ad) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1656c3298)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a464869)) (.fork (leaf 0x13e2644b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2bf)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14c69128a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346584b)) (.fork (leaf 0xe21b434851) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1766e52a2)) (leaf 0x1822e458841)) (.fork (leaf 0xe21a433829) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a819) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x14b866)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842c851) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13a2644a815) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2384688c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1111a7) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x158900)) (leaf 0x1ae32463887)) (.fork (leaf 0x1da1f43886d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x43)) (.fork (leaf 0x1722d459895) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 56 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1546a1540)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10aa13) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c4a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1816fb5f4)) (leaf 0x19a32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xd219431825) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225c43817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1121ab) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1c43784f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 46 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x149e8c288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1842e81d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237c50861)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc34831) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1736df2a0)) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22844c897) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10317b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14a8e4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c21842e859) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e29c51827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1578fe)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744d88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x5a034)) (.fork (leaf 0x1111b3) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 55 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15369f28e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1fc2f857) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e27c4780f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c62cc538a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1762744d893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x1822c456831) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1686c929a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1d62b45582b) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c7)) (.fork (leaf 0x1de1c437867) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 108, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1468dc)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1be1842f85b) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x19a27446885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1e21c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c230450821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1528f4)) (leaf 0x202304588a1)) (.fork (leaf 0xe21a432829) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfa1d43683d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17e2c45788f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1626bd296)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a885) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1131d1)) (.fork (leaf 0xf21dc3a859) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2b7)) (leaf 0x19231c43847)) (.fork (leaf 0x10616d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3846e89d)) (.fork (leaf 0x18a25444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x73)) (.fork (leaf 0x1ea2d459895) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1576a7290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2c851) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x10a175) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1558fa)) (leaf 0x1ca32462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x17626c4981b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762d4598a3) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x118a2f)) (.fork (leaf 0xea19431845) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e25c49817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10716f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226448889) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11221404805)) (.fork (leaf 0x1ee2dc59897) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1842e81d) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x19626c4788b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xe21bc36831) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c23045089f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1508f0)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2c45688d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x15b6af55c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xc21742c851) (leaf 0xc216428849))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x188f0a612)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1c43686b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c458871)) (.fork (leaf 0x11519b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12781e))) (.fork (.fork (leaf 0xb215424819) (leaf 0x54028)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 61 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1478de)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c51863)) (.fork (leaf 0x13e23c4380f) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc8589310))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17d6f32a6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1d21e438869) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822c456891) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14d86a)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac32863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10e1e9)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f21e434859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3744e85d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 58 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14d69328a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1842f85b) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b428831) (leaf 0xc458123c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1776e72a2)) (leaf 0x1822e450841)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622bc5588f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1616bb296)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c218428821) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234464851)) (.fork (leaf 0x106a0b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2b3)) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115183) (leaf 0x128820))) (.fork (.fork (leaf 0xf216424819) (leaf 0x64048)) (.fork (leaf 0x16a2cc52895) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1566a5290)) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2e859) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x181efc5f6)) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0x11a884))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2d459893) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x16c6d129c)) (leaf 0x1101bf)) (.fork (leaf 0xda19431845) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b817) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778df)) (.fork (leaf 0x1161ab) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d236464849)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14227c4d88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5209404805)) (.fork (leaf 0x16e2cc53897) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 59 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1458da)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c437851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023e46c879)) (.fork (leaf 0x1422744c821) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee05be)) (leaf 0x1822e4588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x10817b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15e6b5294)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842e851) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x18c711620)) (leaf 0x19e32463847)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x5d03a)) (.fork (leaf 0x1161b3) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 55 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 49 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x153ea053e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10615f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1622844888f) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1548f8)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a424829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba354698c5)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x19231c44849)) (.fork (leaf 0xfe1c43782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c43883) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1201c02803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(prev h 46 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1be1842f857) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x15a2344280d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e21c428831) (leaf 0xc6585308))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1151a1) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x17a6ed2a4)) (leaf 0x20230458841)) (.fork (leaf 0xf21a432829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14c8e8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x19231444885))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43b859) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2bb)) (leaf 0x1ce35c63887)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c888))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744681d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(start h 5 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x157ea8290)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1c21842f859) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1e43b867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141fb)) (.fork (leaf 0x1ca2b452885) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1857032aa)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023c4708c1)) (.fork (leaf 0x1762d459833) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x16f6d729e)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xca18c22825) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e25c43817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a16f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151df)) (.fork (leaf 0x15623c4688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x9a11406805)) (.fork (leaf 0x17e2dc53897) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xca057d0d521c900060008fce815b00047e640ab80023f2a014c0291d0902a60148e82814f00a474040a5805239fa050c0291cf9003e0078e1280db01b46fd409d80da37e204dc06d1bed025e0368df4808b01146e94095808a3742049c0451b9d02460228dcc802300446e0408f802236fa031c0631b4502360318da080cb01946b5408b80ca35a203ec07d1a9d022603e8d4c8007000c69f4087800634f201fc03f1a5d021601f8d2c80c3018468f407580ea3432041c0751a1500f601e8cfa810300f467c403b8076333a03fc03b1999016602c8cbc80ef016465d4047a1ae329a021c043178100067e1800180023f12014ce770053011c73c401180c600466d38011802200a2031c06500c7018c03b401180c600460088d7280cb01f4032c0651aa1018e032806380c6355203ecd4900fb352c03cc07900fb2f1403ec65300fb197403ecbc300fb036c5e0407981be01e606b8079978201e632b8bc280ef35bc03bcd8700ef362403bc0211ad10196032807780063502032c06500ef00fc698406580c201960328d2080c301d4030c0611a1d01d668380759a1201d603a8077978a01de3118bc880eb029403acbc100eb187c5e4400f80da003e0078dfc80db37bc036c0491be1003e007806d9bd6375a007c045001f003c6ea40459b8e01160228dc8801f003c036c06300db0044036cdc300db3714036cdad00db36bc036c06d00eb354c03acd7300eb00a403acda500e7364c039cc291b2900a60148d8a80db36bc036cdad00db3524036cc1f1a950046031801180223562031c06300db000c6a1406380c601b601f8d3280c70194031c0631a45003e030800e80cb0184032c0651a210186030806d807a33f2030c06100db00ec036c05900db339c036cce900db3374036ccdf00db333c036ccbb00db32d4036cbfb196d003e007806d80ca01b6031806d802201b6001806d807e01b66d5806d805201b66c5806d9b5201b66ca806d9b2601b6688806d9a4601b6699806d9a8601b66ac806d9ae601b66a9806d9aaa01b66a4806d9a9601b66a0806d9a6201b6690806d9a1e01b6683806d9a1201b60ae806d8d9e2f12014c01100530184014c03d00530194014c063005300fc014c00300530084014c02900db016c036cd5700db339c036cd7100db33f4036cd8d00db3444036cd6d00db348c036cd5300db34cc6a14011802201b60018d4480230044036c03f1a690046031801180223492031c06500c7018c68a406580ca01b601e8cfe80cb0184032c06519d9018601d806180c2334201dccc9007700ec665405b9af6016e02d8d78801f003c036c00300db00fc036c01100db018c036c03d00db0194036cd8f00db3644036cd7900db35ec036c02100db35c4036c02900db355c036cd4500db34d4036cd2500db3454036ccff00db33ac02dccdd00b7301466f40299af600a66bc80299a9200a660e8d4a804335ec010cd790043357c010cc211ac1003e014800f80c6003e008800f8006003e01f800f807a003e030800f9aea003e6bb800f9abe003e6b0800f8042003e67f800f9a2a003e692800f9a6a003e6a2800f9aae003e6ac800f9a92003e6a5800f9a86003e699800f9a46003e688800f99fa003e007805b99a2016e673805b99ba016e66f805b8226016e3428bc2801f3324007c00f19950086032802180c20086675802199da008666f802199a200860108cca8053016c014c003005300fc014c0110053018c014c03d00530194014c06100530164014cd5b00533574014cd4900533514014cd3500533494014cd1300533454014cd07005333fc014cceb005333b4014ccdd0053334c014c02900db32d465d4063807a018e0398d00807b33d401ec03d19ed016e001805b80b6351a001cd390007000c69d405b807e016e02d8d36807f34a401fc03f1a55016e008805b80b6349a008c077002301cc008cd1700233464008cd0700233404008ccf50023004467b405b80b6018e03b8d1a80b7018c02dc05b1a09018e036806380c633ca036c07500db01b466d407580f201d603a8cc680f3438c03cd0e1196501de02d807780e6340a02dc06300b7016c678406380da018e0318cd880db01d4036c06d198901d68708075a1be32c2039c05b00e70194677405b80c6016e02d8cd680c701b4031c063198501b686f806da1ba32ba032c05b00cb018466a405b80c6016e02d8cc080c74374031d0db1959018602d806180b232fa02dd0db00b743646554059a1b2016686b8ca880af425c02bcbdb2121002e0058f5080ab002c7a7405380163d32028cf4b00172f4c7a240098012002e62d800a809f0024027cc590015001e004800798ae002a002c005000f314c003404d800a0136628800680970014025cc4f000d012600480499866002a001c0050007306400340018002000e6098002808f0004023cc11000501160008045981e000a01fc001007f3034001403d800200f660480028077000401dcc01000500e65ee803997aa2fb201bcbdb006f2f4c5f5403597aa00d65ee8be880672f4c019cbdb17cd00c6005803194520022017c00b005f2894004402d938e001a015c9c5000d009e4db8006804b262400340238c66001a010c5eb0005007e25f800880330d9c0004017831e000200ac0c50009004e04a80008023022c000400f80aa0002006c0490001) (q (ReplayFast.packedGroup 6 0xa01fc03b007d018e01d808a807b00f403140e9807a367201fc03d007d022e04580e88007000c6cc403f807e367a074c0031b3d012e07490c48013420c0044007800e41e2002c04b0009043e025903080033eac00040df9f56037a07ccfa901bd031e7be8f9281433dec7c9400b80163d8a044c0c7011102567568ec481273ab476340299cb600a2007c00f1c7d0236046809480c7018c049403f814235fa001c003007d011e65b8046809f32dc0274005800a40ca078c0052059000e0018d64807b000c01e40a180060282074d0b501d100268468008800f40fc003404b9fbe012a000cfc10001037e7df8000815b3ef405640dd9f7602b2055cfb90155036e7db80aa80173d0400540559e7a0152029cf3900a5014679a805081133c2404440879e0a021a042cf010109020e77e8082818f3b840a140b79dba0512057ced9028d02a676b8146814f3b540a840a59da60542014ce7300510206737808080ff39ac03f407d9cce01f2030ce6300c102766f2809c8137378404d40979bba025a04acdbd0129024e6dd8094812336dc04940659b66024201ec0650079022e045803c807f360401fc03f1ac5028601f8d66807700ec0874057a1a202ba023cca3008d013e6528046801302dc004c057018d001e00480078246001e0278007a08e001a025c04b0255001600281248097028406d400580960012050c0a12015012e02590088143028406f404b80960372050cfe70259012e7f2804a811304dc0784087827604ba042c13f0265020e0a780f8805300a409440818152052203fc0a7029901f6052815280c302840934003800601f201fc0610111000e01f800280c301fc043403f80c200fa03fc08500ff347403fc08300ff3384040404780fe011e0238cb880eb0f3c03ac07517ad023e327808e813f027c5e5417390a22f3a0b8c791179105be1088bc682db08245e3416b909e2f3a0b4c80f1799059e4068bcc82cb1f9c5e541638fca2f2a0b0c30117a1057e1838bd082bb0bfc5e8413182622f0a0adc7e1179505660c08bc482af0d5c5ec404180822f0203dc07b02af17e45e1415586f2116201dc03b19c5049e0938e8c82a7049c74741519dc63baa0a7cf0d1e2503e607c8f22829b049c7484149824e3a4a0a3cee31dd905167718eee82873b8c778413f9e1a3c5209dcf0d1e2d04de7868f18826703e4792412f81f23c9a025c04b1fe104b60258ff2824b0494810412b824a408a003c00720a1048e0919064801300248374129824e3a52078c0f91e5103a607890be8023004470740c7818e428205bc0b72155003e0078e2881a71dac069c75f0071023e5e1808f80f2023e32d808f81d2023e0358bc080ef034c0744075936201d61ea8bc280db0b1c036c8731799016e5e4805b8eb61e4202cc14d006501161e680e8807b00f46c1400f801e00460368011802201166f38dd6807b00f4022c021008b022c6c2403d80b600f601d803d99c600f601e804580ea01160308045807e0116001804580fa01160108d64807700ec022c059008b011c022cca5008b328c022c077008b32d4022cbf3196d004602280118022023e046808f9b2a023e6c9808f811e04a66d68129985236ba093cbc7024f3a1c093c2411d1103e609380f9979e03e607c812997a204a678e8129857e3c6a093c12702532f84094cf1d025321c478d40f99e3a03e607c8f1a824f3c74093c0fd1e35012e7f4804b80963faa092c125024f2f14093d01b024f102c80c4125a03604964f39018800f4124003c0072095048e82f812382264172004d0670013002483440f1a17203c685d80f181e2048e5988bce81e342ec078c0f12171031e84c80c7818e426a01bc03702470344091c4930a4504867a98121916a3d52071c10301c5047e4058bcc823b1ee408ec2491799046e86590cc8233050408cc14d016103960728bcc816f428c05bc0b72149045e0f1811783ea00da08acd5f022b19dc6b041138956044e5318bd682230fd4088c3ff0065043e01e8074821b3d4c086c8c51ea9042e22e810b88b2042e1e081048213199c084c675006903fe4998bd881f303fc07c410797b2041e1ab810797fe0d72082c417020b1074019410383da040e0ef803681ff0b5407fc85b179d03f616680fd85be03f65e880f990c62f3207bcbd101ef0b1418040f586a62f62079c42317c503c659480f18b0a2f82077c23b178d03b65ec80ed862e0d4a075c179178903a60938bc281cf2f1c073c4a50415039616680e5857a039606780e58f662f3a071c20b178d03860e980e183aa034206ec0dd1ff9037e06e8ffe809f013c82d40dd9fea03760268ff6809f414c027c04f20a903063b180c0800b001480a40db800a405a06cd02501b3109481340d7a0f6035e278907c81ab0af418140d189ca034626e8036819f21345e740cd8c92033632f8034819714ac065cc350a4903261bc845c800b4034002c005201d031e56f8bca818b0b1418440c39796030e56880c390461f92060c75b007102fe5e580bf8f661f9a05ec9ad017b26cc05ecbd7017b0e0422c409f8f661f9a04cc09f013302645f140bb953602ee26a8bd88047008c01a40b997a202e611d80b9860202e661d82fe816f2bbc05bcae7016f2f3405bc55117c102d639d80b58e6600e2059cbcf01672cbc059c6bf109902c61e180b1876e) (ReplayFast.packedGroup 6 0x676080018126000604480018016000671680019c4a000671c80019ca2000603f80019d4a000675e8001816e0006043800180aa00067b08001818e000604b80019c6a0006726800180fa000675080019d7200060578001810a000602980019ebe00067bc80019f1e00065e3800180c20006041800180a200067ae80019eea00067c580019f4e00060008005800a02867b780a1826a02867c380aa80c3018c0304005807600160088005801e001609b8005807e00160318005812a001672a80058102001675480059d82001604480058016001605080059c5a001671280059c720016728800580fe001675280059d7a001605b8005810e001602a80059ec200167bb80059f1e001606f8005978e001604b80059c6a0016726800580fa001675080059d7200160578005810a001602980059ebe00167b980059f1600167d3800581ba001600280a59fb2029606d80a59f4602967c380a59ede02967ae80a580a202960418061814a018605380619d92018603080bd81f602f605e80e881e32234095400f8022003e72e800e802300ec008ce2d0021018e0808bca807f044401fcbd7007f018c01fc03f17b100ee01d8dd6807f043401fc03f1781013e5e5804f8f6601ba023cf8b008f3dbc023cfa7008f3e1c023c00101e10076023801d803a013a075c40301d504be35f8bce815b3de4056cf8f015b3e44056cf7f015b04fc7b940ab9f4202ae7ce80ab815a02ae055812e826f3f4c09bc3851fa104ae0368160823b04745e4407780ee2f0a060cbcf01833bcc060c007025500b65e7802d818200b607c802d805a05ca091cbc302470f4403b4031979e00c60188123965a03e2090cbcd02431a0408f410384760572014c111005100460088e3c807700ec081411d8e7a2f2a071c0e3178d016e02d8bc880df01bc5e540e581ee039607281608223018c088c12117b1009608e802584862f42011c0250047008c0b440eb81d62f12087c4dd021f132406540f19f4603c605680f181e204da04ccbc501332f8c04cc099024503ce29180f388ba03ce27780f389da03ca058c10f01630444058c45901631174058c417016104de09b813b828604be7ec800480b3050402c4123827a0562078c0db01e302ac078c1351f3903ae0ac80eb984e03aa068cb2d016900960b38025804a05a200dcbc10037011c00dc01b009d026e04d8122800f3914003c7651c8500167ed8005800a001e0788006811b2f3407b4049951a012654e8049978e012611d804982760126046804996b201265d78049973601265d8804981960126290804997c201260898049893601260688049809204be09781478292051e0a3814b80ea052e22d814b8b7e05820a3c1471631052611d814995d605265e680f6828f2f1c0a3c23b028f03dc0a3cbcd028f205c5e5414587e2051620b845c82772a6409dc37917b1018e09d806380c62f02003d03b000d01de0358076816b2f2c05ac0b50071040674b81019d32040608081458f7e2f3a05ac0b5028b1eec0b2408d8476023209bd087026f035c00441299ece04a646a8f64821f0edc087c41d08b5034e5e780d38f6602ca05dc40301d50276058809d820a02761f8845c80e3133c038c4990a4100a609480298176034a007c00f0051000e0388002804301c40104097821e025a01dc03b0139022e038808a800b04a400240bd821e02f2003c0bb000d03c609480f08247043c7044103821e382a008c0111c4d01be327806f902a058a00ccbc7003301bc091400d801a006600c8be2811b12942904073856201ce0818bca801f0044007ce2d001d00ee038803b807601ce6d780739b5a01ce039808c826b3eb409ac1371f5d04a6800812980ea400a05dd073017702ec83840118022043e0878129978204a65e381299c0204a60eb8dfe821f2f24087ce01021f1d046ff407180e22f1a046c08b0119018e0948063826a2f5a019cd5f006700cc6b0403f9ea600fe18a8f548043018c010c021007d03f6201815481f32f3c07cc0c102d501b607e806c81a73de4069cf8f01a73e94069c0dd01a7037c069cfdb01a7043c069c0f901a7001c069cf5d01a740ec069c05101a703c4069c08301a73f64069c0a501a7036c069ceb901a73e84069cea101a73e2c069c07d01a73dcc069ce4d01a73d9c069cf6501a7236406941439fa6050e1c28fd0827f3d9c09fcc451ec904ee7a9813b86363d52095c08302573934095c0a5025704ac75c41379f3204de6248f96826b3d4c09ac8bd1ea904ce39c8bc0809b013401a412f950204be549803880db01b45f0412d9c2e04b608b8e14825701f475041299ea604a61878f54823b1eac5e441038c9e2f12069ce4501a7034c72140e397ee038e0ea80e280e33374038c07119bd040674b8101823a3a6207dce1701f707bc70a4033820200ce07d803280b705c402dc05b020504966ca81258296364a00bc017024b04d4092412794ae049e5758b1882071d8c01c40f99ef203e67ba80f981f2040e7c781039f16040e7d281039f42040e06e810381b6040e7ed81039fb2040e087810381e2040e81d800680f72f1c03dc10302dd01c6038807b80f62f02092c0b108bd048e254816c814f3ad4053406180c23a72074ce311c9102f67028e1a812f3814710406580ca025a01ec9a7017900ee01d803c811700ec07440038076))) (q (ReplayFast.packedGroup 6 0x2f2a008cbcb002300445e340018c9e0002009cbcb0027030c009c06f000300045e2401180ee04ca001c65b0005003e576800f93262c62006cbb117a1002e3d9816280132cbc5b64007814a2f42002c02f0061000e5e580038e72000e568815a80031954000cbc1000300ac000cbd90003028c000c64f000301e4000c00d00030004001c073017500065d68001a10e000600b8001a18200060068001a15a000632a800197820006015800197b2000605180019f5e000632780019b5e000663880018cb20006322800180f200065d88001973600065d780019e5a00065f08001a06a000602b800181ae000607580018806000606c800186f2000608d800182b200060648001979e000677980019792000672e8001828a000602580018846000600380018092000675880018012000600780019efe0006005800181da00060838001809a00060028001820a000600980018116000600d8001802a00060488001800600060328001807e0002007c403001f0324007c421001f108c007c0fd001f2f04007c0a3001f0564007c379001f0c34007c10b001f0054007c13d001f0104007c069001f017c007c335001f0264007c23901e5002e264800b899e002e856800ba182002e02b800b8236002e025800b8806002e01e800b86f2002e5f0800b81b2002e5e3800b9efe002e5eb800b9e5a002e779800b9d62002e007800b979e002e003800b8022002e040800b8126002e760800b8112002e005801d81ae0076843801d80120076568801d84760076096801d806e007601d801d803a007e010801f8122007e032801f9c3e007e71d801f9ca2007e03f801f812e007e75e801f816e007e043801f80aa007e03e801f818e007e00f8023979a008e7648023824e008e04f80238152008e71680238e76008e04280239c6a008e06880238052008e029802380c6008e5b680239f32008e041802380a2008e05680238142008e01380239eea008e0238034803f0b14052400d97a22ec2000cbc100032f1c000c001001b032c006cf65001b13bc006c0e10019005e00b801f8086007e02c801f80da007e32a801f9782007e015801f97b2007e051801f98e2007e327801f8cb2007e322801f80f2007e075801f8806007e5e7801f9792007e0ac801f973a007e5f0801f858a007e5e6801f8f66007e069801f806a007e04a801f803e008e05580be803f01e400fc64f003f00ac00fcbd9003f195400fcbc1003f028c00fcc99003f2f2400fc0eb003f2f3c00fcc71003f196400fc645003f1f7c00fcadb003f2d6c00fcb45003f009402d401780b2005e021801780da005e32a80179782005e015801797b2005e051801798e2005e32780178cb2005e03c801781d6005e20180178176005e1bc801782b2005e5e7801785de005e0388017802e007e5cf801f97c2007e162801f979a007e3d9801f81a6007e011801f978e007e019801f894a026a00bcbd9002f2f0400bc0a3002f03ac00bc0bb002f0bbc00bc403002f056400bc06d002f03f400bc119002f005c00fc01f17c1005e5e080178146005e05d801785de005e00b8bc6803f2f6400fc403003f2f3c00fc379003f2f0400fc0a3003f2c9c00fc0cf003f1ecc00fcbcd003f2f1c00fc4a5003d01665e88bb08087010c02ccbc700b308ec02cc1611761010e5e88bb0802f129400bcbc1002f028c00bc0fd002f100c00bc379002f0f0c00bc09d002f056400bc523002f005400bc0e1002f13bc00bc043002f019c00bc159002f005c02ccbc100b3117402cc0b100b3108402cc01500b3026402cc05d0085007e5ec801f80b2007e0ab801f8a4e007e07a801f803e018618c807a80b3132402cc4cf00f500ae5e3802b976200ae0158059814e01661588102803b00745e0404d9b26013602c804d80c2013203dc0e300f5029e5e88bb0805700ac5684029810a00a601480a780a6020a023cbd7008f3dfc023c129008d029611d8160805700ac052cc71014b1964052c645014b029c052c0a5015f2f845cd40a5855602965e780a59792029654c80a5814a02be01a80af855602be5e780af979202be54c80af814a02be5e380af847602be5d880af81ee02be0b080af979a02be03680af817e02be3d980af812a02ae39d80ab806202d202ccd9500b301646c940a797a22ec2015c0a7005700ac055c23b178d00ae0ae802b95a200ae053802b98e200ae32c802b8c8a00ae5d0802b97c200ae01580ab818a02ae5e680ab815602be5e780af814a02be42a80af8f6602be01a80af821202be08f8aec81572f84055c0a701570af418440a797a22ec2006c043001b019c00640178272005a04dc11701372f1c04dc16f01372fdc073402b95322f22012cb9d004b2f84012cbb5004b0094015cac5005703c4015c0f700570394015c16b005703e4015c77b0057026c015c0b3005700ac053c0ff014f028c053c40302b1029659780a5939a2db204dc035012b2f3404ac109012b2be408f406380c60302032cdd7013500a60318029826e00a201fcdd700c9002e01f800a801f003c04ac0630129028601f8f5c8023004472a409780c63a92049c0631d51020e01f8f5e80fb00fc7b0403b8076388a030cd9500c30494097403386f2043a002c115000b00cc5e64001807600060078001802200060318001807e000609b80019caa000604080019d52) (q (ReplayFast.packedGroup 4 0x1e5e68007858a001e5e3800797a2001e11d8160800b2f2c002c7b3000b058c002c079000b005c002c739000b2f04002cbc7000b01ac002c005000f006c5eb4005976200165e8800581de00165e580058f6600160b180058e7200165e08005978e001603580059762001639d8005823a0016008800582da00160898005800e00165e580058f6600160b18005976200165e88005801e001600a8005803200160788005800a00b200fcbc7003f2ec400fc2c5003f08ec0b04009976200265e8800997920026024800880232f44008c2ad0021004e40b808c80133274004c013001100765e1801d97960076000801d979600763d980c2803701145e1400580ea00161e68005824e2f5a001c003000900660478004802f013c0024015819a0012009c9d10009001e002800787a2023a002cbc5000b2f1c002cbb1000b2f44002cb9b000b2f84002c005000d00465e88011857a057a006cbcd001b2bb40904005858a001615e8005800a00365e5800d979a00365e7800d8f66003640b800d95a20592002cbcd000b0034002cbcb000b2f3c002c7b3000b2f1c002cad1000b205c002c23b000b0474002cbc9000b1cec002c739000b1ccc002cbc1000b03c4002c019000b004c002c00500232f5c008c011002b048c00ac039002b01d409340038006) (ReplayFast.packedGroup 3 0x4001cbe1173500060008003800a2f22000cbcb00032e6c000cbe100032ec4000cbc700032f44000c23b0003004c000c0b9000303dc000cbcf00032f24000c00300032f04000cbcd00032f2c000cad100032f1c000cbb100032f44000c23b00030024000c01d00031ecc000c00700030054000c0f1000301ac000c00d000301e4000c001026100165d88005978e00165e88005847600160078005979e0016005800581ee00160028bcc801f2f44007c2ad01a9002e5e58ad0800b2f2c002c817000b001404f400780162f2a002cbb1000b2f44002c005000f2f0c003c017000f2f3400f4005976200165e88005800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x22200000000000000100001000000000100020002000000000110100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22200000000000000100001000000000100020002000000000110100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x22200000000000000100001000000000100020002000000000110100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 52, 56, 97, 113, 128, 168, 188, 249, 253, 257] 0x22200000000000000100001000000000100020002000000000110100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

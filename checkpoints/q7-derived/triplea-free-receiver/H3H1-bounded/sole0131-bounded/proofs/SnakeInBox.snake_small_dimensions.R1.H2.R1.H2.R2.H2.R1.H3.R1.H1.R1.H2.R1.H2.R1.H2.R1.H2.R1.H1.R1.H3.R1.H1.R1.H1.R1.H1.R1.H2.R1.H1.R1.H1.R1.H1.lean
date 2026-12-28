import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x70060)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c4584b)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2b452825) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x1822f4588ad)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c23746689d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc21741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e22c4380f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb45612c0)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a24446885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x2023e4788e9)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x16a2cc51893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c808)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1822fc5e841)) (.fork (leaf 0x1c61ac31823) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464899)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x790da1ac35061092)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x19626c4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1131c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1161f5)) (.fork (leaf 0x1c629c528a3) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14a23444885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x19231c24847)) (.fork (leaf 0x1e230458891) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b635469853)) (.fork (leaf 0x10a177) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb7567236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b458871)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12223c0880f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2344280d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6e861)) (.fork (leaf 0x15226444885) (leaf 0x130830))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x5a034)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xbc5712e0)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13e2744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10817b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7f07e)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12581a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e46c879)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xd219424829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14621c42883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1e238468851)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d2394648a9)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb65652c8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b474871)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x6a0940a805)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15a29451885) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x13222443885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15229444885)) (.fork (leaf 0x17a2d4598a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4c018)) (.fork (leaf 0x1762ac4582b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xbb56f2dc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 3 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822f458841)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23846c899)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf35df258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2a04c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e2a453827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1ae32463887)) (.fork (leaf 0x1d21e434829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c49853)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c458871)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe218428849) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xf21dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11a804)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16a2a452825) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15226448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x43)) (.fork (leaf 0x1da2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11d80a)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc057923a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x10714b) (leaf 0xf3)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1a23346588d)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a29442825) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3103205409011221842008) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4608b1)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c234464851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a444829) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22444788d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb55632c4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432835) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1622a4538a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc7c8f7)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15229451885) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x116201)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbad6e238)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 3 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc76871)) (.fork (leaf 0x1762744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2a453887) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a23445885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18a29444885) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe21a428849)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc3a859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424847) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15e23c1780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d22a453829) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16a2a452885) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8d9)) (.fork (leaf 0x13222442809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452835) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xbd5732e4)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0x10c17b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15229c51827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21c434829) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1131d1)) (.fork (leaf 0x105177) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c476871)) (.fork (leaf 0x17a2744d81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd212414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x105175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc778df)) (.fork (leaf 0x1622a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718a7)) (.fork (leaf 0x13a2344280d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226444887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x54028)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xbbd702de)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x20230458841)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e29c51827) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x108609264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023e4708d9)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e4788c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xb9d6c2d6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c24829) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x16e25c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12789e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15229444829) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1d239c648a9)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb3d60234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b452885) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x64048)) (.fork (leaf 0x1da2b45582d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbe57523a)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605009912c25044018) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64899)) (.fork (leaf 0x10317b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x73)) (.fork (leaf 0x1622b45282d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1da344668cb)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x104e02262))) (.fork (.fork (leaf 0x104159) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23744e85d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1c628c31823)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c234464891)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xb4d622c2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768e9)) (.fork (leaf 0x17626c4581b) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc788ef)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d2364648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d62b45582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11c888)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1da3746688d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15e2a453827) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d639c71863)) (.fork (leaf 0x13a23445885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c5)) (.fork (leaf 0x1d21c434849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18a23444885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc216428849)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21dc3a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a454869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7d68236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21c434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x15229c44829) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb255d2b8)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2a452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19226444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x115623444))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbcd722e2)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1c619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10a17b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1da2c45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1a23346288d)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23a46c879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13623c4688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21c434849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1151dd)) (.fork (leaf 0x14622c42883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822c454891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a626c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52829) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a27446885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb0559232)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a29451885) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x15222443885) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x17a2d459835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b817) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbbd70238)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 0 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x2023045e841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a453827) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023c4708d1)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c237c6785f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0x129822))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762b45588b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49887) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xb956b2d4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19231442845)) (.fork (leaf 0xf21a433829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1a624c29813)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c4380f) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11a884)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a452885) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023846e861)) (.fork (leaf 0x19226448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11d88a)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7c078)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e21c434851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e474879)) (.fork (leaf 0x1ca2d452885) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x400708de1b836050060)) (.fork (leaf 0x110189) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e238468891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb5d642c6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x17a2744d88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x119802)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x19231444849)) (.fork (leaf 0xfe1c43786b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1d638c35863)) (.fork (leaf 0x1762dc59833) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x42004)) (.fork (leaf 0x1762ac5182b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbb56f238)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045e8b1)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1c236464899)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1201c02803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d638c51863)) (.fork (leaf 0x19a23445885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19e32463847)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62cc538a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf21a42c849)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43b875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc788c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10915f) (leaf 0xb85692d0)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa32462845)) (.fork (leaf 0xe21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb355f2bc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a444885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x60040)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x114197) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xbdd742e6)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x114a27)) (.fork (leaf 0x13a26c4988b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da374668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d639471863)) (.fork (leaf 0x15626c4788b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc608bf)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e438869) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1141f5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11a22442883) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xa213424845)) (.fork (leaf 0x1e22c454891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11b886)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19a32462885)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d81d) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e22c0780b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1e43b867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2b446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15a2a452885) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023846f8dd)) (.fork (leaf 0x13224444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2cc52835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x5602c)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbc571238)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc68871)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f236464899)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1da394718c5)) (.fork (leaf 0x13a24446885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc708df)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762d459833) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xba56d2d8)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa33462885)) (.fork (leaf 0xf21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023846c861)) (.fork (leaf 0x1922a44c889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x6604c)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbed7623a)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x336c15cc25719b9007e00f82b99996336200fc24f003f007c664424f9976093e1278cbc803f007c15cc2a10573004c15cccb7057332e415ccca10573328c15ccc4f0573315c15ccc7305730aac15ccc9b05673224159cb3f19150aae63c8c8480270a84009c01318b90a8615082ab8532311a150c2a10557092461b42a185260a861508c26803f0a4400f429385220a4e1498c1485230a44155c23918010a4614882ab846e0aae14582ab97d60aae5f682ab97c20aae5f182ab97a60aae5df82ab97720aae5908bba803f007c155c29305570a84155c01305570a64155c2490557327c155cc7905573214155cc150557309c155cc370557311c155cc5d055731cc155cc4f18ad004e00982ab85323122009c0130557092461c40138542004e0098c2885430a4c150c2ab18310a4e14982a18472300a149c29105270a845f84291846e0a461498bd4846f2f3411bc237179d007e00f829198f2321a00fc01f05230aac148c01305230a64148c249052308e4148cc75052331dc148cc6505230a44159cc0305673064159cc29056730e4159cc490567313c62d429185420a46149829197de0a465f8829197c60a465ea8291815a2f3a00fc291003f0a6400fc249003f004c00fc2ab003f08e400fc2a1003f0a4c00fc28b003f317c00fcc61003f313400fcc49003f30e400fcc29003f305c00fcc19003f302c00fcc03003f2fbc00fcbf1003f2f8400fcbd7003f007c159cbb9177d0aae11c82ab8566301211ccbf9047308e45fd429185320a461488c4a853330f414cc003187d0a461248291852230ea124cc2d04930924617429180260a461488c2a80270aec009c2b30027306c009cc1d0027302c009cc0500272fe4009c01317f50a4614882998576307a148c29905230a44604429985560a6614c8bf685570ae4155c2ab17bd0ae615e82b985722f2a15ecf97057b3e545db42bb85220aee1598c0685230a64148c29117e90a66155829985322f72155c2b905570aac5e442b99f2a0ae67c98bb485670a44159c2a117e50a4614c829185222f6a14cc2ab05330a645e342ab9f260aae7c88bb285430a44150c29317b10a4614c829185222f1214ccf9105333e3c5d8429385220a4e1458bc285233e3c148cf8d175d0a2e7c6828b9f162eb2141c2831ead0a167aa828396063d4a005c00b1c7109f60058e3684f7002c71a426f801638ca136ce3100172be471640098012002e5b3800a84cf0024133cb650015001e004800796c6002a002c005000f2d7c0034265800a09965ae800684b3001412ccb5b000d095e00482579686002a001c00500072cec00340018002000e59b800284ab000412acb350005093e000824f9666000a124c00104932cc40014239800208e65978002846f000411bcb2b000508ce582823395f62c52114cb0304532be4589422795f6089e5828b10844b2be4112cb03161d08364f3800a8417278c005420993be002a103c9db001508164d8800a840326bc00541fd935a002a0fdc9a7001507e64d2800a83ef268400541f3933e002a0efc99d001507764cc800a83b7002c0edc9970011076600581d9932a00220ebc00b03af264c00441d5801607564c8800883a3002c0e8c98f0011071600581c5931a00220e0c935000d06f64988006837724bc00341b7925a001a0dac92b000d06be4948006834f249400341a591f2001a0d1c8f7000d06864798006832f23c4003419191de001a0c7c8ed000d06364758006831323a4003418791ca001a0c0c8e3000d055647080068277237c003413991b6001a09bc007026f23640024135800e04d646b80048267001c099c8d5000904c6003813191a60012097c007025f2344002412d800e04b64678004825722a40014129914e000a092c8a50005048e4518002823f2284001411d8e6a000a08dc733000504663988002822f1cbc00141158e5a000a089c72b000504463948002821f1c9c001410d8cae002a085c655001504263278002820f193400141058c96000a081c64900050406322800281fb175400340fb8ba6001a078c5d1000d03a62e7800681cb173400340e38b96001a06cc5c70005035e2e2800281a7170c00140d1800603462e08000819f164400140cb8b1e000a064c58d000503162c58002816b159c00140b38aca000a058c563000502be2b08002815b157c00140ab88ca0022054c4630011029e2308008814b117c00440a388ba0022050c45b0011027e2178008813b10b4004409b8856002204cc4290011025e2138008812b1094004409388460022048c41f0011023e20e8008811b1054004408b8012022e208800a80f7002403dc40f001501e60048079881a002a03bc00900ef10240054075801201d6203800a80e70e4c0024071871e0012037c389000901b61b5800480d70d9c002406986ba0012033c35b0009019600280658692001a031c00500c70d1c0034061863a000202fc1d70001017609c800880b704dc0044059826a002202bc133001101560988008809704bc0044049825a0022023c12b0011011609480088083043c000403f820e000201ec0b3000900ee05880048073029c0024037813a000201ac09b000100ce00080338126000a012c001004b023c001401d8002007604680028037000400dc08b0005004e0308000802300e4000400f806e0002006c0350001) (ReplayFast.packedGroup 6 0x11fe0a581c688fb0ecc23ec3af08fb2c0423ec98108f322e457f447795da11de0ad847782be11de57384738ae21b1a238c7e308e31d24414446d95de11b60a5846b80fa071a234c2a706191196483846591f6089a231c63d15d511860e38aee81ef03dc575445f838e2bba0ecc1d908bf071422fc47b08bf10bc584445d95e611763a9845d900a1eba174c2e915f9116e575845b8c7a116e5b9864088b327fc22cc9fb046511565808455930211564c18455927e11564aa8226885f281c217ca09046510b61cd842d89f61452215c60b08571854586442984d20a7a1bdc68b06f5109e2cc84278b462c32212c8c1084b2314244442395ee108e57084238e92207a210cb0108432604210cb9f131106565768195889a065220fcae7083f16ac20ec82f0aad106e279851888330cc42444417829e105e33c8aec882b2bcc20acaf5082b1d4c20ac34b082b1b743e644038736100a207c149081d104e13c841384d2104e1e884138ea62bd2208c19515d9103e0a7877a881b0f4c248440b95de102e4fb840b8e921c62204c1410813055c1e9434b95e60d2e1a587ae880f2bb4203c195080f0234203c4370451101633a8784880713c428d4401960e100656782c0857f2c1c15fcad1057d0ffe57683ff8d1e0ffe39c86cc87fb2b441fecadb07fb2c241fdc3d3092500ae573802b964e00ae0158ae687f32bf41fcc82f07f315dc1fcc9d507f322c443443f795d60fde4a0863687df0fbc76b43ed87da3c9a1fac3ef1db10fce1f78eda87e30fb479443ef9da60fbe1328ed487db3c8c1f6c2671e490fae27d851687431b741d043e995ee0fa656883e996120fa6138829e87cf09c41f3caf307cf09c41f3c26907cf09e41f3caf507cf1d4c3d643c387863baa1f2c3c31dd90f8e1e18eee87c33d041f0c47b1e85083e1078af087bf18dc57543dd89e214521edcaf707b72b441edcb0907b709a414f43d795b20f5e58483d789e614621eac00708350f4e23783d388ce08a21e8c7cb15e908fe11f8af2879f251c1e7c3b115fd0f26578820e81c3186c070c0e115e90f1e40f8af6878b1d040ce42ef85de2bf20c1c6990307060c57943c39dce0f0e0028ee886a71b9c1a943c1888a106a1dfc27105450ef657783bd8152073a1ddc4590777274c57643b995262c1a1dbc941076f250c18643b592ae089a1d4c93b0753251411341199612046656581199592046608c812b82562c321d3c1a5074f17a41d3c1a1074b2bcc1d2c27107472b2458443a18daa08ca1cfc07d15cd0e665488399974a2a321cbc753072f1f643c1439595a20e5648c8a9287272c241c9cac5072706ec565404595da01160c98045832a01160228391813208a21c7c90f071f2404113438d867e12221c5c0a509210e264ff838994120e262268490870f06841134385929e089a1c1caf307071d541c1c69d0f5d0e06579838192260e06482837d844e0df63ab837d8bba1eb21a5c34b06f71a5c11943778dae0dde370823286eb2c041bac94f06eb24e44c34371918a2c021b7ca6106df29641b7caf306df1314584436b87660dae1d7836b93020da64588afe86cf11341b3c44f06cf2bb41b3c57f0d8d0d961d8851086c719fc1b1c66704650d864c18b0086bf19c41afc6610465058e577816382c6071a1aec4f506bb2a84584435b95de0d6e0e7835983520d660d8822886af2ba41abc5dd0c010d562a18b0886a71bac1a9c1ad06a708cc1a8c26704510d3e10a8af080a72ba4029c0530bf50d362a08b0886972bcc1a5c68b06971d543d7434991820d2615d834986e62bf21a3c81f15ed0d1656d8b0085e70bcc57e4343853e2bda1a0cf891f3100060008eb286770004758433980023aba19bc0011d59095612a8d6e866709546b6432f84aa35aa196c2551ad10cae12a8d66865309546b2401f803e33ea15cc2b919cd0c9e15c8ce4864b0ae4671432385723382190c2b919bd093e1278cc6863f093c662431d849e330a18dc24f19810c661278cbe8027004c65a4317802632ca149c29319310c561498c9685230a44637430b852231b2182cc4f18a50c0e6278c5085330a6462142f585323102124c24918650bc61248c30811302246114085810a3042176c085181d08e611c8bfe85d708e45fe4237846e2f4a173c23717a10a2e1458bc085cb0a2c5df42e39f162eaa170cb0514990b7657d884885af2c0c28042d59606132210cc21915e10b4e2b882d38b0200c60188ae685a31d4c168c75f059f08f457942cd95e20b363f282cd8cda1dea164caf1059309c4164c26905932bcc164caf505931d4c164c7db0f010b1657482c58afe17ea161c43f058710cc161c229058713e428c419d833a2bb2160cb07057f295c54742bd8d1a0af634d823285772bf415dc8b90577232415dcaff05770a9c17442ab8292071a150c46d054311d411440019d5200060008eaa84ab358412ac2551ac5004e1498013993a004e00982aa85270a44149c2a10525004e1508013802631ca148cc4f05230a4462a42a185220a861508c58852731c4149cc7919050a46148829385323112148c2910527092461a429181120a461498c2481130214044c291182502166058085981a0206040808595d602162d680858b6a02165738085810a2bba040c0810113022415dcae7057716c4577401f8572007e00f8ce88573)) (q (ReplayFast.packedGroup 6 0x3762344cdf51bf91a1e6fa8dfe8d0737d4700467b8b2a383233cc5951c1d19de2c98ece8cd7164c76846698b223bda333c5911df119962c78f208cc71634798465f8b163ce232ecd711af9196e2ca8e108cb316247bb4013802633e232bcf591ebd19560bf8f66803f007c68946538dc6194e36c8232896b04fc25ac15304510dbe25a836f86de2c1a2a5c4f30a3115262a585498a922c32328caef0ca3021c0e3464f8cea193e336864f95ce193e577864f80fa058a326caf10c9b03041a7464b9612192e0c4864b831a2b22273c4e7160d192634386498cd608ca323cb010c8b245c574439f95de0e7e33c839f8cea0e7e1cf81c68c872484574464195da19064e686418e9a1b1a272caeb09cb0204272c5af09c918e60a88ae68c6b15c4573462f8af218be2b68b0c8c4f295c58446218102188604386368c2f020430bc5a90c2f12f457341cb83962bba25bc4b709d9183607d82268c0b2bb4302c1930c0b054c02245ff84c60a7a2fec9cd0bfb27642444587828e161a135c26304d709ac2fecb090bfb2bcc2feca57159117ae08582328bab2bc42eac7850bab10142eac66d0bab058c5734525961214962798af48937126c292c5251599174e29185d39612174e13983ba8ba302a411445cf81c6173e07483d08b9b2bcc2e6c7650b9b17743d645cb8792172e024834e88e711cc57645c9817208922e3c7530f0912f645c84bd897a17161538afe8b8718442e1c619044d17060a285c18392170602d802c8b7f07a42dfc143042d15662ac8ae684e709cc2dfc80f15e516f658385bd88ae138a17dc67305f719b410742f785ee0bee17d8b0a8b771e1457845b595ce16d601385b5963200b22d8c5710b6315d42d8caed0b6305240c945ad82b616b605d83c88b4f1c64577459f95de167e36a8720862f2b9c18bc15b04350b962fd8ae8857322f415cc8b909110a2e574828b8bf60a2e302828b920a0a2e489828a8473273411cc2390573064c576428b81c6089a06ec0dd0449093e63c8c80803f007c009c2b90027004c127cccb19ad08de11b824f8516093e171824f9752093e5d3824f85ca093e5dc824f96362eea009c24f0027004c18bc315062f322c18bcc89062f0c5c2cfcca10b3f2cfc65145958b2a167e57a859f8b3e169e57b85a79c0a169e1358e028b2b16542d3cb090b4f38142d3c8091c05167e702859f8986380a2cace050b2b09e470145939d92164e12c8eca8b2316442c9caeb0b273bc42c9c3b31de516467798591879e3bc22c7cf1b0b1f001c78e458d9e5a16362278f2a8b173ccc2c5c0091e6916262c4858b95ea162e7b9858b86ba3dc22c4cf730b1312847b8417f9ec205fe7b1817f82fe156e24d8b0882ff05fc2adc55b160d08560f08214891708a4245c3d3091710dc245458783d2084226dc3d306a90d36577834d89120d360e7834d891a0d36046834d8286136a0bdc36f02f7295c1a6417382f605ce0b98b0a8b0b38ec2c2c8311c7915f6726857d9c9e15f642f857d90ae2c322bdc44302d515ae33686c68acf295c1dc456582b60722241c48302ed158e3d68af285370a6c57b440f95ea103e3f3840e8ac32bbc2b0c4ff08a5157e274855f89660eea0fac75903eb07d4579455b9ec2156e25a8f628aaf2b9c2a9c1450aa705841e945518f0a2bc22a7cf811f05153625984e8881f1d4c1e8425f8292097e2078af082ff3d840bfc36f1ec505b612f8af482d305b40b4c169161505be0b7817f82fe08a22a3c1cf15dd14de29b8b088a8b318c2a2c5eb18c9150e2468543811e12222a0ccfd0a831a6467f44d78d2a2c32229caef08a7135c0e7444f889e114e2298541960e15064eb8afc8a7f155c573453b84d214ee131853b84d614ee584853b95e614de52b853287772c241ddc49b0a6508e64e7823987762c1a042c239010914ce5658b088a5f15c42ab452195e214860a482168a1f38ec287c8451c79140628084fc8a1b1774286c5e9044d142e5668b088a1329541dc450783962bba280caff0a032db444f44ff8dd613fe0d98af489fb226457f44f5958e2c22272c0f709c302f457344c58bfa2ba2261c4c50985137e57684df8cde137e2bb86c689bb123426ec48909bb028426dc08f04511366460898089af2bbc26bcb25039513564ec84d5939a1242269c7ed09a71fd4269caf509a7078457944cb8f5e2bca10bc21715e1132603e84c9828a071a1b3caed06cf15fc1b3c9d50d8d05de225817786ce2bf20b5c17702d705ac11444c795e2131e0f08216898b0a04262c7ef15e90a1e2fd828780a60a1e2c18afc84f309e4143c287098b2bdc261c7f715e5130658384c1959e130652a8a96897f240c25fc911044d037e06f84bf81c208920bacb0102eb26140bac189130105c60b8817582ea2c2a24dc49b097f2994579423d95e608f60fa823c897b22e425ec8c9095b0c3457f44ab95ce12ae01684ab85de12ae02b84ab813e08a2254c1850451129e3208aea894b2ba4252c57f094b247c2fd43c1855e0f02251c081094701f4251c08309470fdc57f44a1893e128627f8b08893f2a8424fc4fd15e90c3e1878afe893b2a54583449b86de126e25e8b0681ff03fc57544998c0a2ba224bca8d160d121e1b98b06847708ec579448589ca2c1a241c66d15d909763a9825d8eb2097612e8af489032bbc240c14b038d) (ReplayFast.packedGroup 6 0xccc36847c386663c12000ce9300011a8e74986a28f7b3a4435146e59cca39ea371ce631cf51a367328e7c8017002c72546698d1a392a195c669065519ee334867a8ccf199c33d46e19b2e36ba36ccd951b5d16466ca8db084ab351412a43ed9a8a164200fc01f1a590c7e00f8d2a862b0c5418f429385260fb236bc31507d902260448c7e8d733dfc7c142e397760b8a142cbbb05090f0e1e18f3c865f0cbc35c46d1865e3c1a361c32f1e010cb61968efe8d730cb47814089811231a2127c089049d19667b786588b133db42c442839ea20a0a35acf4f050505fe7a6817e87c73c541f146ab9e260f8a199cec10665000675380008d473a94000433b9d460cea350cea106750ce674f83388d373a7419c43379d360cda348ce99066d002e715800a8d1b38a4005427d9c4e09f2344ce2504f909ee711827a8d0f388413d426f9c3e09ba341ce1d04dd09b670c826c865737cc195467b9be20caa194cdef065119e66f68328864337ac19046779bd20c8218ccde7063119ae6f28318860b378418246699b961a32333cdc90d1919966e386908cc73714348465f9b861a6a32ecdc10d35196e6df86d08caf36f43684237846e1b5a32acdb90dad08de6dd8237846e36722cacda1046f08dc6c14593846e361a12acd5d04a916466af82548607356c181458f9ab20c0a17acd5705e916366aa82f485e3354c178458b9aa20bc2176c58b05d90bae6a682ec846f08dc175458b9a9e08de11b8d3287eb34dc11bc2371a310fce68e8237846e34021f8cd05046f08dc67743ef846e33ca193ccd5064d0c96669832486470fbc19142e7999e0c8a11bc23705cd0fbe11b8cd0863f32c418f43ed995e0c7a18eccad06390c6e655831c86170c2c18d4299994e0c6a11bc23705310c2e6548237846e3232148c2371921093e148824e84930c2c127423798fa08de1248c66810b08dc04243e58dca02121a0cf8706810b8e5d382e2850b2ea41714283850619520bfc28502fd0a0e1418656850b0a1435543e387c6197a1e1c3c30b150f8e1f1866287870f0c2c643e387c60fc21e1c3c307d90f8e78c866487873c5c2c743338666199a197c32f0cd10cb6196859086670ccc1f1432f865e0f92196c32d07850cce1998ee4865f0cbc771432d865a3b82199c33307e50cbe19783f4865b0cb41f743339d8e19aa197cec50ced0cb6761859286571a0c32d43298d0e19e2190c6890cf50c6635c86b4860b1b0c2ca425584aa1972181c3330d410bd619786a285e30cb436c42ed86561b82175c6e305d7352c19442e7999a0c8214ccca506310226044830484930924181408981120a62124c2e705e90226044824885cf0bc4173cc2105cf0bb4173cbe505d50b8e17382e385c62ef23dcc64315f91ece7c287b39f0e0d022afc55f160d18de31b8aea850f0a1c574445586ea1152203c40703391c163828aee89cb16cc27245ad8b5a2bc21cfc66d073d09ae134826a8b0f161c57844c989922bba1e0c007078111de0a48476880b101457847b188522bda1f4cadf07d116de40f8af687b72b7c1ed44e3810216da1cbc39715e10e561ca8b068577230415d449f89c62c1a24dc49f0935071e0e38aee805700ac018426184c22bd212dc25b15e908d611a8af28a7b14f458447af8f9e2bd23d6c82315ed1c863908aee8e3f1c7c577471b8e362bba3d5c82715ed1ea64108af68f431f1457a479b8f8e2bd23ccc7c915e90c4e1898afe83930724577479189c62c1a3c7cac516111e365618b088c7b18f4575402d805a2b9a014c02915cd066e0cd8aec83330664576419383262bb23c2c7a915e51e0e5478b068eff1f3457a477d8efe2bc23b7c7b115e51da63d78af28ecf1eac57947658f022bc23b1c98916011d664c28b008eab261c58042d586de0b523a8c89d15fd1d3e44b8afe8e7f00244f545d78006175a39bc86d15f90db6132836c8e6b227c57f473390de2bf2109c21315e108461088af08e63073c57741cd839a2bba397c1c715dd1cb614f8af68d9b1b3457644eb89d62c1a274c4e9160d0e661cc8b068e572a445834297852e2bda14ec29d15ed1b263648aec8d9f1b3c57646c78d8e2bb2365c6cb15d91c8e3918aee8c7718ec57547298c6e2baa31fc63f15d515762ae8ae68e4f17ec57446038c062ba238ec77b15e10c461888afe81f303e4575471993022c02300c60115d100be0178ae6804f009c573471790d62bf2105c86915f907f610581fc86a706e41a94711838e2bba086c1e7021b1d9c579410b95ea042e085810d821a1f32382c15b038d1c0e577870383961c0e0e3870383621c0e0d48703811a08a2380c57515d11bf658386fd94821bf64df849c8943225457f435d89420d761ae8af48def272437bc9bd04651bc612c88e68dd32804374ca03161917ae50685eb94162c320fec1fd0bd5156e576855b86f61b321b7c36f0ab5183631b860d894e183609c860d836a1832218caed086311340c9426784ce10c211bc23717d11b9611b8be68dc735c46b946e19ae235d236ccd711aed1b5e6e68dd08da337346e946c39bea37e235ccdf51bf516562ca8e088d6b165470545938b263b322c8c5911de9163e2c78f1e8b1b1634797458b8b163cda355cf591eb905fe0bf8f648b1316247ba46a39ae235e2350cd711af51a6e6e68dd48d2337346eb468d9b9a))) (q (q (ReplayFast.packedGroup 6 0x8ca417c82f0941228e040872e91430e14450ca550745227e580889f9162227e48a8718913b23f444ec9090b85226e580889b8c26226e30e889b81be226e12c889b844e226e47e886691332bac44cc5c3094d225e1348af4912b020422f48939602224e48a84d891232c04448cb07112323f4448c7831123065c3aa488f81f618f2307c61d0c1f184c11341a995ea06a60f481a9835205b2304c6090c1d22362c58d8891131e14444c0e90ed1221e71d8887855238f20d9cd31036706cc697460f8c1e2c3226bc68f09ad1a5634786958d2a10aa168c69b05a33c3c168cebb0d8508f6168823d847a2bd2375cafd0dd70dc441b46e7854a0f5220bc6eb082f1b9c119415f882e057e0af8af083bf077c24b488188fa21f648c8b0081cb2c04072cae701cb15c4072487b95fe21ee198884a90eb290c43ac93d10eb20fc3784873960221ce1c2846890df2bac437c5a90e5121b61d9886d875e21b6580886d95fe21b648c886d86d621b623e886d8e3221b657e886d917a2082435cb0110d722bc38c4869879e1ca2433cb0110cf0e143aa42e98b021c9a033c2ef00cf019c174453d961214f613c853c90cb09e458448639a62218e3298d2e8af72bf42bdc33105d10f163a083c5878a15ee2bd819290c3013c430c5710821217e0ce885f833e217e252885d88a22bf2203c04f080f04fc203c151080f054c203cae7080f05ac203c571080d216e575885b8fae216e2e184a690b32bac42cc7d710b3170c22d485797c2215e0278be290ab35fc42ac1f51b0117662ec88558bc6089a2cbcf430b2f0a847a0455d9d02157673f855d8b2e157643a8b0c88d311a458045258fd614963fd852481632b9c058c56901631264058c0b10ab9214e67f885382f233f20a7c149029f053c38e485195ea21460d4885183e20982254c5730e4d0e164aa8384819b1804063c0cd018f031c1124183830612a2427c257085d213604a822890972bfc425c083070d208e39088238b3e208a424cb0710932904424c9c7092d21165768845960e21164dd88458f06211610086cc908302f4420c6350e4d036e64580db81b632222cbce810b2f220473f42cb9c9e0b2e1658e4c88d31d54234cb9706c10e1e2348afe81cb0e1c072c71901cb0d84072c93701cb24f4072c95501cb089c072c60701cb03942ae438795ce0e1e5cb838791560e1e3aa838792ba0e1e4a7838792aa0e1e30383878aba0e1e058838781ca0e1e5868387844e0e1e2cb8387907e14fa16bc0e3070d05ce0b982d6907b272c200455d95ce15762ac855d96da157241cc50d1073297c2b148058102201241bcafd106f15cc41bc82f041520d60f18216904b209458348178866205e21f82288dc3204c57946d793da08ca2facf430beb10bc7a0441d883a2b9a1dcc23307731d6c1dcc6d50efd07ee24b81fb83f60ee220ec573083908fe2d7840a80db01b411f443d95da10f62b8864087e3052410d432388920c8e21e8228810b0fbc042c08506470c6c191c325064733d4191c32307e30b9c1f8cd1f07e314141f8c58b07e31b5c1f8c32707e333dc1f8cd0b07e334941f8c01307e30c7c1f8cd1107e3349c1f8c25507e335041f8c58f07e31b841f8c3f10beb34f42fac58d0beb364c2facd8f0beb17d440bcdab102f369c40bcda3102f19ec40bc665102f197c40bc655102f19a440bc679102f19dc40bc66b102f1b8c40bc689102f1a1c40bc683102f392440bce47102f391440bce5f102f396c40bce57102f39dc40bce73102f39bc40bc6a3102f3a3c40bce8b102d209e15a83d48a070abc1ea44f581421252146c45909e905ce281828c82d305a40b9c17304512096529882593721e0a411c6dd04651ffe57a87ff86ba1ffe40987fe86a72bd41a9c3530efd176e2ed8226903f398440fce5d103f1ef440f482188a2122240fce77103f39cc40fce8d103f3a2440bc6a1102f1a6c40bcebd102f3aec40bc7c3102f1b0c40bcf0f0d55204e3f388138fea1492380c70115d92046277881189f2202658488098fda2bd2402c7150e5d1fa63fc87e98fd21492400caf50fff1d4c3bf47fd80961ff611487fd886e1ff604c84908fef025c114470182d6066a05fc04d15cd013e02780bf8e022b9a05bc0b7017f02fc11247ef88a2064a3e7c37f0f9f246c58347cd884a1f2e19f8afc8f932ba43e4c57f098916962d28b0c8f8f39ac74347c59cd63a0a32dce411ca50c167208e5884df0c14137426d860a09b232acd9f0cb50fce1f986548bff367c32a42ed85da3612175c2eb1b0917d61768d8a8b27346c69a45059a3634ea1faccf11a050b9e6788d0885230a44173429985320b9a11bc23707e7164c1f8c50505db0bb41f8c3f507e30fcc1f7c3f107df0fbc191c29106450c2e48c8b0085230a4418543e58bfe2bda042c0850f8902261f2808884930f94124424f87ca093a2cac3e50f8908de1f282368b270f942ca450587ca164a176c3e505d90fd61f283f487e70f941f943f187ca0fc21f7c3e507dd0c8e1f2832286170f94185429187ca0a42267c96910a50f6650788cc824f0f6409344cd899e1332281c5050a050a4e55285f4849f093c14947c5849e324a124c2490f8902260448c8e8f8b022464a429181120a4232cc6591ef90a0e7a382828d6b3d2435a46d19e8e1ad21f1c3e31e7d1aae3558f3e8667) (ReplayFast.packedGroup 6 0x25a61d7807f866201fa4b3c9f112cb22f457f407f80fe2bfa4b1c14704350f060b283c092c313b4270c37304490bee33782fb89c20bea4abce3b12af0ac471e494b855e25260b283d49287028c11447f785de1fde05187f7828e1fda497cafd125f1604497c571125f15ec497c2a715cd01fe03f838691a70cfc38c48bd875e14420dfc1bf15e921b63f3882889b7136c58446e782a61b9e22486e68ce702f410746518b0219462b8853195ce14c6153802681cb2ba4072c0e50a6314c4327c47d0a2114c6298864f8546193e580864f8a22193e28c864f9232193e48e864f922e193e1d7864f8f22193e273864f95fa193e57f864f889e193e222864f8872193e291864f925e193e4fb864f93e6193e584864f9426193e22c864f95de193e23b864f84ae193e1de82288a632c1c298c9191601039657480e581ca14c658085318a2214c6298864f9042193e1b5873c8a6314c43a540e595d2039658380e581ca193e436851081cb2bb4072cae901cb2c1c072c53101cb0774072c0e50c9f1444327c5190c9f2c04327c3af0c9f2bfc327c9f10c9f0a5c327c7410c9f1c64327c8210c9f2104327c36b0c9f22f4327cafd0c9f150c327c48d0c9f1104327c0a10c9f08a4327c2570c9f08cc327c8450c9f19b4327c673041d039607282a28a63246458043f9828608262a1820991a61232072caef01cb22dc072cae701cb2ba4072cb0101cb0394104cb09041308241fcc3f90a6314c4327c7190c9f2084327c44f0c9f112c327c43f0c9f2bf4327c93b0c9f0dc4327caff0c9f1234327c0870c9f0f4c327c1430e5d14c648e8531922e14c657e8531889614c61c685318a6212121fccae907f32c041fcc20907f324641fcc94307f32c041fccae907f324641fcc0e507f32c241fcc8b707f32b9c1fccaed07f10826072820996120826138820995e60826134820983be08221fcc51107f314641fcc3af07f314a41fccaff07f30fe41c6c48d071b2d54248420995d2082658382099602082648c8209852e0826104838d90da1442104c1dd04132c1c104c8b704132b9c104caed041315c4104c92904132104104c7830413193c104c51904131b1c104c6cb04130d74104c81904130dec104c793041308243bf40e59602039657480e581ca0e36328838d8e960e361c68420928f112c47b4943889a208649384888e9724743a5c9170e971e4439ec44b15f91946580865192321946210838d8ca20e3657e838d88960e32072cae901cb22dc072cb0701cb2084072cae701cb2bb4072c57101cb2c1c072cb0101cb2464072c29701cb24a4072c84101cb193c072c6c701cb1444072c74b01cb1cf4072c3af01cb039457f48219602208648c882195de20860a488218e5e208604388218842208657f8821913e208645e882190422bf207ec79901fb03ec3bf40f181e203f607e83d092772bf449dc8b1106d24ce4998af4926b021c0e9493387421dfa498c095059d24be1ae85d28c9f194c327c64f041d1946580865195de194638c865186e219461b586519162194621286518a3a194657f8651887e194626e8651828619420f3c1e7125f1dc41a74273866217f20efc27904e507760ee81de925b0aa457e492b8fa62bd2494c44f125317f4493cb01124f1f3438c4213828e084e0f18212924b2c1c492ca5d0f05248e3ae87649243027425a48d9888e236248dc6e90a65243e580890f8eb2243e5c987549207150c3814219828e0862480c54312031234480c43f11a523ee57788fb81061c12473caeb11cf16a43944835827620d60c785c28b832b9c2e0c5c115dd0bfe0a18834853f0a7c57b42d19cc20b4673b82d18d460b4658082d191520b4678482d19cba0b4647382d19ce60b4674082d19cfe0b4674782d185fe0b4635082d184520b4675e82d185960b4247cca6f0ed123de19884888833112c20c484f9e86213e4278f4091cf2c04473cf0911cd213e42782a082db06c40b6489788ba225a471c8e3160123d672788f596a23932479ce3b11e70adc71e48f18bfe09b214ec27105391f0e131829c85a3395c168c7c305a339bc168c6ab05a33a2c168461b9916186e30d8c88911b19ac446cd39111b223432b48ef9b12368a45accff116b22d467e488d911a368a476c4b1044923ae77d88eb9dfa23ae1e688eb87960892474c44511d3057437348e79152207a416c82d0941239674088e596b239fa471c95d0eb12386222822891bf0e143ac48dd9612237611988dd88b22376531853291b72bc446dc151041d20be57f882f8b5e20ba180ce3b060320ec71e42f99d020be673f82f986020be617c8b0a91b310ec11448d795e2235e0a4820e87730ee457a48d5936e23564e18232857b33fc15ec2bd19f90b1e72782c7858e3932085c10b0465194e0af86538ce62bba07bc63301ed0d461a88652811f023c469c0a50451234636788d196fa1b2a467c1eb069d23361348b089193020439448c59d02231617f8e7e917f200c30eca570ed1184e30e8612905f2bfc417c8b1105d01860308312916f2bbc45bc07d0e0922d615e88b58012060a309c0df0c27184c45ac265044d22ce228841891533bec454c95f1df9229e1af86cc8d3f26ec3c1427384e62c2234ec69f0d390bf674082fd85fa39fa450cb0911431844450c8a10b852296450822685af06f416b469d8d3a)) (q (ReplayFast.packedGroup 6 0x12521c8c0a507210fa64338b08856710d457e410d95be0436568810d973a043657b810d96120436375810d95d60436159810d95da04361f4810d84d2043657a810d930a043620a810d95e2043608685618fba1586382856186122b9a086c2b3021b2bb4086cb9d021b04342b0c30915cd0436568810d9612043656f810d95ee04361f4810d84d2043657a810d8ac2043620a810d95e20436086898782b6085a2b0cadf0ac32bdc2b0cad10ac32c242b0c4150ac32bc42b0c9850ac30fa42b0c2690ac3077c2b0c561130f2b9c4c3c705130f056c4c3c1d3130f2d1c4c3c77f12dd1586159856195da15865ce830889ff0f4c1c64415930a105656f841595ee10565688415961210561f4841584e21056579841584d2105657a841583be1056159841595da1056375841595d610563ed84158ea610562b0841595ce10564c3841594d21056520841592de10561a58415882a13fe3bf84ff89fe072a2b0caf50ac32bcc2b0c7530ac326242b0c7870ac329a42b0ca410ac325bc2b049898cda058a4c3c6750f0d261656f898595ee26165688985961226161f4898584d2261657a89858566261657689858dd626165ce89858102261657589858612261657389858106261657f8985928224ea2b0c561069524ee575893b8c7e24ee5bb8728926b135c3b343e995be1cb2184c30915d10f6e57a83db8f320f6e5c4879a861315c439342b385660c261ed8af485672b7c159c72d05670acc184c6eb06132bac184cadf06132bdc184cad106132c24184c2c906131bac184caeb06130c241f4c3cf0a210c260a483098dd60c26575830986120fa63ee83e996ee0fa60e383e9810218fa184c14906130acc184c3e906132bcc184c6eb06130c2449ac753126b1ca449ac8050f0d217e040885f8b661cba42ec8b110bb217415c430982920c2656f830995ee0c26568830996120c26375830983be0c26134830888df11bc42fc43709210c264b78309842e0c260f683098e520c263bf830981020c2637d872e85672ba4159cadf05671cb4159c6eb05672bac159cad105672c24159c54b05672bd4159c519056713bc159c51105670f3c159ca7b05672e74159cadb056714a4159c49105670e34159c48d056710dc159c4430567221c159c2290567217c159cae705670c24159caff056724d4159c08105672bac159c2b312772ddc31f493595ea24d657589358a2224d61e789358e5e24d62d989358fba1ca2184c38d06132bf4184c48d06130c2449ac1d3126b129449a485f95d6217e1e7885f9276217e57f885f8612217e397885f8fba21ba375cadf0dd71bac14b48318a1a20c6113883194be0f9a3fec2b10ffb20c457e46eb90be1bae56886eb96121bae56f86eb95b61bae5ce86eb930a1bae37587fd8ffa261e237898788ce261e44389878326261e02787268ffb11bc3fec4670ffb221c3fec4510ffb110c3fec72d0ffb14a43fec5150ffb03bc3fec7fd03a51bae1c686eb95fa1bae375883795d220de0a5883789522b9a375cb090dd70e34375c48d0dd71244375c4430dd710dc375c44f0dd72ba4375c6eb106f24d441bc229106f13bc41bc515106f0ebc41bc0ef106f2bfc41b4935809624d60ce8935809e1c9a375c9350dd7074c375caff0dd701f4375c6eb15cd261642f8985973a26164c2898795e2261e0a4898795d2261e420820e930b217c4c2cadf130b2bdc4c2c985130f2b9c4c3c07d130f11b44c3c14b130f074c4c3cb47130f0fa44c3c3db130f1cb44c3caf3130f2bd44c3c1df130f1f644c3c753130f1dfc4b74985973a17ea43fce8110ff21fc73f4983886626064c085188ac31dfc2b0c4150ac12606277822892ff1d8c4bfc4fd12ff06844bfc1b7044d25360d0894d820e2536113894d929a2c3242fcadf10bf217c4bfcad112ff2c244bfc51912ff14a439645038882140a2fdcae90bf715c42fd485f90be2ba2472c96f0efd217e56d885f871a217e5ce885f95fa217e576885f8afe1c9a41bcae9106f0e3441bcafd106f123441bc371106f124441bc44f106f20dc42fcae710bf110c42fc14b10bf074c42fc7fd10bf13bc28c47fd95d21ff657e87fd8ffa217e393885f8b06217a443c13d110f0534114482b90561bc23e2caf10f8b2bac3e2c7650f8b1c743e2c7530f8b20143e2caf50f8b1ca43e2c4f30f8b0f3c28a43378d220cde19b87c590ae1f12270c44d09110da61d7836986d22c0218fcb07063f16f418fc37909c10c5616b875485670204159c07d05672bac159c72905670f3c28841ed83da0ace0868af4803f004c00fc31f003f345c00fcd15003f007c159ccfd05672d1467f424f8b02093e12782b399460ace65082b385660c5242bce9510af239474b46539dba194e329885795fa215e76f88578f9e2c02329cedd0ca7190c76f40138026056642b815995ce0566329815995da0566676815982b233aa42bc857110f2bbc443cced110f1a14675465399d6194e3298cec90af33ac42bc15f19d91606574858197c616065f0858190ae16062c08aec803f343c00f43158b2a0c52180c88706030c0457e415582aa14fa07bc08101ed25f62bf87268cdf2bb4337c5710cdf19bc363497b833625ee596819c92ef1fb4414497594aa1e0a4b9cb5709d10ee63ec83b892e3318c4b8c0c718c925be1ae851892d727e44b2496995fe) (q (ReplayFast.packedGroup 6 0x18345754a37946e2bc250dca1b15d5274e4e98b0687630ec4288492f8afe24ba109c21315e10bfe17f8af0917f22fc57945bf8b7e2bc243ac90910e922562d48894847f08fc57743a783be0e9a4dbc9b715ed25ee4bd8aec900b057c402453f94861bc2297caff0a5f057c297c53f0a5f2bc4297c1490a5f056c297caed0a5f14bc5744a4d89ee147229fc53f1601292e49d8af4949312ec1124a45948629164898a45959e29164e68a4594ae2a6251cc24b0a3114be573852f8b5614ba468c8d115d928b627c85188a7f2bfc29fc53f145b290c516cb07145b2434516c13b145b2514516c421145b28b45844a378fb6171a516caf7145b057c516c7b1145b1cb4516caf5145b09c4516c7db145b2bcc516ca2d0b8d2436458890d948a2bf23e6c9cd073114fe51b853f8fb614fe57a853f8a7e1f363d88b088a7f28e429fca370a7f1f6c29fcaf50a7f1f9429fcaff0a7f251429fc90d0a7f14fc3e6c1450f9b05843e6cafd0f9b2bfc3e6c9450f9b114c3e6c1b10f9b08a43e6c7cd149322e4524c4211493242c574490d825e2436098890d88ca20aa3e6c5430f9b0e343e6c4350f9b02543e6c7cd121b1084486c909121b243424246d793e61b5a29fcaed0a7f2bfc29fc15f0a7f2b9c29fc5ab0a7f20fc29fc53f149315c45744a4588960ae251ccaff1473251451cc85d1473108451cc90b15d128de57f8a3782be28de12f8a378e3a28de5768a3782b628de5738a378b5628de41f8a378a7e28de2b88ae88a5f20fc2974a2d82be28b60a48a2d82b628b65768a2d95ce28b62d58a2d907e28b629f8a2d8ae22ba24f8ce6f13e339c44f8c9f11cd128a62a98490831b063424e4a2795d2289e25f897c92a7289c57b43b592a60ed2513c74d068d286e2d587289433052c5734585860216162c28afe867f275419fcafd067f0cc419fc33f14332c0450ccaff1427250438c4a1195ee28463f387ac941f2ba4507c57f0e4d28265748a098ae61c9a172c57f05c9281e57b8a078fea1eb21dbc3b7140f250457f430d95fe0c361d5830c940735fc501c1ed1b0127064e08aec93ff113c4ffc581092d27f6221848893eb119c24649f19cce27c647a865a8c7315fc31c49ef86f6270230ec61d15e5037622780dd8b021e0a06ac0d501b927ae0b5819e93d30cec4f4c6ab13d33aec19cc69b06730ce44f4c8571d09208e422882293cf05444f3c1670d991c962d38725968e1c924f2c50d0f091dee33e877a86ff2c1c1bfc37f0f2126b64d68b0693c718bc26249e1879e05d24efc39d07d52776004822880d31e44034c06909d11ef657487bd96021ef648b872687c70cc41f1c44b09250cce3de83339d1a0cce35083339d7a0cce74483338d360cce75d833386660f8e74283e38d220f8e75c83e3865e0f8e1f189dd9e1e3c22070c59501c30924070c0e112e1037e64580df9912037e30d80df81be2bd24edc22913b710cc4edc4af09d1038664580e181c232220bfc17f13b33c344cdc3c31e89005e573801785c6005e00b8284864b0c944cd49d7887e252615a894893a710fc27442b7856e2b9a3dfcddd0f7f1efc6ed49cf9a62273e36f8d2e8d573af4355c3330d571b0c35549c9837a1d8a4e2c4211611270e100835e93831b244e0cb790d9526fe47e89bf9212089a4dec91f15d123ce43c879a8ce72bc4339c1510ce50c06479830186022b9a05dc0bb04491aae78786aa937333fc4dcc69d19f918e65768639809e18e62b986398c7210c24dbc2710e5921566bf88559b02215642a89b78ebe2bd24dacd31136b34bc0e1c6df0387070c57a49b395ea26ce52f89b394ba26ce2e189b387420f6a3b3caf30ecf1dbc3b3cb8b0ecd26c625c84e8935f005457349ad889a1e424d5cf4b13570f84368411595e604563a9876e8223044408ac1150e4126a613182a2934f1f9c4d3c7ed134b2bcc4d2c4b3161126864d087289347020c57349a1932a129a4cfc45f133f072c4cfc04712010fe60e583f982ba0fe24cec30915cd0e46025839091332bac44cc899133b24fc49d453d87a614f240fc279103f09c43d6465389de146a2c0c7410b03113457644a995ee12a63eb87ac87df12a457443ed95e20fb60ad867285a3194c168cf3b05a1056679d81598ca6207a042c159010b194c042c581010b3cec042432f8ca60cba11bc159046f160411b425582b209562c083ee803f007c12a4327803e0fb2044c581011109262c0824885cf056417342918b020a42127c24f064d16562c085948667194c19943e39e760f8a1fac15907e91aae79d86aa87873cec1e146c38ca61b0a196c65306590fce0ac83f38b020fca176c58105db0564176499b82b233d24ccc15919ed004e0098d108ce719cc578499780a21b1a17dc2fb132f19b4578499581c626560da822692032404244437f86fe1ee24c9c1511327056c4c9caed13271d045774991902214624c7c1ed131f07844c7c4d3131f2bcc4c7ca57131f14342b1464582e619163228afc909b0284426498d817a18f204ccaf3013312e404cc099059d261e57589878b8618f24c2cb01130b22c43b1417395da05ce02687ee80e32bbc038c08309010106020807180e205ce0b9828890f31b6c43cc6d3161921c62278871946a2082280c50110e321e4438c87116191bae21a82288ac3287c2b0c2a10719105604c84158126) (ReplayFast.packedGroup 6 0x19b41cb48ef958623be57888ef90aa23be6cc88ef9a7223be17a88ef9b1a23be6d388ef8cba23be33b88ef8d0e23be72388ef82b223be72288ef8d0623be33588ef8b2623be32b88ef85e223ba287c50f12af255c5734b0595e22c163a98b058fb61d92581c24b08a52bee1b8871895f3113c57cc9cd11ed2b964d586589207065c11342e392061222142caf5050b1d4c142c5c3050b1f6c1e8401985c6006600c8284876b3bec1dac3b51df918963128af495c712c42754acd9a8e2b360d98d3891eb398447ace7711eb39e447ace6711eb23d472d49d98d86276619689d99e1e2762507cae9141f245c50745c9828617260ae85c9845217261e985c98866124225fc5dd097d030606085c8907715cc39342b790760ada565caf1159707842904ac988322bfa563c3bd0a312b160458ac580ee2b1635c8ac58cb22b162cb86d095873adc561c3711d692afe57b8abf934e1eaa55bc297156f0a8c55bc741156f077c4144ab386de2ace52b848493871b1c4e1c9c3138121b63ea886c95630dc42704aaf828e08a24f2c74d10510fe657783f986e20fe61fc845e82cf2bcc0b3ca5f02cf04cc0b3c12d13c9057e0af816782ce2bba4a2caeb128b1ca44a2c94508b506063948181830226822c1c58315d12ab672b8aad8d362ab673a8e88955713cc28c47c38f862bda44bc271112d2aa63a48aa98fbe20a2553cad91611223657a888d9bb622364e7888c8b4b2bac2d2c9410b4920c6138883190622bca1a5caf30697075c1a54a7d95ea29f61d08a7d94fa24ca235c46b15dd0e1e1988386954b0d74552c4f307a102fe04080bf8b5202fe05f8530949f0d745274aa182e62bf21a2cb01068b0d1454dc8b90e3121f643e8ae890e72c04439cad110e5189e131862784d2189e3138af2952f2c1c54bc10d152b246424b4a9381022a4e2d981c68fdf1fbc57e4a9196122a460458a9189de136a106c20d0f5d2a3e36f877e928b25142e1418395e6060e167818382d6060e0c186cc951b00c4546cb1f00512a1642f8afe94fb07043d7480f8a860d62140c529161109e6140827984f2203e579880f901e2c2211dcaf30477033411d46518ae21946573865180a2194601386518ca229f61588a7d95fe29f649e86f08ef71dec5784a7b95da29ee0268a5a8d3b1a740b74295852a1eb2498c391126129de5748a7792321c9a3e5ca5f0f0519360268afc8b4b16cc394437186e21f2a043caef010f021c22f44cd8c9a1722147c4cd051d166e2cd85a488170f4c24843cf96120f3e1d183cf97461e321d9c3cf07670ecc575435588160d56576835586aa29de1bf8a7788ae29de5808a7795fa29de48b8ae886ab2bb41aac28706a929ce5748a738a1a1802434c5e510d31784213469d80121a721aac3550a21136626c8b0086ab08fc1aac40b06ab2bb41aac77706ab0f3c1aacb0106ab21a41aac51906ab0d54539cad514e72c24539c44d14e70d0c539c52309d10d565768355889a0d52434cb0110d31c64434c86914e71384539c44d124d21a623e8869917221a646088698e5221a6473886995fe21a657e8869810221a65738869873621a6153886982a221a62da831e8c0b2bb4302c4110c0b0674302c13f11b1102e53f840b9506102e521840b8eee102e205860595fe18161d88605917a18163aa86058c7a181616b860088172bb4205c44d081729fc205ca8308171ddc205c5b308170a1c205c51108170d54205c3cf081711f4394435589220d563028518847f2bb411fc771047f08fc1aaca8306ab29bc1aaca7306ab29dc1aac40b06ab0a1c1aacaed06ab11341aac19506ab0d54434c49110d3028428c435595da0d560a98355896a0d560b5835582de0d560228355813a0d5657983558ed20d563fa835590260d56584835584f20d52205c15108172b9c205c5a908170524205c77908171ddc205c40b10d321a457f4a77886229de11f8a77950629de1438aec90d31444434c8bd10d129ce5768a738eee29ce5778a73829229ca53ac3a90e5129ce3978a6b8a2203d604080f494cb147c248440b95de102e2d9840a8c871f9c579423f94ca08fe11f86438c8629ae5768a6b94d629ce143843094d7190c535c15114d70fbc573423f94ca08fe57e823f847e29ae5808a6b95b229ae5708a6b94d62c22538c8130a3129ae5768a6b94d629c60a98a71827e29c61e9838c847f299411fcafd047f2c0411fc7cf047f2bb411fc457047f1de411fc777047f29ac11fc151047f2b9c11fc149047f144411fc23f14e30f3c410423f95de08fe11f8a7195fe29c63278a7186ca239a535caed14d7115c535cb0114d7064c535c7cf00a5047608e8b0c94cb2bb4532c44d0f2103d61e780f581ea1ca2531c645050d29867348a6191ea399a22ccb0908b32bcc22cc56308b30e0c22cc50d08b311641c9457595da15d62b985758aea298657e8a5b88ae064a52cc21b0177030c05d460581421812404c4f30a6d0d2e52e834a862313c4188c4fb101101ce03983108c27184c52cc26304c1293e2798932933329ac4ccc6af0ed121c63288afc81cb0ecc07246b595d61ad61e789868d0b2ba4342c9050d0b17a4300468190e21c621e1c3c30d69004e0098d288a5b004c693424f849e26620b3c68502cf2b9c0b3c1670a5b1a0457840418a5a01023a5c9190e9502c60588ae88c1b))))) (q (q (q (ReplayFast.packedGroup 6 0x39842c4ce770b13007c2c4c6670b1319a42c4c6e50b132c042c4c8a90b133c242c4c50f0b131a0c2c4cb2f0b1339742c4c52d0b1339cc2c4c26d0b133a3c2c4c5ff0b1300042c4ca030b130bac2c4ce6f0b13164c2c4ce570b130fd42c4c2c70b13162414c4b61843a25ea5afcb7f0f4126ae4d58b00969b23fc43349ab922e13623d9c31b0649153e17e8158865f09245a6417f866605fe742817f935605fe348817f8cb205fe596817f8f6605fe2a7817f865e05fe7bd817f915205fa2becafd0afb376c2becae30afb348c2becb2b0afb2bd42bec9cf0afb34f42bec3030afb2c942becdab0afb198c2bec6790afb1a242becb210afb09242bec31b0afb0c942becd070afb347c2becd390afb0bd42becb270afb369c2bec65d0afb19dc2bec6870afb2c8c2bec8f50afb007c2bec6670afb19a42bece670afb1b942bec50f0afb1a0c2becb2f0afb39742bec52d0afb39cc2bec26d0afb3a3c2bec5ff0afb00042bec2eb0afb164c2bec3f50afb0a642bec0890afb322c2becc890afb188c2bec61f0af9162606a808882ff0cb40bfc17f0b112d765708b0096b734e45adcb411b4505b627c816c921f0e144874b5991d62d6600183b496a700f41124a9180ee2a425a8cb0716a312cc2744a8d84da2a3654685fe969f0c945a6c31b169b0c745a6cca31697186c0444b498d362c7a5a3c29907e92d16520839692ef1d044bb4a0795ee281e56c8a0680ff01fc57f4b4396022d0e1b88b4386622d0e1b08b43922e2bf24bbcad912ed2ce604b82ee90e72c04439c91910e50fee1b8842085b70b6c1fd48ef91de2c0232dc65b0e4123be48b89848a5b0c14296ce750a5b1b64296ce8f0a59006600c8ae690732bcc41cc839044d14b6000852c90c72e3c3d5417f9e1e05fa32dcb750e4511fe2258b068787001c114433b95de0cee03e833b91de2ce219bc47f15dd08063488b2c822b158c08ac201022907667a581d98cae076633581d98d06076659781d99cae076673781d99d16076619c81d98a5a076619d81d9963e076636881d99636076636181d99e8607667a081d99e1e07660ec833787860cde43183379e1a0cde2c98337865a0cde1758337965a0cde2ff8337866e196e136865a95cb2b942a749e98d0e2c8a2becafd0afb399c2bec57d13d1035664580d581aa32224f4ce7313d12d062c58b30967f1a1c59fc683167f2c8c5994b3d98c62cf62f68c64967712cc2424b398992103259bc683165d120e22684838b02120a58ecaed163b066c58ecb1d03292abe0b28aae966b0d640e54b33965e0562312c62519112b0e3358ac386322b0e6ed8ac38bfe2b0e0d98a8d8b260baa533ca8d15cd27c603e872e91df0584397488d95e62236286888d94ce158a209c27108272bcc209c1bd082706ec2094301860223ba287c50f11191b6618089f0864b332c192433395860cca168cac305a102166658085860202165618084846f143c11bcccb046d095666582548523332c148429999960a62005c3010015196e180865a860b0c0418243f399960fce28783f28cd30c0433442ed99960bb628782ec85d7143c175401f803e1b6628786d88b23143c2c8c01f0b212cc62878d88965f0c047224b2d95863ae2009c0131a81093e1278d0c9657004c6a14b278a1e3632592c50f1b212c8e1808e4696430c047244b1f95863aea58dcac31d792b8e1278d0a8f8f39cc3e3ce570f8f3a3c3e34a2b828228ae0ab822894232bdc508c7d31421288e5778a238fb2288e2b68a238af2288e3368a2390f21c8200ac4af002b12c400ac229002b051400ac015044927ce1b98ae292e725cc27346259916189606d862487ab12bc1eac43909d50abe22282af855e0f560b083d48ab727b42adc9f30ab728ac2adca230ab5240e0dd890296331d6458cc175163306ec1134b17934e2c5e1ac8af488471f7c211440f95ea103e3e9840e955b11343c8491d922e247648e8aad8b7a2bf200ac01505a5237e43e83448ad715ac57646ab96021aae56a88de82b32b0c0acce6102b339740acce7902b33a340acc6a102b300040acc6ab02b30564556cebb155b29845564b15889a1242266c4cd069d01b603682ce94072c04501cf09140722a429649e99cae1f1e737852d958614b2102cae11051042e102810a866f1f1c19b4855836621564318aee8d27093c349cccb0d27143c349c3010d272b0c349cd0b0d27348c349cd3d0d271634349cd8d0d27369c349c65d0d270924349c31b0d270c94349cd070d27347c349cd390d27162c349cd890d27368c349c6570d270c84349c6870d27391c349caf50d273774349c0db0d2719ac349c0890d271a0c349c2990d273914349c3f50d273974349c5930d2739cc349c2eb0d273a3c349c5ff0d270004349c26d0d270c14349ce6f0a5b3a2c4f443278a8a0c9e4b88af282f305e4193c69315d9007e009801f864e007e296801f95ea007e00f8855939e3522296c0130a5b0c9c296c01f0a5b06cc6a34013849e004e009852d9a1614b642a852d95e614b62968a0390a6345242ac24f10ab004c42acd0b10ab14b42c2c5411a2d143e42a850f94062bc2180c58506032bf4180c3010a1f143c57f43279a820c9a589c67f1627290438e4b1183b62c460ea8b1195da2c461bd88d0961f1cbc587c1cb161f011c104424f9996093a4abcaf112af) (ReplayFast.packedGroup 6 0x18e45580638faa018e14e806395e6018e6d9806380c603fe0e880ff8ce203fe4e180ff8d9a03fe1ff80ff8b4e03fe28c80ff92de03fe3ce80ff8f2603fe04080ff8b6603fe07f817f8c3e05fe5af8aa480c72da4031caed00c72ba4031c91900c72494031c54100c73854031c4e500c719bc031c36b00c73c24031c3ad00c70e74031c32700c70ebc031ce9500c72bfc031c88100c7351c031cf6900c72c24031cd1500c70d04031c80d00c721fc031cf7900c71334031cc7900c739a4031cddb00c7366c031c01f00c72bd4031c9cf00c7004c031cdab00c719ec031c66900c7198c031c67900c71a24031c6e500c70b9c031cd3d00c70c94031cda700c71974031c67700c727a4031ce6100c739dc031c00100c70d04031c24900c72d3c031cd0700c7347c031c50f00c72cdc031ce5d00c70564031ce7300c7018c0bfc8eb02ff05fc148c0d50523005c148ce6f05230a44182ca8d06091f562ae87d589ca1f5658487d590da1f563ea881f95e6207e40f82a28abb157457b47c78cde1f1e1f68ae681cb2bc4072c0e50a2113965b484e595da139657484e5923213963118af0853b0a7457b407f89ca01fa311c8b70c472b9c311c5710e4d018e031862391d61f1a18dcefb0635169e2d38aee8c3f187c311c6230c5d1fae57787eb8faa1fae41487eb8e421fae3f5887896d32da45b5cae916d724645b24b6995d22da648c864e89fb0ecc27ec3af09f9153e734854f9cc2153e73b854f8002153e72e854f91d6153a2d3c5a716d32dfc38f4b6596ca14425b3c4ef0a312d961d98b6586d62d921eec39d07b92d9657e8b6588a220825b0c37108412cf64598afc81d72bc4075caef01d70524075c0eb11ad1b6618286d88a9f1f1c2a74b3b8ae61c9a572caf715cb09c439644cd95ca2c2203fc57100ff15fc03fcae700ff01fc57e406595e2019603284cd83ca13324bac59712eb08a44bac9750da12cae5748b2b8ae21a82593c4af0969140657f850191721402592c91906fd032606484fc93e727cc5834a95889e2a564e6879093772a5458348a786fe2082406caed101b0dec45347c995da1f263e4880d8afe20363d189c090172034405c80b0c5d2496583892593762492591c36f12e51f3e1b887188f731f3c3dc4b2195d21ef62bf87bc95f321045744ae393aa2b8e57c8afc8a9f08942a7c8eb0a9d042e08587168b1b113c2c6ca8109d10b3e0c282ce86072cac1814013802616322c7cb2b0b19093e1278d2487eb093c69142e795c6348a14cc29905cd0a4614883f484fb09f4590427b84f62c8a181c303164916362c78b2485eb0bd459343258b1a2c9a18ec31d0649208e4118aee8ca3242c3284b3589b22082599cb3515dd260e21f8982911b04cc44649c393862bb2266c4cd15e1284e5098b0091eb23d45744b318b8e2bc249ec93d15d9215e56c88568f9b1f3458346878d0e2ba2589cb3b160d25de3ea89768847108c57b491196262bc21eac3d5160d20ae488882a926301d449847cb8f962c1a1a5c1c5069515d62b88574932f01344cb48cb86e2232a4b9c973160d0a562618294965f05942814b2d8766144258fcd31163f06e46974b1b8e9a2c6e3a48b1b8aea2c6e5738b1b80fa1cba3e3cafd0f8f39a43e3c2c70f8d179e6d185e79a3e179a49bc8ff126f242c11348f592321c9a350cae90d431264350c7270d43242c286469b926e0c9a1f0ce7707c323d473442f185e22cc2146c385051905fe744817f8d3605fe58f817f9d1a05fe350817f963605fe1f0817f9e9605fa528c9150f051a7e4e6869f923210022faca530d3d162e2fa858b8466162e2c586d093b31a8458d46898d122c82075c0eb0e5d25d64628158927b054453d45ed8bda089a49bc259126f318c49bcc65126f2cf449bc5df044d215e3fa8828907b257441ec959107b2c3441ec11702311a8e36087268d232d1c2c9432f9a8e0cbe577832f95ea0cbe19786918faa38520ffc1ff16c11a1e2f086008a6f2c2429bc8030a6d1a0e57886838cda1c72267c4cf14a10006351800180021a0e42b8e8c8a9f2bfc2a7ce970a9d18d6580863592b218d645683608be32c1c2f8c91f1079179e69c8b4086730c1419cc6d9067339d419cce8b06733a1419cc3390bcf1a442f3cb1f0bcf2cb44ec45db8bce176a2f7c9370bdf24f411344c5816613122dbcb070b6f24144ba40f7876603da2c5c87f02b116260ad86348abb16242db426f84de2cca18dc0130637163c18dcb25063736ac18dc01f0637198c18dc32b063719a418dcae30637165418dc31b0abb0c942aecd070abb34942aecd3d0abb16342aecb270abb369c2aec65d0abb19dc2aec6870abb2c8c2aece610abb1a342aecd1f0abb34e42aec58b0abb2cc42aecda30abb195c2aec66b0abb1a0c2aecb2f0abb39742aec1590abb39e42aec52d0abb09b42aec5ff0abb0bac2aec5930abb0fd42aec2990abb02242aecc630abb31942aec5ef0abb17c42ae4509960e14261138509937e14225b1c1610a0527c657789f182b627c2501c1290ea116265c687a8865f376c197cae3065f348c197cb2b065f2bd4197c9cf065f34f4197c303065f2c94197cdab065f198c197c679065f1a24197cb21065f0cbc2c4c3250b13341c2c4cd1f0b1334e42c4c2f50b132c9c2c4cda70b1319742c4c6770b131a1c2c4cb230b13)) (q (ReplayFast.packedGroup 6 0x2b9c07fc5710e4d03de7b480f795ea03de58480f79bb603de03180f796d203de57680f795d203de48c80f79a2a03de07f80f78e8a03de3a080f78e8603de39c80f7939e03de70a80f795ca03de63c80f795e603de6d980f78a8203de0bc80f78f0603de3e480f795fa03de1c680f781ee05fe6a3817f82fe084678482119b36084617382119a7a084618182119b56084633182118cf208463448211961208461a082119ef208462888211917a084628c8211899a0846079821181ce084657f82119d2a0846293821199460846644831a83cf25ac0f3c967046505fe584817f853605fe294851881ef1c2407bc6f301ed05e635f872681ef2bc407bcaed01ef210407bc78301ef03dc0bcc79f0c0103fe57880ff8c462bb2020cdb300832c24020c34100833de4020c51900831334020c4ef008314a4020c04101ff0e3407fcefb0af903de57680f795e203de3c180f792de03de3bf80f783da03de3c980f7842203de2c489c080ff019403fc1e500ff12e403fc22500ff0de4276406586e612da031cb6900c72bb4031cae900c72464031c06300cb1444032c3b31251018e031806595e20196574806596d20196576806592320196420806580ca01fe072807f95e601fe07b807f8cde01fe15f807f95ce01fe393807f8b0e01fe17d807f841e01fe1a7807f8afe01fe0bb807f82ca01fe0f5807f95fa01fe288807f8a3201fe4ef807f875a01fe03f80ff909a2582032cb6900cb2bb4032c06501ff2ba407fc91901ff144407fc3b31251019657a806581ee0196574806595e201965b4806595da019648c80659082019603180658cde0196573806581fe019617d8065841e01962e5806586ce01960bb806582ca019657e80658a22019628c806592de01961ce8065875a019603f80658a56019642680658542019627680658a6e01961b9806595e60196032822481ff2bc407fcae901ff246407fcb6901ff2bb407fc06301ff03dc07fc66f01ff2b9c07fc3ed01ff2bd407fcc7901ff210407fcd1501ff0d0407fcd9b01ff3da407fc2c101ff125c07fc78301ff2bcc07fcdb501ff2cb407fc72701ff083c07fc1e701ff084c07fc75501ff15b407fc57901ff15fc07fc15f01ff279c07fc16501ff256407fcabb01ff257407fcabd01ff2ad407fcafd01ff39a407fc59701ff21e407fc6b901ff1e8407fc77f01ff3de407fc51101ff22f407fc65901ff18b407fc39d01ff220407fc3ad01ff2bfc07fcca301ff3d2c07fc32701ff1b4407fc32f01ff33f407fc8b501ff05e407fc9f901ff2c3407fc59d0b4d03de57480f795e203de5b480f795da03de48c862281cb0854578406396d2018e574806380c6039648c80e58a22039657680e5876624a2031c06301cb2da4072caed01cb2ba4072c4e501cb19bc072cae701cb2bc4072c91901cb2104072cb0901cb0bec072c20f01cb172c072c36701cb05dc072c16501cb2bf4072c3d301cb144403fc3b300ff220403fc8d30925018e584806380c601fe279851880c71444031caf100c72da4031caed00c72ba4031c91900c7125c031cb2d00c7018c03fcaf500ff1d5403fc71900ff048c03fc37100ff3c2403fc4e500ff273c03fcddb00ff1e0c03fcf6900ff31e403fc66f00ff2b9c03fc84100ff2c2403fcd1500ff0d0403fcd9b00ff007c03fc3af00ff0e7403fc88100ff0eb403fc0f300ff0dac03fc0ef00ff039c03fcaff00ff3a5403fc32700ff328c03fcafd00ff39a403fcc8900ff22ec03fc24900ff1ecc03fcb2f00ff022403fc3f500ff0a6403fcd3d00ff347c03fc30300ff34e403fcdab00ff0bd403fc67b00ff369c03fc66500ff19e403fc00b00ff01fc072cd4701cb2d04072cda301cb197c072c67701cb09f4072c6e501cb039407bc2fb01ef1b1c07bc6cd01ef211407bc5a701ef15b407bc88501ef1fac07bce8101ef385407bc9e901ef3de407bc51901ef25bc07bc4cd01ef03dc07fca3f01ff2d6407fc15901ff2cdc07fc50f01ff36d407fc7a51b6503de57e80f795ea03de1d080f7871a03de26e80f788f603de12b80f78e7e08ca072ce6901cb376c072cd9b01cb007c072cd1501cb0924072c7b301cb0fd4072caf501cb273c072cd3d01cb0c0c072cdab01cb19ec072c08901cb0a64072cd1f01cb34e4072c2f501cb369c072c66501cb19e4072c00b01cb2d04072cda301cb197c072c67701cb09f4072c6e501cb2bf4072c37101cb3c24072cb0901cb2bb4072c34101cb27e4072c96701cb220c072c2bd01cb3de4072c51901cb3a04072cb4701cb1334072c59301cb0bac072c65501cb19ac072c27b01cb0e34072c4dd01cb149c072c01901cb3bec072c23704dd01fe578807f88ee01fe27f807f842201fe02c81d280c71444031cb6900c72bb4031cae900c7018c03fc91900ff0ecc49440639612018e031807f89e61462031cb6900c72bb4031cae900c71394031c66f00c72b9c031caf100c72464031c84100c72c24031caf500c71574031c0e500c7018c03fc3ed00ff0bec03fc20f00ff172c03fc36700ff1b1c03fc5a700ff05dc03fc16500ff0f4c03fcafd00ff03dc03fc8d300ff124c03fc47d00fd018e288806396d2018e57480639232018e584806389ca018e57a80638f8e018e57680638f06018e5788063965a018e2ae806381ca018e4208063875e018e57f80638e32) (q (ReplayFast.packedGroup 6 0x12656a804995a201262888049960e01261d9804995d201263a58049809202e622580b987f61222024c03b00930104024cb0900932ba4024c511009322f4024caff00930ecc024cb9f009323bc57e40418082012658380498a22012628c804989de012602480b98e5a02e614b80b98a4602e607680b989d202e62e5881680932bc4024c519009313bc024cae900930104024cb07009302e4024caed009300ec024cae100931d2c024caf90093172c024c8170425010605c80419a2a01065768041807601066cd804195be010656d804195a20106086804195ee010670a804195ca01063968041852e010628880418a3201064b780419556010657780419a8e010657980419e1201060ef804184ea0106294804181da0106079804185f601062a0804189aa01062488041871a0106574804198f201061078041869e0106651804187fe010607580418a8a010602480418e8601064c180419ed20102075cafd01d702e4075c03b01d70434075caef01d72bb4075c2fb01d70d9c57440b995e202e601d80b98a2202e628c80b981d602e627780b995fa02e605c820188a208062378201871a080625a82018a3e0806100821595be13a205cc0eb01732bf405ccaf10173146405cc4ef01730f7405cc03b01732b6c05ccb070173115c05cc31f017313a405cc0b9042b12bc10ac4b5041d03ae57880eb807603ae28880eb917a03ae28c80eb876603ae27780eb81d608562378215896a0856100821595be08565838215889a084e53284e884030a5c100c0ed041d03ae57f80eb807603ae57080eb852e03ae33980eb81d60806573820193ee20ba0bcc57f02f305e4100c67104031984100c37b04031bdc4e041798d8e05e62cf86f680c71ee43e7403b8a2200ee031803b960e00ee01d8179889605e657e817986d605e648b8ae881ab0794524403b8a2200ee031803b807603563c880d58f7203561d980d58f9e122201dcaf10077018c01dc79100771ee401dc17900772be401dcaf10077018c01dcb07007708dc01dc0ff007705e401dc74500770bec01dc79100771ee401dc47d007713a401dc36f007701a401dc2130077345401dcf6b0077366c01dc01f0077083c01dc34f0077172c01dc215007707b401dcd47007709bc01dcaf70077385401dcae9007731e401dc21f00772bcc01dcdb30077151401dc5410077092401dc2e70077163c01dcdab0077198c01dc32b007719a401dc0f900772bf401dce6900770de401dc0d5007700ec100c08904030894100c31d04030014100cd070403347c100cd3f04030c94100cda704031974100c32904031a24100c6e5040309ec100caf50403376c100c50f040319dc100cb3704031cb4100cb2b040327a4100c1df04032b9c100c56304031734100c165040317a4100c201053722e4148c5ef0e31080673082019cee080672e82019ce6080674782019e1208061a0820195fe080674b8201949a080617e820193b2080611482019d12080604a8201895e08061658201969208067a082019612080635c82019cae0806454820185a2080673782018d86080674282019e1e08061008291865a0a46786829193360a4614182919ef2196213dc7b904f711f41f540f98afe03e64e886c680772ba401dc1eb007700ec07ccaf501f3169c07cc08101f303e413dc7dd04f718cc13dc72104f721ac13dc60104f71b4c434421f80c6087e137821f869e087e274821f843e1cb2137caf104df018c137cb0704df0d3c137c23704df05e4137c74504df1e44137c7b904df11f4137c06904df13a4137c26f04f72bcc13dc86d04f72bd413dc1eb04f70fac13dcae904f7089413dc37904f71ef457e426f896609be0f0826f961209be4bb8af4846f2bbc10ac063042b0fb410acae7042b1e4410ac179042b2ba410ac571042b1ee4393421380c6084e5838213889a084e031821386fe084e339821395ce084e184817884230274108c8610e4d05e6576817980c605e6583817982f2084622682118a2208461d988a682f3018c0bccb0702f32bb40bcc44d02f30dfc0bcc47d0a2103fe45e80ff93ee2bfa07bc06901ef113c239406395e2018e5b4806395da018e57480639232018e03180f781ee03fe42080ff81fe05e6584817982f208463a0821195ee08461f2821195e608461a782118e5a084652b821183da08460ef821189960846356872682f32bc40bccae902f324640bccb6902f32bb40bcc9f102f32b9c0bcc5710e4d03fe2a580f780c603de5b480f795d203de07b80ff81fe05e657681798e8a05e648c817982f208460bf82119042084644f873c82f322f457f40ff95d203fe57880ff96d203fe57680ff923203fe4f880ff95ce03fe2b8872681ef03dc07fc0ff02f32bc40bcc06302f32da40bccaed02f31d140bccae902f324640bcc84102f305e4108c2bf04232bcc108cb2d0423083c108c34f0423078c108c42104232084108c37104230234108c4dd0a3103fe57880ff96d203fe57680ff95d203fe4f880ff95ce03fe2b880fe82ff0ecc28840ff95d203fe48c872681ef2c2407bc0f701ff2bc407fc06301ff2da407fcaed01ff03fc0bfcaef02ff1d140bfcae902ff24640bfc84102ff172c0bfc17f042315c4108c57f04232b9c108cafd04230f0427f417f92321c9a07fcae901ff2da407fcaed01ff246407fc3ed01ff) (ReplayFast.packedGroup 6 0x2082060cae901832c04060c0b701832b7c060c8810a2102de06080b795da02de06c80b7960202de05b82db95b20b6e57482db923a0b6e5768b6481b3030406cc62d15d9030658380c19602030657480c189fe030657e80c1816e030631980c18896030627280c195b203060bf8820816f146405bc0d9016f02dc060c81b01830d04060cb0901832c1c060cae901832c04060c03b018313bc060c4f301832bd4060c0c105b72bb416dc44d05b7247416dc28705b713a416dc43105b712bc16dc15f05b70b6c2e340c18076030657480c18682030658480c189e6030657a80c189e2030627780c181b2030605b80c1903a030640d80c1960e030658080c189fe03061cf80c195fa03062e380c182ee03064f980c18182103e3a5840f8f22103e2fd840f86f2103e573840f844a103e597840f81d60fee0f78962816f0fec05bc0b7081f2bb4207cae9081f2c04207c91d16c902de28c80b787f602de01d80b7868202de58480b7884602de3a080b7816e2bba1fdcae907f72c041fdc43d07f72bb41fdcae107f7103c1fdcb0707f703641fdc43d07f72bb41fdcb0107f72b841fdc34107f72c241fdcae907f700ec1fdc4f307f7204c1fdc42307f72bd41fdcaa907f720641fdc75307f72bbc1fdc3eb07f724741fd443d961210f601d843d960210f61a0843d95c210f63a6843d8a32108e2798423925615f21a0caf306830d04211caed08472c24211cb07084711345a8440f8a2e103e48e847c86832c1c1a0caf306832c241a0c4b306832c041a0c4ff06832bf44b943398bd217ba16dcaed05b712d421e42d389420b4e0c3897e821f0ecc087c3af021f11e43ac40d98a32036616980d99026036658380d995d2036658080d98076036616d80d995da036606c810f95de043e3ef810f940e043e3d5810f9612043e2c0810f89de043e279810f89aa043e57a810f8dda043e2e3810f964a043e143810f89d2043e593843081b30b6c06ccaed01b30b4c06ccb0701b32ba406ccb0101b300ec06cc33901b322f406cc51101b3113406cc48901b3124406cc3b301b312dc06cc37101b30364087cb09021f139421040d9902603661ae80d9960e036627980d98a9a036628f80d995ea036620780d989d603663e980d98ea603661a080d98b8e03662d380d98f7203663bf80d98b96036640280d98d0e036639380d98c0203663b180d9821e036606580d981b2108e16b8423961a0cee0c38a0286730b6c19ccaed06730b4c19cc81306730d7419ccb01067300ec19ccae10673284419cc33906772bd419dc4f306772c0419dcae106772c1c19dc44d0677288419dc64f06770eec19dc7b909d50b6e58382db96020b6e57482db89fe0b6e57e82db85a60b6e16d833b88960cee288833b87660cee19d84239612108e56c842389ca208219dcb0706772c0419dc03b067713fc19dcafd06770b4c19dc2db0677112c19dc4f306772bd419dc7d306770d0419dc7410677124419dc33b0847147c211cae7084713ac211c7b90bf50b6e57082db8e9a0ce2169cb0705a70b4c16dcaef05b700ec16dcae905b72c0416dc42305b7120c16dcaf305b7139416dc54d05b72c2416dcad905b7122416dcb2d0f9d0b4e31982d395e60b4e58382d395d20b4e58082d38a220b4e27282d387660b4e16982db95da0b6e22682db8a9a0b6e553882085a718cc169c51105a70ecc169cb0105a72ba4169c4e505a72c1c169c4ff05a72bf4169c44b05a702dc169cad9104102de58080b795d202de27280b78bf602de57380b78a2202de1ce80b7960e02de27f80b795fa02de22580b7893e02de1b980b7816e0b4e1d682d3844a0b4e39382d396c60b4e03e82d396120b4e51482d395ce0b4e02882d38b6a0b4e16982da8c672c04319cae10c672ba4319c4e50c9d18b6580862d95c218b6583862d8c9e18b63dc8aac880f2ba4203c727080f0a1c203c4070789188e43183468c3f0d7440445cb95e6172e57485cb8bca172e24c85cb815e1dba2d3c7d306cd167e25c8b168b13196c577457d902620a22bdc8870e011576577855d82c22cca29bc2a70af50c5e57483178bf60c5e42083168a571804295c0e910cd149e455875889ff2ba427fc91712f9139658384e58f72139648b84e58e7a127a26ac4f30ffd133632b84cd8caa13366da84cd85d613362a08690818f2bcc063c0c70be512de57684b7829212de1bf84b7850e064a13dcae904f70a1c13dc04d04f511ee0ab882688e71db4239c6a50ed110f6574843d832610f6592828687f72c6c3934145828a0fee0b0822887db1db41f6c7890d990fae0af83eb829215421eec45715f90a36584828d8eb60a363ae828c87870f0c574421f85d6087a1bec37d15e50f0e30083c396de12621b5c465160107d60fa8af486cf1d4c3b243418fce1eaa19cc8130f510cbe5598784807700ec580432d890a0cb64268490863f1e4418fc09109cd0c6e574831b8bba1262182c8bd15fd0b4e2b882d3935e0b4a17ec7e3078d0bee027872685a3094c39842cb899a0d0214ecac506810a6e35c834084f7247c57e426f82be09be0a4826f82b609be21e8ae6846f0f0c20b421f91e20ce210ac03d005d084e69e83028403341c12740eb93b62c1a05ccaff0173128405cc83f12fd01261ce804989e2145a020cae7008305440c9403b8076010602080499612)))) (q (q (ReplayFast.packedGroup 6 0x8ce32a823395d208ce488823395e208ce05b8233948608ce45982338b0208ce2a182338f1208ce57e8233889e08ce2218233878608ce48f8233904a08ce2db8233845208ce26e8233934208ce00482338a3608ce37f823384661d861d987618aa21d863b0886681bb2bc406ecae901bb070406ec0b701bb1d0406ecaed01bb1d2406ec65501bb1a1406ec82f01bb290c06ec8b301bb1e2406ecafd01bb0f0c06ec91f01bb268406ec6ff01bb154406ec79501bb0374420cadf160120be342882f816e20be575882f8caa20be38e882f8eca20be37f882f8c1a20be394882f8c0220be4d0882f927e2c0240fc27b103f1bfc40fc193103f1ca440fc4a7103f114440fc9ff103f198440fcb6f15f9055632a81558e9205563a0815595da055605b815583820556574815582aa207e045881f9166207e57e881f923e207e14383c490371d0440dcaed10371a1440dc1a51037037440ccad30eb50556575815595d205560af81558282055657381558b5205560aa88198ae62cf2406caed101b16a4406c427101b2b9c406c635101b0544550448b93ea122e4fe848a8a93114424441c195fe070605b81c195d607060e0854992822c020e0c0b703832bac0e0caff038316cc0e0c6550e5106f60de81c183820e8a217c42f0a93282c2a4480995d6202621387288fff0ecc28847eb914a2c223f1c0810fc716a439747df9402135a3eac9b50fab2c7c57744c1960e130658484c1826a130647e84c192aa130626087d594aa1f5622a87d5942e1e3a3e7cc8b0f9f183c64441b3849206ce3d981b39a0e06ce68f81b39a7206ce28281b383661f3e5a387cf96962bd2316c6770c5b0c84316cddb0c5b195c316c1b316b50b9e173862d849218b63d9862d9a0e18b668f862d9a7e18b6181862d9b5618b6331862d85ea18b66d3862d8cba18b6194862d8d1218b65a0862d9b4618b632b862d864218b63168b3e8f9339d43e4ce730f93298472b47c7876614523dec175130d1e4e5808793927e1e4a3d4caeb0f5318f43d4c93f0e011e9654f83d08f3b2c1c3cec8d90f3b26c4114479396021e4e48384d88f131d24244476f95b21d6e2a68b088e870e6c28e473f8102072a392c3b30e4b0d7428b46138c262bd20dfc1bf04c10dde26c837795621c62078caf501e303c41bbc5cf06ef170c1bb46f38e7a217a2a6caf30a9b1bcc2a6c54d0e4b1c9439fcadf16011cf62d9873d8b561cf650c8aee8e4b26dc57946f38de61c962268b068e130eac112406d95e601b60f1806d80da2962379caf30de71bcc384caf70e1309c4396470195d61c0611387019272261a379cadf160115362a68b068ddb07b410b421983c6060a0f7c22503df02ec0f7c1ef04310cce19982ca89532c04254c8b91425117e0ad845f8106117a247c7ed0951008e577802395fa008e5b180239602008e39780238946008e04180238fc2008e3eb802395fe008e107802395ea008e50980238046123e1ad848f86e2123e21a848f9672123a361c09f05dd1afe2bf88708d73031431e41c395d2070e2cc81c390d2278a0dfc1bf0385119e23384908d4b2c1c352c4970bfb0cfc2fe416d82da2bd2168c2d10a311a4605d820e8ce719c44f741558e5205560aa84a68cc31264330c6610e4d19be574866f816e19be575866f90de19be2d4866f8ae219be184866f894e19be24c8661827219820aac49902ab1c9c0aac1550cc3063c4ca465b96520d3a32ac7e30cab1f7c327c03b15d518ce269821a8c5b19ac316cac30c5b3774316cb4b168d16062c084888b9716c457745a7831e26820e7c1cf15dd15965778565810615922c4caeb0b1316ac394457d826215f609a8986857b26e415ec2bd0afb2bcc2bec85315d90d462d484a68387070c1a8457b814a15ee4988228837f1b7c0df43e19cc20f8225bc4f90a31019621c806488d7150c235c943091910f63f68828884702dc57b41a1844e06860d38986831306240d0c1a10c01103e42386f086ef1d742eb434186e20d06460848885b711342a6425789de146a11ac4b90af5079e5218a98818315c4060c05115cd02de28c80b7818202de57680b795d202de58080b7816e079e48c81e795be079e5b281e795d2079e58081e7816e079e48c81e795be193a08bc253046903660a8819e818300ec060c0c101b30e7c06ccb0101b302dc06ccadf01b32ba406cc91901b3036408bc849022f29dc08bc571022f2b9c08bc4ff022f2bf408bc969022f079c08bcaef022f1f7c08bc741022f162408bcb65022f05fc08bc829022f211408bc11704af0ddc12bc71904af149412bc8ab0c5d079e01d81e795d2079e58081e7816e079e53b81e78ae2079e57381e789fe079e57e81e78182079e4b481e7873e079e06c81e795be079e2bc81e79232079e30081e7815a079e03e81e7871a079e05081e785b6079e3ef81e78e82079e5b281e782fe079e5b181e79052079e42281e78e32079e41081e791a6079e29281e78fd2079e45581e7886a079e26e81e7961a079e0a281e784ae079e2ce81e783a6079e0f3872485b7030416dcb0105b72ba416dc4ff05b72bf416dc0b705b729dc16dc57105b72b9c16dcadf05b7246416dc46b05b7132416dc16105b7137416dc8d31659036657480d99602036605b80d989fe036657e80d98182036622580d995be036648c80d982fe) (ReplayFast.packedGroup 6 0x11ee221847a8c47188c57b439f873e00ea2c2c0b715ed135609984d484030fd4100c58504010ee61dc8af48c4b077c312c7ed0e5901062b980418b0601020d6c1b90359135631284d58f9e2baa18ec249063b1ecc18ec31d09ab1354651473b8b6a089237fc7b91601194e58086538842194e48586aa8c6b2bbc31ac1610e21179e58085e7922a2cd22e3c44f0939149e580852792b2149a2c0c57111a1133614c84cd8bce133226ac7cf0111122e1b9848b888a13b2167caf3059f12e4167446f810211be0d28180885b2bdc216c2710e5908de3968237843a085a0d6c1ad046d083610683d088172b7c580440994d6071a203c7d7080f1f4c327440388861a72183c46f13010a0e531843082832c040a0cae9028302dc0a0c28302832c1c0a0c44d028319540a0c5a502832bfc0a0c141060f00ac183c057060f2474183c601060f1c9c183c287060f15d4183c431060f067c183cae7060f13fc183c6bd060f11ec183cafd060f1544183c8b3060f0814183c78b060f2bcc183c99102d5050605b81418caa05065808141805605060af814180ae050659681418c7a0506201814195ea05060a0830790ae0c1e5558b0882830a0c0a0c65502832c040a0c3070283055c0a0c141080f015c203caf3080f1dbc203c829080f26443ce44038caa100e2a8840395e2100e02b84038b8e100e3da84038ede20a21e2c655078b21bc1e2c3b30a210c1e573830796020c1e32a8307816e0c1e43783078b4a0c1e1b28afe805702dc015c655005700ac183c151060f2b9c183c7ff10dd00ae141802b960e00ae226802b95d200ae1bf802b8e4e00ae01583078aea2b9a015c28300572c1c015c44d00572ba4015c37f00571c9c015c57500570a0c015cb0700571134015c0b700570dfc015c7270057013c015c65500572c04015c5a500572bfc015c06900570c1c015cad900572c24015c403005702ec015c02b070f14441c3c21b070f0eac5a9430785060c1e5838307816e0c1e22683078caa0c1e58083078b4a0c1e57f830789d20c1e034830780ae0c1e4148307934e0c1e57a8307885a0c1e20d830781760c1e3198b0885070a0c183cadf16010a0e57481059602041648c8105816e041639381058c02041605681058caa041602b810590520416082828396020a0e2d2828395fe0a0e1d882838e320a0e3aa828382460a0e40482838fd21462119c04f0467113c119c6c50325087e10f828283830e1c57f415595d605562d980dd9602037657580dd92821ca202bc65500af2ba402bc0b700af037402bc05702ab2c040aac91702ab2bf40aac33102ab169457f410793421262074c9191601015e02b80e995e203a606e80e986e203a605b80e995d603a657480e98e7603a63a380e98caa03a630080e98e4e03a6074810795e6041e2f481078bba041e0cc810795fe041e19881079602041e0aa810795fa041e49f81078c72041e38c810795be2c1a074c74101d32bb4074c72701d3013c074c60101d302b4074c05701d32bc4074c0dd01d30dc4074c0b701d32bac074cae901d31cec074c65501d32c04074c5a501d32bfc074c33101d32bf4074c83b01d318e4074cae701d32c1c074c15101d32b7c074c19301d30f14074cb4301d31c64074c9ff01d30624074c10701d30ecc074c18101d32034074c6531611015e05b80578caa015e02b80e995fe03a62d28b0080af015c074caf301d302dc074caeb01d32ba4074c72701d31804074c0ad01d31d04074caed01d30374074c73b01d31954074c33101d32c04074cafd01d30704074c3b301d324e4074c93f01d308cc074cb4301d30624074c10701d32684074c22701d3109c074c6ff01d303a4183c635060f1544183cb09060f095c203423395da1dba0e0cb010383015c0e0c0dd03830dc40e0c74103832bb40e0c7190edd015e05b805795d6015e06e805786e2015e39d80578e8e015e32a80579602015e0aa805780ae070649f871883332bac0ccc5b314e9015e40e8057816e015e575805795d2015e3a0805795da015e143805781ba015e1b880578e92015e39d80578e8e015e32a80578b4a015e503805795be015e57f80579612015e58380578662015e226805795fa015e24880579076015e57380578812015e0cc805782aa015e49f80578e52015e04080578dde015e26a805788f6015e28d80578816015e183805780ae00b20aac60102ab2ba40aac5dd02ab17a40aac72702ab02b40aacaeb02ab29cc0aac9a102ab24e40aac59902ab25343b140dd8e92037606e81558b022c1a06ec74101bb2bb406ec74901bb070406ec48d01bb02dc06ec65501bb2ba406ec0dd02ab0554119c601046708cc245c7270917013c245c4890917206c245c18109171144245cafd091720ec245cae709170544245c19d0917110c245cb0109172b7c245c48b0ec32bcc3b0c16b0ec3028428c448b9602122e300848b816e122e575848b95d2122e39d848b90d2122e456848b87621c62119c74904670554119c489046727fc119cadf16010556574815592322c0206ecae901bb02dc06ec74101bb2bb406ec74901bb195406ec0dd02ab2bcc0aac1550467122c119cb0904672b4c119c2330ec31dec3b0c71d0ec32b9c3b0c15f103d08ce3a482338e8208ce5768233838208ce06e823395e608ce0aa8233891608ce584823395a6)) (q (ReplayFast.packedGroup 6 0x7ce3a981f38bf207ce28681f390ee07ce0f9828183ee0a0642182818efa0a0645b8ae683e72bb40f9caf303e71d4c0f9c37b03e723440f9c6cb03e70e340f9c44f03e713ac0f9c36f03e7147c0f9c76903e7200c584407d960201f627f807d95fa01f6393807d8c0201f61ab807d80fa25fa05ccb01017305fc05ccae90173120405cc76101732b9c05cc60101730d5c05c407d95d201f62b8807d95ce01f603e81f3960207ce48581f3850207ce3be81f382b619420bac0ff02e906de57481b7960206de30081b786ae06de19c871882eb2bd40bac8bd02eb2bfc0bac1d702eb2c040bacaf302eb0b4c0bacb0702eb24340bacae902eb00ec0bac08702eb1d4c0bac51102eb14640bac17f02eb0eb40bac39d02eb1c640bac175036f1d640dbc6ff036f1d840dbcaed036f06dc0f9c13703e7000c0f9c5dd03e71a840f9c22503e707cc170cb0905c3200c170c76705c3158c170c6ad05c30dbc170c17709d507ce58381f38962139a0dbcb07036f075c0dbcae9036f2c040dbc761036f191c0dbcafd036f242c0dbc6ff036f03bc0dbcaff036f24340dbcaf3036f021c0dbc227036f0e140dbc1b703e72c240f9c4fd03e71d440f9c1f305c32c1c170c3d505c313bc170caed05c32bbc170c44b05c3071c170c4eb05c30514170c51f05c32b9c170c49105c31604170c9ed06f50b4e58082d395de0b4e43e82d38d0a0b4e08682d386ae0b4e2f782d38e320b4e1a282d3913e0b4e1b882d385720b4e57e82d3857a1442140caff05032ba4140cb0105031804140c35705030ce414041a78076069e58081a790fa069e52181a7821a069e0d38a72857b110415ec0ef161d080e043820395e6080e0eb820395ea080e59882038506080e57782038a22080e077820384060af61558aec840700ec101caef04070c5c101c203038d03fe04380ff807603fe57980ff95ea03fe3a980ff8fb203fe2c280ff95d203fe05b80ff960203fe3c380ff81fe0af657682bd8a220af61d982bd875e0af657f82bd85060af639382bd8c020af61ab82bd8d0e0af62bc82bd8ada0af64b782bd85220af63b182bd857a0b4e36d82d38da60b4e43c82d38676253215ec77f057b077c396429195d20a462b682918af20a4601d82918d0e0a4657a82918fb20a463a98291816e0a462c2829191560a4643c82918efe0a460ef872c85072c04141cae9050721f4141c74b160d0a06300828186ae0b4a07fc0ff05032c1c140c2110a21069e38c81a7834e0d82108caf304232bd4108c03b04231f64108c58504232ba4108c87d04231804108c7530423021c108c7870423290c108c50d04230d5c108c0b704230ecc108c3af04232bfc108c8df042321cc108cb0904231cb4108c41304232614108c76304232bf4108c3710a9103fe01d80ff95e603fe57a80ff810e03fe3ec80ff95d203fe3a980ff8f0e03fe58080ff816e03fe3b080ff8c0203fe1ab80ff8a2203fe1d980ff875e03fe07f821185a608461b8821188f20846226848881ff03fc108c51904232ac4108cb1504230d0c108c421050107ee10881fb899e0b820edc3af0a21075e05b829683a321845734087873e021e57680878846021e0e88087810e075e05b81d790fa075e57981d78076075e0af81d795ea075e3a981d78e5a075e39381d783be075e1ab81d795d2075e58081d7809e075e08681d78326075e0ce81d78d0a075e57781d788a2075e22181d78cfe075e5bd81d795fa075e34e81d7917a075e22e81d795fe075e53481d794ba075e2f781d791de075e49981d79056240a0e8caed03a32c1c0e8c44d03a307440ebc6ff0f21074657681d182be074621881d1809e1c9a043caed010f057c043caf3010f00ec043c1d1010f2dec043c87d010f0d5c043c685010d074657981d195da074643e81d183a2075e0ed81d78076075e57681d782be075e57a81d78ea6075e1ab81d79602075e34381d78f12075e30081d78d0a075e05681d7810e075e33e81d795ce075e45e81d78506075e57f81d783f6075e23481d78bde075e52181d785ae075e38c81d794e6075e45d81d79156075e0dd88f2810f2c04043c08703af2bfc0ebc85d0521074657681d190fa074657981d1807607460af81d195ea07460e881d783ae0af615e8417810e105e23684178a8e105e57f841795ce105e20b86498c921e6e43a8b00857b02dc15ec2bd0845192601d864995ea19263a986498c021926539864988d2192616b864995461e6a15ec2bd0c93077c39642bd83ae0af60e882bd80760af657982bd95ea0af63a982bd926625ba0edc03b03b70d8c0edc64903b711b457341d583aa076e0ed82bc838b07143e9c1d705791f2672e87c88f9f299c3e7c05d04351ee629189728f6b1af4337478990fa1c9a337ca5b15d911e61d7847988f22c02048c09115d105e60bc8aee891f123c57b44d590762ba217ec05705f90b9e32a866e85bb04bc26a428996120a26579828995ea0a26401828884232b9c108cafd04230ac416e41b383660b9a048c09104210a0e1418aec82f305e4576407f887201fa3bdc83d161103c609880f0846b08d4576442f941a10ba0f7c1ef15e119ce3398aec8abb157439745818b022bb222fc45f15dd139648c84e48ec3246448e47498736293207cc0f915d91d1e02382088beb17d458345678ace2c1a3a0c12d1119) (q (ReplayFast.packedGroup 6 0x2f605e81f789e207de553882883eb0bec0fac36f03eb115c0facae903eb1c9c0fac1d703eb19bc0fac21b03eb067c0f9c57503e71acc0f9c1ed03e7088c0f9cae703e702f426541d78292075e0a08aee83772bb40ddc57f0ad5069e57681a78326069e490841082eb1d7c0fa40d181ae03460ba80d181a2069e2ce81a7860a20220bacaed02eb18bc0bacb0d02eb1b3c0bac0b30c0d04a64478866824b11044a440ff8b4603fe2cc80ff81fe04963aa812582461c6208ec4fb0e8503fe57480ff95da03fe58680ff8c5e03fe26286ce81a72c1c069cadf160102f640980bd95e602f625c80bd897602f64d380bd95ea02f627980bd961202f640880bd862202f605d80bd955e18ca05cc7f301731fec4d240b18fe202c608d80b18ff202c657980b18d9a02c658480b189661632043c6ff0f2101f6578807d8176236a024c125023900c641a8726802b0194470400784e2001e13480078b0a001e05b8007800e00560ef872c800f00c4003caf3000f00ec003caf5000f1d4c003c087000f1614003c0b7000f001c00ac01500932bbc024c78700932904024c87d0093290c024ca730093012403ec34b00fb2bb403ec2110a210126577804994fa01260ef872c80632bcc018caf5006301f4018c03b00631d4c018c08700630054018caef0063001c018c55100632c1c018c03100930124058caed0163013c058c0b101732bf405cc0b9017b22f457f40b98b5e02e649e8ae681632ba4058cb0101632bb4058c76101630fbc058cae701630544218404980fa012600a804995de012605880499602012627f80498506012657e8049809225ca058cb7512c901261b7804981620126579804995ea012657480498076012630080498bd2012658080498d0e01261ab804980fa012604380498ea6012600380498f0e012600a804995de0126018804981a6012639080498db6012645e804995fe01262f7804881632bd4058c03b016300c4058c0b701631ab4058c45d0e59012657f80498ada01265778049960201263908049944601263698049915601263b18049929a01260948049830e1cd2018c2830e4d005600a803185061c9a00ac01500632bb4018caf300632bd4018c1d7006300ec018c7530063021c018c8bd00632bfc018c00700631e1c018cb01006300c4024c87d00930434024c2d30093290c024c1a7009311a4024ca73009306ec1484031802a00c6576803195e600c657a803195d200c62b8803195ce00c601d8031960200c627f803195fa00c606080318ea600c60438031800e00c62a8803182b600c603e8031810200c605e8031804e00c615680318062012645e804995fe01265838049921a01264b98049843601261b78049807a012602480b1961202c640180b18ac602c62e680b18bd202c62fc80b18bde1082024c04911d90056579801595ea005601d80158ea600562c28015800e005605b801580fa0056040801587d60056396801583be005639780158df600564b7877e800f2bcc003caf5000f075c003c03b000f1f64003c087000f2ba4003c8bd000f2bfc003c2d3000f2c1c003cb01000f01f4003c081000f25bc003c519000f05fc003c015000f1bfc003c647000f242c003c761000f2bf4003caed000f02e4003cae7000f02c4003c5a1000f2db4003c571000f2cac003c559000f1264003c5e1000f03fc003c44b000f071c003c1cb000f0e34003c4eb000f02a4003c047000f147c003c095000f0dbc003c229000f2c24003c00702eb200c0bac42f02eb253c3c640ff95da03fe2b880ff95fe03fe2c080ff962203fe34b80ff8d1e03fe36b850081732bcc05cc1d701732bd405ccae901732bbc05cc8bd01732bfc05cc2d301732c1c05cc2af01732c0405cc17f0173146405cc90d017301f405cc0810173072c05cc4c9017302a405cc22901730f5405cc43901732c2405cc4eb0173200c05cc36f0173213405cc5cd01731aac1c6401595ea00560eb801595e600565748015807600563ec801595de005645e801595fe00561698015960e00562888015873a00561d6801581da0056580801582fe005628c8015921a005603e801581020056393801588420056584801589de005605c801595ce0056240801595da005627f801595fa00561578015802a25ca05cc0b701730fbc05ccafd01731ee4396407d80fa02e60eb80b981da144203ec1d700fb2bd403ec0ff00fb080c03ec40700fb2ba403ecb0100fb021c03ecaf300fb22f403ecaff00fb0b4c03ecb0700fb243403ec17500fb144403ec51900fb05fc03ec0ef00fb01f405cc0b903e712040f9c72d03e71d840f9c41d03e710840f9cafd03e71ee458440b995de02e658080b9960e02e648680b995e602e604380b995da02e62ad80b989fe02e657e80b9838e02e61c680b9850602e621080b98bf602e62ab8b0880fb075c03ecaf500fb03fc03ecaf300fb2bbc03ec8bd00fb2bfc03ec2d300fb2c1c03ec51100fb03bc03ecb0100fb05fc03ec51900fb243403ec03b00fb2ba403ec08700fb1d4c03ec4fd00fb128403ec0b900fb2bb403ec4ff00fb2bf403ec07d03e7242c0f9c1f303ef12640fbc0c103ef15c40fbcae703ef1ff40fbc02703ef056c0fbc77d03ef07dc0fd41f3960207ce57481f3921607ce37f81f3807607ce57981f395da07ce27f81f395fa07ce04381f395ea) (ReplayFast.packedGroup 6 0xce419dcaed06770524168433995d20ce63a6833985a20ce60ad833988ee0ce65738339952a0ce637f83088127064c049c09303390b461688216866f0f5c580431b816e2baa18bc1e1062f148418bc4c7062f0d3c18bcaed062f2ca44ce404180822bb2188cd1f06233484188cd17062315045a3430596020c16458830592821082173cafd05cf0dc4173c90d05cf171417742e195d60b863f2819885a7291c37842cf894a2bb2156c78115e10a565ae84a88523246454d42818fb20a063ee864e84eb2d14578426f961209be03d826f80f209be40b826f80ea1032108c07b042301e4108c817042301d4206420387ba2c1a0fbcaeb03ef1f9410b418d84ea1cb20c1c727030712fc24c416d8ea61bb2082c15f020b052451b40ff809e03fe24c80ff95d203fe39380ff863603fe2f480ff92161c02058c44f0163112c24b40a3831a125a04cc37101332cb438c406d816201b607f806d95de01b60a0806d95da01b6173806d95ce01b605b806d95d601b6574806d820a01b6590806d95fa01b6597806d889601b6580806d8e9601b602b806d905201b614a806d8ffe01b6493806d8e3201b6410806d8eaa01b624a806d915e01b645c806d821201b6394806d95fe01b6040806d8c2e01b6153806d862601b61cd806d814601b60b6806d95e601b6036809983c601fe03f822880db2b9c036c09900db08a4036c2e900db051c036c4ab00d905b605b816d95d605b63f881c281ff02c407fc18301ff041407fcb0101ff1ffc07fcaed01ff2ba407fc0b701ff2bac07fc16d01ff1d2c07fc63d01ff13fc07fc80501ff1c9c07fc60101ff1c6407fc75501ff1a0407fc0c501ff2bf407fc56d01ff15e407fc10101ff0dc407fc12301ff112c07fcb0d01ff03fc0fbc48903ef1ce40fbc47103ef046c36641838282060e05881838292060e3978183810205b605b816d8ffe1ca207fc0b101ff2ba407fcaed01ff041407fcb0101ff1ffc07fc74b01ff02dc07fcaeb01ff0c2407fc82101ff2b9c07fc4a901ff117c57f40b995d202e657680b9829202e639780b9810202e625380b98e5202e633080b9809e02e65b787ee816302c405ccaed017303fc05cc44d017305b405cc6ff0173127c05cc0b9030505b605c821081ff02e407fc183160d02e60a080b995da02c605880b9960e02e60fb818281632bc4058c0b701632bac058cae90163080c058c71d016305b4058c1410163015c058c483016307dc058c82901632cb4058c0b101731e4405cc4e9017302e407fc72901ff1bfc07f416d95e205b6101816d8aa205b60ba816d8e3a05b605b816d95de05b60c1816d842205b6596816d8dfe05b6394816d8c7a05b6040816d8e5e05b60e5816d808e05b60b6826f878609be57e826f88961e420b6c6ff02db0a540b6c0b702db2bac0b6c83502db05b4137c8170f21080e57882038cea080e5738203816e080a108c18304230844137caed017b2c1c05ecaef017b02dc05ecb2d017b1ca405ec081017b1cbc05ec837017b2bf405ec0bd0a310846574821195e2084630082118e4e08460c18211960e08465778211852a084605b82118bf608462bf821195ce084657e821196c6084622982118406084622582118aa20846596821182ea0846394821191a6084641082118102084624a82118e9a084639782119052084602382118f1615ea0c1caef03072bc40c1c295030702dc0c1caeb030707ec0c1c601030709bc0c1c4a503070c240c1c21103072bf40c1cae703072d8c0c1c4530307080c0c1cb2d030714440c1c519030715440c1c9290307234c0c1c0f5030702a40c1c17503071e0c0c1cb0f03070dbc0c1c79503071d340c1426f95de09be578826f95d609be576826f844609be12f826f8e5e09be07a851084472cb4111ca43044718f4111c2d70ea90846578821183f608465778211852a084605b821195d6084625282118612084657e821195ce0846225821188a6084610182118e3a08462a882119502084659682118a22084628c821182ea0846410821181ea084605482118e9a08463978211866e08460a2821190520846366821187da0b3a101caeb04072624101c0f50a2107ee57480e883ef2ba40fbcaf103ef02dc0fbcaeb03ef05040fbc05703ef2bb40fbc82903ef19b40fbc51903ef2cb40fbc52503ef1fa40fbc72903ef2c040fbc91901fd041608281f795de07de58381f795da07de25281f795fa07de05b81f795d207de59681f78e5207de04081f78e5e07de0e581f782ba07de13781f78e8e07de07488d2820b2ba4082cb07020907ce0af81118222279a0ebcb25160102f622b80bd817a075e57881d783e6075e27481d78b7a075e37f81d683eb013c3da41f3816e07ce57581f3817a07ce57881f38fc207ce57481f38b7a07ce58081f38dfe07ce39381f38aea07ce57381f3828207ce57781f3894611820ebc1d703e72b9c0f9c14b03e7050457741d7816e075e57581d78fc2075e04881d783ae07ce44381f3815207ce3ff81f390de07ce39f872883af0f1457740bd88ae02f603480bd89d202f61bf80bd85f602f60fa80bd8e4e02f605e81d783ae07ce0a481f382822bba0ebc36f03af115c0ebcae903af19bc0ebc19f03af07cc10b40bd960202f605b80bd95d602f657480bd8fc202f60eb80bd8cde02f62ba80bd8d8202f657380bd8176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7561d781d59d2a075657f81d59e96075600381d59612075658081d59152075678481d5899a075633581d5966e07562c581d583aa0fb634983ed8da20fb642783ed888212221f5cae907d714441f5cb0107d724641f5c3b30e31043e08783eb960e0fae57483eb96020fae48c83eb88fa1442003c3eb000f001c1f6c0b715ed0fae05b834287bb02dc14b43d58c6a2c3a1e4cb010793246438c43c5809a067a103c2070e3d0f0e1b783c394ae13a2169c38505a725b4169c84705a50cb656a875a821f02dc087c32d021f043c584435b809e0d6e0608aec821f2c04087cad5021f0f0c087cae9021f00ec087c511021f22f4087c3b3021f0e74087c479021f11f4087c10f06b722041adcaff06b7194c1adc6ff06b71d841adc4e706b7000c1adcaed06b708941adc4bb06b500be153802e87870eb428843938d3e2c1a1bec28116610d6e4a7835b92aa0d6e45c835b95aa0d6e574835b95e60d6e098835b8eae0d6e2ee835b89320d6e3b3835b8d5a0d6e358835b8d160d6e34b835b8dae0d6e51e835b95820d6e55c837c81932bfc064c8b901932b54064cae901932bcc064c9410193238c064c6530193149c064c13701931d5c064c5dd01931a84064c767019315b4064c57901931a3c064c68b01931a5c064c4d701931824064c59b01931b5c064c0c90bad0d460288726869b077c1a6c271069b225c1a6c8f916450d16574834586ae0d162f48700867f230c19fc8ad085500c601884988673057c19cc66d067319d419ccaef0673268c0e343378ea61d9217ac32505eb2b3417a432d95ee0cb6003872c8637177c2f64317889a0c5e225831795da0c5e27f8afc85fb2bdc17ec057068d0b961728ae885a313ec3a140e595e2039626380e596520392161c35115d50a0e57482838e5a0a0e1d3860084f30bf457b41f795ee07de134872c83b70c940edc2f503b735240edc9cf1a7106de11380ed92462bc2061c3b301870dc4061c0e90841018e0fb806383b6018e03180c387ca030e57980c38f62030e58480c394ae030e28880c38766030e06180ed95d603b601d80ed90fa03b63bb80ed8d022a62061c1f70187076c061c0630187030c076c3e501db2bcc076c72d01db09e4076c51901db187c076c51101db0ecc076c0ed036f06dc141c37105071c64141cb0105072454141cafd05070e34141c2a1050711d416140ed80c603b639680ed852e03b60ae80ed8a2203b628c80ed848a03b612580ec83ef018c0fbc72d03ef0a5c0fbc51103ef14640fbc24503ef092c0fbc28303ef0574076c21b01db151c076c0ed03ed0a0e583828385060b4628882d187660b4603182d18f620b4658482d196020b4621082d186e20b4648682d1836e0b4657f82d1917a2baa161c143058716fc161c7e506b5076e0868b00836f030c0dbc543036f0d640dbc519036f13e40dbc4dd036f0d340dbc7e50b7d030e57480c3836e030e58380c380c6030e06181db95da076e0a481db8e5a076e1f281db8f62076e13c81db95e6076e58481db94ae076e56781db8be2076e57e81db92f6076e0ed82c38ed60b0e3bb82c38ace0b0e37e82c283b705240edc21703b7091428c41b780c606de06181b795da06de0a481b78e5a06de0db81db842e076e1228518836f030c0dbcaed036f018c0dbc7b1036f2c240dbc3e5036f2bcc0dbcae9036f0b440dbcaeb036f076c0dbcaff036f2c040dbcad5036f1d840dbc90d036d0b4603182d181860b4657682d182920b4639682d18fca073a161c91308b1073e28c81cf8496073a061c06301872bdc061cae901870b44061c26301872bcc061c26901872c24061c0c305872c1c161c9cd05871004161c9191601030e03180c395ee030e16880c384c6030e57980c384d2030e58480c3862e030e58080c395aa030e06182c395fe0b0e48681b68187030c161c31705870b44161c8bd05871464161caeb0587092c161c7e5058717ec161c56515cd030e18b80c38586030a18bc2d1062f0b0c18bc3170637085c18dc2450a310c5e031831795ee0c5e574831785a20c5e131831795e60c5e37f8317952a0c5e134831796120c5e13c83178ed60c5e3ba831796020c5e48c831795aa0c5e485831791fe0c5e3b0831789ce0c5e1b783178ac60c5e1be83178bf20c5e2ee8317929e0c5e1c983178d8e0c5e1e78317943a0c5e3928b18818712dc061cae90187085c061c3c9018716fc061c1eb01870c24061c72701872b9c061c57f0187030c18bcafd062f0abc18bc229062f019418bc225062f13ec28c42d180c61cb2161c14305870574161c2c305a312dc168c22905a30b4418bc6ff063d0b460ad82d18bf62b9a161c15b05872b9c161c87d0611018e32a80638636018e3f08063866e018e2df80638672018e03182c3960e0b0e25b82c385a20b0e3ff82c38a320b0e40b82c382ba0b0e41082c38dfe0cb2031c33900c70c6c031c7e100c716fc031cb0100c70cdc031c65500c70c5c031c2c300c70b44031c7ff00c71464031c49100c71224031c15d00c72134031c06309d90c5e5808317862e0cfe48c8ae8862f0ce418bc345062f2c0418bc31b062f1f8418bc33f062f0c5c579433f866e0cfe2a5833f96120cfe15f833f889e0cfe19f8488868b19541a2c31b068b1f841a2caed068b0524168433b89e6146219cc31b06731f8419cc6550673) (ReplayFast.packedGroup 6 0x2be44880af815e04260a4810984be04260a5810983160426578810995ce0426521810988c6042620281098c1e042611e810990260972057c213015f0984057cb07015f0374057c74d015f2734057c0af02132bfc084c15f02131904084c92f15d102be00380af807602be0bf80af960202be10280af95be02be45c80af928202be0aa80af8e5202be3ac80af810202be40280af90be02be2d580af821202be0e580af8e7a02be57380af808e02be32080af8d9a02be0b080af823602be05782958b360a564ac829592b60a5629e8b0881bb2c0406ec26101bb2c1c06ecadf01bb05fc06ec0dd052b273414acb07052b2c0414ac36f052b2b7c14ac783052b246457440dd800e037601d80dd86de037658080dd8922037604a80dd8572037657f80dd81ba0a562d58295852a2b9a15ccb07057323dc15ccae30573294457e4261842609861308790852b001c14ac03b052b2c0414ac941052b18dc14ac081052b2a4c14ac5b3052b051414ac0a503950986130829584260a56003829580760a56580829595be0a56248829582fe0a5627682958ffe0a5604a82958bce0a56394829595fa0a56040829591ee0a5657f829595260a562d982958b560a560e5829595ce0a561c5814484c3098414acb09052b05fc14acb01052b1d3414ac205052b0a5415cc9a705732aac57a4295842613b2130c21304c313b4130c00704c300ec130c21304c32c04130c74d04c305fc130c20504c31fd4130caf304c32b84130c43d04c32bd4130c1df04c312ec130c79104c31ffc130c5e704c31ca4130c63d04c32bf4130c80504c3226c130c29504c3134c130c2610573167c15cc8e9057305745424295800e0a56394829581020a5631e829595e20a562ea82958e3a0a5607d829595060a565218866847709ec11dc14b13d5084e5808213842608ee11d829595e60a5656f829595b20a56583829596120a5625984e8847708ec14ac6ff052b2cb414ac17f052b1d3414ac829052b1d5414ac86b052b001c14ac109052b05fc14acae9052b1ca414ac63d052b1c9c14ac0c5052b18bc14ac7e90a3108ee01d823b8dfe08ee244823b86e208ee509823b852a2bfa109c21304772bfc11dc007047708ec15cc6ff057305fc15cc2950573279415cc7f305731fc415cc81305731f1c15cc86b05732ba415cc72705731ca415cc6b90c5d0a56580829591ee0a5627f8afc847705fc11dc81d0477205411dcb010477081411dc8f7047713fc57e4213842608ee003823b807608ee37f823b82fe08ee580823b852a08ee56c823b928208ee248823b961208ee50d823b95ce08ee2a9823b90be0fda109c21304770ae458042138076084e37f8a1283ab1d4c1a7417f880e05fe57a817f807605fe3f0810f80c62bc2079caed01e70674079c41101e710ec44340ef960203be56a845481cf2c1c073c49701cf247c57440db83ee2c22061c007194100ee57580078076001e57e8007917a001e57f8007800e030e58480c38c8e030e58080c39162030e0bf84208077030c01dc6ff007700ec06dc87d1359030e06180db95fe036e1d785108187001c061cb090187030c06dc42101b70ecc28840c38076030e22880c386e2030e58080c39172122205bc6ff016f17e4197403b807602de28880b7960202de00380b7961202de56880b7960e02de1d780b795fe02de1d980b7921a02de21080b78dfe02de18b87908077108c01dcb0100772ba401dc03b016f246405bcb07016d00ee576803b8076030e00380c39612030e08780c38a22030e1d980c39602030e2fa80c3862e208201dc10f0077144401dc3b300772c0401dcae9007700ec061cb0701870c5c061c821016f2c043a5403b807602de08780b795d202de22780b78a2202de00380b7961202de061848880772c0401dc03b016f2ba405bc10f016f144405bc007016f2c2405bc0c3016f0c5c244403b95da00ee580803b95d200ee48c803b821e00ee288803b876600ee01d80b7800e02de58480b7937602de42480b78f0602de52180b787d602de05b80db95ea036e06d80e78502039e1d080e78eaa039e43380e79576039e55a80fc81b7144406dc36901b72bf406dc37101b70ebc06dcaff01b72c0406dc3dd01b70af415c40b787d602de1b880b7821e02de28880b7816e036e17180db81de0f7205bc03b016f2ba405bcaed016f043c05bc511016f0e7405bc3ad016f2c0405bc919016f26ec05bc007016f2c2405bc2c1016f1e0c05bc36f016f075405bcd99016f2bcc05bc849016f16dc05bcf79016f0a6c05bcf69016f196405bc3eb016f31e405bc327016f290c05bc31d016f0ecc05bc39f016f02dc06dce1501b703cc06dcca301b7036c073c28101cf14ac2a840db95e6036e13180db8a22036e1b480db86e2036e07380db9a8e036a079c0b701e703cc3e141d595e6075613181d583c208ea073c51101cf0da4073cafd01cf0dc4073c3af01cf2bfc073cb0101cf0f74073c2b901cf1464073c0e703ab11040eac85109b9036e73480db9a2a036e1fa80db90aa036e10980db8b22036e6da80db9bba036e33380db8cd2036e69e80db95da036e28880db873a036e1d680db864e036e06d81d58112075614c81d59a3e075617a81d59b5a075633181d58cf2075634481d58dca07566d381d58cba075633b81d593d207561f081d595fa)) (q (ReplayFast.packedGroup 6 0x236579808d95ea023601d808d84f202363f0808d80da26a2011c03b0047001c011c7e100470114011c2790047123c011c95300472bd4011c023011b2c1c046cb2d011b1ca4046c081011b1cbc046c1cb011b011c046c1b1011b2404046c817011b0dc4046c49f011b1bfc38c40239486008e25280238046023639381fa8047001c011c03b00472bf4011c04500471f84011c95300470f1c011c279004715c4011c6b700470304011cae700472c04011c9190047008c046c15b011b16ec046c129011b0ecc046c94110f501160468045808a028e57480a392322c02046c08d01470114051c0a3031f1bfc0c7caed0b79028e0c780a3811a028e57680a3808a028e37f80a38146081654189ac81470234051caed014705fc051c25f0145063e57e818f808a063e583818f923e2ba20c5c6f30075052e01d814b95da052e0a4814b8fc6052e573814b927a052e583814b92322c0209cc0070273126409cc18f0273268409cc1390e51041e00385a68173001c05cc08d01732bb405ccaf10173011405cc17f0173050405c40e795e2039e10b80e78a32039e4b780e783da039e122877e815f05843cc40a5800e029602780a595d2029648980a5920a041a022cb2d008b001c022c08d008b2bb4022c17f008b0114052cafd014b1354052c141014b2b9c052c481014b020439440a38076028e0bf80a382821022022c08d008b2bb4022c2fb008b1144022c04501472b9c051c14b03250116046804595da011617d804588a201160c98045800e0116046804595da011617d804588a201160bf8045829a0116473804594360116394804595fe01160408045866201160e58045892a01160528044811b05fc046c0af011b062c046c057011b1d34046c81d011b028c046caf1011b039c046c205011b03a4046c08d04bb050c12ec51904bb137412ec3710e3108161d9851081cf039c102c3b30a2105861d9816186ba1452073c00701cf039c0b0c18b02c320740b0c05702c302bc0b0c17f02c30584102caf5040b03a4102c08d040b1ca4102c081040b141c102c703040b10cc12e4161800e058601d8161831605863a6816180ae05860bf8161815e05860748161811a058623181618c22058630c81618e5205860408161961e05865aa816186d62bf2074c0070409039e00380e78146039e0c580e7903a039e02b80e782fe039e0b080e7815e039e59680e781ce03a657a80e981d20816464872e81d3001c074c03b01d32cb4074c13b01d303a4102c96f040b2bc4102c08d040b050c102c229040b118c102c5c3040b192c102c4ef0a3103a637f80e9863e03a60748ae881cf05fc073cb2d01cf1bfc073c18b01cf015c073c0af01cf039c102c31f040b03a457440e7800e039e38180e781021ca2051c0070147062c051c81d0147015c051c17f01470584051c0af01470814051c0a301cf2cb4073c96f01cf039c130c64b04c304ec130c23d04c3098414ac703052b02041ef426181ce098637f8261815e098618f8261886a09864de8afc847b001c11ec98715e9084e00382138e06084e040872881cf00ec073c17f01cf1444073c18b01cf1d34073c81d01cf015c073c0af01cf03d4073c40901cf141c073c08d01cf1d1c04c40a38316028e40e80a3815e028e22780a38146039e21f80e78882039e0738afc814700ec051c18b0147015c051c17f0147028c109c507042703d428840a3840a028e58480a38316028e3a680a3903a028e02b80a382fe028e0b080a3815e028e22780a38426028e58380a3892e028e051823d893a08f6529823d84ba08f657a823d847a09860d68261886a09864de8afc84bb113c12ec0e704bb0acc1ac423d92de08f607e823d807608f6003823d95ea08f63cc823d8efe08f630c823d8c1a08f61c7823d810208f657e823d96aa2c3a109c03b0427062c109c057042705fc109c0af0427084c11ec817047b011c204421381521462102c007040b062c102c74d040b015c102c17f040b02bc102c20504272bf4109cb5504271104109cb0f04270204109c7ff0e5108161028213842608f637f823d937a139a109c18b042702bc109c17f0427113c109c16104272074109c213047b112c11ec2c515f9084e5838213892e084e4b782139486084e5558213842608f6579823d80da0efa109c03b04271f2c14242058316081640e820582fe081603682058546081629185188353001c0d4c7290353201438e418b9602062e0bf818b82c2062e057818b9052062e086818b862e2c1a0b0c81502c3077c0b0c17f02c301b4151411b85fe046e370811b95e2046e17f811b8c8606a2084c51d02131d0c38440af800e02be01d80af960202be13080af960e02be56f80af82fe02be0578109891204261b88109892204265968109904204262f381098e5204263ac81099212042657e81098102042647b810995fe042642f81098b560426573810982b604262a98109961204261c2810988b6042607d85d481bb2ba406ec919061102be13080af960e02be10980af815e037659680dd9602037656f80dd9126037657e80dd95ce037657480dd923203761e480dd86a20aea057c03b015f001c057c0af01bb1f8c06ec17f01bb2cb439440af965a02be00380af807602be0bf80af960202be3a680af840a02be0ef80af84c202be58380af939a02be06e80af95be) (q (ReplayFast.packedGroup 6 0x25bc04fc761013f15f404fc867013f290c04fca47013f25cc04fc07b013f0eec04fcae7013f0e2404fc9fb013f0ee403840539602014e5cd80539182014e57e805395ea014e0798053889a014e04f805395e6014e0a78053889a014e57480538e3a014e3c3805382ea014e1f88053964a014e42e805395fe014e460805395fa014e3738053889a014e574805380a603fe39380ff833e03fe2d880ff82d603fe57380ff8e9203fe1a480ba81e7001c079c03b01e72ba4079c04501e71cb4079c15f01e72014079c1f501e71ca4079c4a701e70ecc079c93f01e725e4079c51501e7170c079c60301e70d741d3409f800e027e574809f8ea6027e12f809f8f0e027e07f809f8326027e592809f8d7a1c9a04dc03b0137001c04dc04501371cb404dc1f7013709c404dcaf501372bcc04dc753013703fc04dc1050137067c04dc193013701d404dc69901371ca404dc34d013720143c3407b807601ee003807b8a3201ee288807b830201ee03c807b910e01ee0e7807b8fc6292a03cc03b00f302a403cc4f900f3072c03ccaf500f31f6c07a403995d200e601c80798ec22c0201cc03900eb0ecc2884039800e00e601d8039960200e65748039887600e602280398e5a00e601c8075961201d60fb807584e201d61088075895e01d657a807595e601d62748075927601d63938075820a01d608680758fc601d60278075935601d638c807595ce01d60cf8075813e0b9a01cc03b007310ec01ccb010073108401cc3710073217401cc48900732bfc01cc8c100732bf401cc065007301d401ccaf10073235c01cc1490073046c01cc21700731f8c01cc081007300e403ccae700f3042403cc4bd00f301bc03e407595d201d621d807580f601d603c807580ea026e04d80f395e603ce0b580f38f3a03ce39380f38476074204dc03b01372c0404dc421013710ec04dc3710137122404dc8c101372bf404dcad501370dd404dc85d01372bfc04dcae9013701e404dc287013729cc04dc09b01e713a4079ca4501e714fc079c0f3031f0aa4361409b8876026e1b8809b8912026e460809b8136063e048818f85ce2b9a0c0c03b0303001c0c0c7e511cd05fe578817f829205fe10b817f848605fe08d817f8102074a0a5c35d0a3104a61ae85188237001c08dc93b02371ca4083c06315e903be022872c817b03bc01d40b9889a1032049c1ed03a902361da8b0080db2d04036c2f100db3524036c9cf0b25008e011806d80da023648c8b0080db008c036cb0700db1d2c5804023814a008e011806d80da02e2011c03b00470294011c27900470f1c011caef00470234011c02301272bc4049c30901272b9c049c993012502e601180b9814a02e604680b9817202f655b8aee814b1954052c17f15dd024e01d80938046024e05c809384f2024e577809382fe024e59680e8811b2bb4046c055011b0504577405582fe01565768055804601565788055811a0156583805580aa024e48f809395fa024e04980a582960292049caed01272bc4049c149012711440c9405580aa024e57680938046024e57880938292024e0468093892e024e119872680ab001c02ac0bd00ab05fc02acaed00ab008c02acaf100ab052402ac08d00ab2c1c02ac05501271c9c049c601012708cc049c72f012711bc3c1405595e201560bf8055923e0156489805595fa015602a80938296041a02ac00700ab00ec02acaed00ab2bc402ac14900ab085c02ac91f00ab2bf402ac97b00ab0154049ca6d0127244c049c905012707b4049c17f01271264049c04f0127064c049c09302371cbc08dc44902370c8c08dc08102370ef408dc7290237129c08dc85b023706d408dc60f02372bd408dc35902372b2c08dc98f0237096c08dc8650ac502f60a08aec811b008c046caf1011b2bb4046c08d017b2bbc05ec17f017b052405ec0b9017b1eb405ec4c3017b046c05ecac7017b236405ec193017b013c05ec72703ad02360a08aec810f064c043c287010f09ec04340238076008e0468023804602f613c80bd8fc202f60368ab6814700ec051c15f01471cbc051c0f50a21008e00380238076008e3f08023811a008e5778023808a008e4a980238146008e01180bd817a04a63948129810204a657d899e817b0ecc28840a38076028e01180a38fc2028e05180bd817a04a65778129808a04a63d68129807604a637f81298fc204a63c88129886604a62738129934e04a657a812984262cb205ec0a3017b1bfc05ec023017b120c3c840a392322c02011cb0700470c2c011c03b0047001c011c7e100470234011cb070047028c011c78300471a94011c023017b2c2405eca43017b0c2405ec4a5017b180405ecae7017b2bf405ec1a5017b152c05ec181017b2bd405ec081017b1ad405ec8590381028e2fe803a811b00ec046c7e1011b2bb4046c141011b2bbc046c08d0147097c051c0a3017b10c405ec04f017b0a1c05ec139017b020439740a38076028e3f080a395da028e0a080a395de028e04680a384be028e58380a38616028e39380a38466125a046caed011b028c046c0bd011b023458340bd8dfe02f622680bd95061e42051c007014700ec051c7e101472bb4051c1410147028c05ec2230c01028e01d80a38fc202f2046c9191601008e01d80238fc2008e011808d95de023602b808d905202363fa808d8fda) (ReplayFast.packedGroup 6 0x2c041f8c77707e32b541f8c38f07e30fc41fbcaff07ef0ec41fbcb6109110fce06983f38f220fce58083f181a60fc618b8b0686b31ddc1acc0d306b30fb41accb0906b32bd41accb0706b30fc41acc31f06b10fc607783f1896e0fc637f83f196020fc656a83f180ea0fc607483f188420fc604083f186e20fc628c83f189120fc612583f187e2205a1acc0d306b32c1c1acc4b706b31ddc1acc79106b301d41acc0e906b310fc1acc81706b302041acc35907e3050c0e943ed95562bd2069c0d307db2c241f6cad11601034e53f80d381a60fb620d83ed95ea0fb652183ed8eee0fb628883ed86d60fb634283ed885a2bca1f5cb0707d72b6c1f5c2c90f050f7e0e78ae687bb2c041eec13516990cfe3b8833f813e0cfe0f6865a820b2c04082cae9020b2464082c20514e500ee082803a806300c401d4311867e00ea003c0070c790c16182803a8187030c18842e1800e0b821a2c00706890326064803a8587001c16143c9818613321e3c7e300750f16260803a877f185c01d4199800e06621dec4090075055600381548777001c2be43b9800e16221dbc7930075070e0e1803a876b001c3d440f181e200ea0d9c03b0367030c0d943af800e1ef20d0c00703410eb600387008753184c01d43a181862d1a14cc0c305310e7e06187b2873b2c1401d4285850a00ea05fc0bf00750e3e00385a48713001c4a240f581ea00ea1c1c0070e510dfe003872886eb14bc01d436b800e1ad21b4ca3700750d561aa803a847f08fc01d40e181c200ea1a8c00713410d364f0803a865f001c4374327936600ea06fc0df00750c8e0038898863b001c4c3430b800e24ea17dc0070f890bd630d803a85e3001c47342ed914200ea173c89500750b8e003886e85a7226c01d42cd8d2a00ea164c89d007502160618084858b001c39442558186095215ec0c307e50aee06182ec85730b3401d42b38b8600ea154c62100750a8e0038462852b115401d4279800e116a130c42b00750976213803a84b7107c01d42438b4600ea11dc5990075088e003863c84270ea401d42118b6600ea102c375007507ee49f803a83eb24e401d41d7928200ea0eac2cd007507462d5803a839f16a401d41b5859200ea0d8cb710075067e3ed803a831f18c401d418b8fca00ea090c0070241060e30a803a82ff182c01d41758c5200ea0b5c6190075053e308803a829718ac01d412996ee00ea07fc007094d03ce003863a81d3001c39440b9800e18fa050c3b70075027e3768af081372ba404dc57f0305014e1bf8726807300ec01cc04500731cb401cc03900a7014c04dcab10137027c04dcaff0137026c050c9411601026e003809b8316026e394809a813f113404fc491013f2ba404fc419013f2c0404fcafd013f245c04fca0f013f027c050c14d014304f4050c887014302e4050c0a101d32c24074c42101d30ecc28a409f889a027e143819280f729cc579407188ae0f12029c00700a7027c029c05300e301c403dc18b0e5101c61d9851080a7027c029c04500a71cb4029c1df00a7014c038caf100e304a4038c14900e3085c038c1ed00e301c403dc3b30a2101c6003807195e201c60a480718e5201c60bf807181d201c637d877e80a7001c029caff00a7027c029c05300e32ba4038c03900e30114038c72d00e303cc038c14b00e301c403dcaf300f709c403dc26300f72c2403dcaf500f715f43294071800e01c639480718c7a01c6574807181fe01c60988071808a01c6396807183be01c603d80718ca601c65738071961201c6038814f83ee053e37d880081ff2ba407fcb0101ff1d8407fc9c914e503ce1d98510813f00ec04fc039013f011404fc72d013f027c079caff01e703cc07fcaf101ff1f9407fc07101ff2b9c07fc07500f503ce00380f3829203ce03180f38a2203ce57a80f3876603ce14080f3914624ea04fc03b013f00e404fc045013f1cb404fcb01013f250404dc007013700ec04dc18b0137146404dc93b0137046c04dcaf501372bc404dc4f901371f9404dc8870135014e003805380a6027e578809f8292027e04f80f380c603ce57a80f3850203ce39780f3810203ce49d80f38766144204fc09f01e72bfc079c85d1601027e01d809f80a6027e578809f8292027e10b809f83da027e094809f808a027e396809f83be027e03a809f8c42027e0bf809f81d2027e0e9809f951e2bd204dc7311471014e01d805395d2014e01c8053808a014e396805383be014e580805390ba014e22680539736014e57f805380a6026e3ed809b8fca026e57a809b80e2026e0fb809b84c6026e573809b9612026e579809b8136027e1ab809f86ea027e393809f94e6027e2ba809f90c2027e4b7809f927e027e443809f8786027e3aa809f8012027e1c1809f85a6237204dcae90ec1014e58080539182014e57e80539736014e4638053889a014e5748053808a014e39680538136014e029809f84c6027e579809f8ec2027e01d809f800e027e574809f9612027e580809f808a027e396809f83be027e1ba809f8c02027e343809f94e6027e2f2809f92de027e49f809f8e52027e31e809f818a027e1e1891a80a7001c029cb0100a71134029c8c100a72bf4029c85d00a72bfc029c09b00a72c24029cb9b00a72ba4029c03900a70114029c72d00a7077c029caf500a7014c04fcb2d013f)))) (q (q (ReplayFast.packedGroup 6 0x68658081a195d2068601181a195b2068658481a195de068657081a18a32068627781a1814a068628881a18b92068607a872e82eb15dc12d4079948601e603c8175959e05d656e817594d205d658481758e5a05d6138817587ce05d6574817595e605d62f4828480f3290c03cc07902eb29bc0bac17503431cb40d0caf503432ba40d0c601034306bc0d0c3a70343173c0d0c753034306841d24175808a05d65548aee80f3290c03cc17500f3069403cc13500f304cc03cc1f900f32cb403cc079047b1c6411ec271047b28cc11ec8290e5907e657a81f995e607e63a981f990722ba20d2ca43034b2cb411e4175948605d63c1817582ea0696596823c82eb06943004111847a0446078811183ea089a06ac00715d101e65848079840a01e65808079960e01e61138079852a01e61c2807994aa01e63c78079942e1e0a014c1750629001e01480078eee001e03c800781aa001e003811183be0446011872c800f00a4003c0070223008c39640078eee001e014800780f2001e06a8007800e04465838111948604463b88111822207e60fc823f8c4e08fe57a823f825608fe392822283f32c1c0fcc0d503f307e411fcaf5047f09a411fc26b047f14ec11fcab9161107e658381f981aa07e609581f9844607e61e881f9876607e61288512825705ac095c14f02570acc095c8310257295458441118eee0446014811180f2044606a8111800e044658381119486044652081118ee20446088812b95ea04ae09581f984e207e658481f9847e07e61e881f9926607e629981f9856607e60fc85b6847f0d7428c41af95ea06be1e881af874e0aca09dcaf5027705ac3d2412b95ea04ae579812b8ac604ae286812b8bd204ae142812b835e0c72088c777022300a4088c07902230354088c00702232c1c088ca4302231dc4088c2690223098c088caf30223158c088c5dd02231434088c5e902230b84088c1bd02232bfc088c3b10445001e3bb8007800e04465968222800f2cb400340d1820604aa003c079000f1ddc003cb01000f0e3c003caff000f001c068c02901a31de4068c0e901a30604068c08101a308ec068c51901a30344088c259022304ec088ca4302231c64088c7550223040c088c12302230d54088c51102230e6c088c111047f13fc57e411195ce04464eb811186e20446225811180d204461f9811195d2044639381118176044651781119476044651a81118c5e04460288111822214c2068cb0101a3034411fc6ff047f2a0c11fc3170f21034601480d18eaa034616b8600800f1ddc003c029000f01d4003c00701a3034411fca43047f2a0c11fc755047f0b5c30040d595ee035602b834681a3034406ac02901ab1ddc06ac07901ab03a406ac70d01ab0d1c06ac03901ab2bb406ac18101ab2b9c06ac15b01ab084406acaff01ab2c0406ac51101ab0e6c06ac3ab01ab283c06acafd01ab25cc06ac4bb01ab035452c40d19602034657980d1965a034603c80d1805203463bb80d185fa034601c80d195da034650780d195fa034657480d181d2034610880d195fe034638680d18ef203463a580d18832034638c80d18d0e034634080d190d603461ff80d084332a6c58040eb960203ae0eb829081a71bfc184407995de01e601480798eee01e63b8807981a601e657b8079877a01e6596807992de01e628880798a3201e60ae8079828601e6003807981ea01e603c80eb8e5a03ae0e580eb83be03ae12580eb86a603ae57a80eb948e03ae52080eb863a03ae0a780eb81d6086632583e881a700a4069c02315d100a63bb802981a600a60148219843208fe577823f847e0ad658382b595ee0ad628882b58a320ad607a82b596020ad656c82b596120ad627782b58b921cba11fcaf7047f2b8458042198eee0866014821995ee086602b82198c46086658482198f560866261821981a608665838219847e08663bc821994e208665798219896608662c6821993a608665488219843203aa014c0d300531ddc014c029056b0ad41acc359070f2b54580435995de0d665838359877a0d6628883598a320d660ae835982860d6603c8359902e0d66114835989d20d6604a8490856b00a415ac359056b034c15acb07056b1ddc15ac2b5070f08441c3c1cf070f2bfc1c3cae7070f14641c3cb2d070f14441c3c007070f01bc1c3c3ab070f2c041c3c14f070f05ac1c3cad5070f275c1c3c38707e32d841f8c31707e50e1e49b8ae8856b1ddc15acb2d01d100a61ac802981a600a658380298eee00a6584802987e200a6577802987ee00a62578029896200a6259802995e600a601482b5965a03a2014c08100530844014c1cf00532bfc014cae700531464014c4ef005313c4014c0bb005300a415ac229056b0fec15ac147056b1f3c15ac225056b2bf415ac259056b2ba415acb01056b245c15ac3450c0100a65738029817600a60b28029856a00a61c3802887ef0fc41fbcaef07ef034c1fbcb0707ef0d541fbc0d307ef25cc1fbcafd07ef13fc58043f196120fc61ac83f181a60fc658383f18eee0fc601c83f195da0fc659683f1800e0fc60a783f182d60fc61f883f78a320fde29180ee87e325cc1f8ca2715f90fb657a83ed95562c221acc3ed06b30d641f8c3f115dd0fce27483f380d20fce24983f3844a0fce05d83f387f621321f8cb0907e30fcc1f8c6ff07e3) (ReplayFast.packedGroup 6 0x1e15380078662001e1da80078182001e01580079a2a001e2a080078a8a001e63c8007828e001e003801b8066006e15f801b8176006e225806680172bf4005c2a700170cc4005cb2f00172464005c3d3001702fc005c0d90017112c005c01b0017019c05d40079602001e1c7800795fe001e57e800795ce001e04080078382001e1cd8007854e001e19880079d2e001e06080079cd2001e4e780079232001e78480079ef2001e17a8007828e001e00c80078066001e2da80078176001e4758007858e001e03380078896001e7b4800787d6001e3c180078e56001e1658007821a001e15a8007800e002e6a3800b9c2a002e20d800b9b36002e6ed808480132ba4004cb0100130e3c004caff00130094004cafd00130374004cae700131a14004c91900131804004c5dd00130eb4004c1fb00130e0c004c08100130704004c39b00130964004c2a700130cc4004c0c1001331e4004c54500130924004c39f00130804004c2f500130224004c2990013030c004cd3f00130c0c004c1db001336b4004c59100131504004c3a1001300ac004cd15001301b4004cda900131994004c32b001339a4004c9cf00132974004ca5700131e9c004c79500131e8c004c79f00132c24004cdb300131974004c3290013002c004c00901ff051c07fc01901ff00cc07fc5b501ff0aec07fc0bb01ff369407fc2c701ff019c07fc65701ff1b8c07fc32101ff09f407fc0ff02e3112c7b440ff961203fe78480ff9ef203fe07f8171803a05c636681719b3605c602b81718e8a05c62ff81719c2a05c61658171863205c64f48171966e153a07fcb0901ff19c407fca4f0a31002657e8009854e00261988009965e00261e9800981b200263668009803600261af80098176002600480ff8dd6019a06cc745071902fe3c180bf87fa02fe21a898080670204019c21100671afc57f402b95fa00ae574802b81ba00ae573802b923200ae015803388a200ce02680338e5a00ce06c803383be00ce34c8033845a00ce0b380338c0200ce57e8033809a00ce228803382a200ce2ee8033875a00ce0cc803383f600ce57f8033870600ce1988033854e00ce05f8033810200ce256803380ce00ce1cd80ba804b2ba4012cb01004b2464172401d8ea60076003878680371b2400dc9e70d7d0036006801b9612006e133801b94ae006e576801b9006006e18a801b8066006e012801b803a006e00d80ff8e5a03fe12b80ff95de03fe01d80ff81fe05c60b8817d82fa0b0e22e822084af095c161c26705870034161caed05872c24161c03305870094161c01d0587006c161c2c3066f2b9c19bc043066f054419bc19d066f05b419bc17106a50b0e17182c387661442133c25704cf2bb4133c31504cf2bdc133cb0704cf00e4133c3a504cf2bbc133c15104cf2b9c133c2e304cf0ecc28842579662095e0af8257874a095e583816995e205a61ce8169948605a63428169965a0c7207fcaed01ff2ba407fc3a501ff25ec07fc19d01ff2c1c07fcafd01ff010c07fc91f01ff2cec573400f88522bda006c41b001b2bb4006cae9001b0034007c451001f2bf4007c00f01ff2c1c07fc91f01ff2cec07fcae701ff010c07fc44301ff00cc07fc02501ff007407fc01b01ff03fc0b4c15102d306740b4cb6702d10036574800d801e0036583800d95da0036019800d804a003600e800d8036003607f800d801a095e0a4825782a2095e0a9825795de095e573825785c6095e16182578766095e330825784ae099e0b4886081ff2bc407fc33701ff2cc407fca4301ff1a1407fc15f01ff0acc07fc36b01ff03fc133c08104cf071c133c51b04cf1bd4133c35d07b500360cd800d801a064a007c315001f2bdc007caed001f00e4007caef001f0e94007c15f001f0df4007c151001f2b9c007c2e3001f0ecc007c3a5001f2bb4007c153001f04fc007c3d3001f1134007c315001f00cc007c025001f0074007c01b001f0d0c007c257001f145c007c4b5001f05a4007c605001f148c007c00f04cd0e9657683a5889a0e9621883a5801a066a18ac0a5062b08fc18ac315074b2bf41d2cb01074b2ba41d2ca0f074b245c1d2caed074b0fbc1d2c837074b05041d2cae7074b128c3974387856a0e1e5788387814a0e1e521838790320e1e342838786d614421accae706b3020c016435382fa22fa18ac31506a72bfc1a9c35306b30d541accae906b3008c1acc23f06b30434580435592e60d56583835595d20d560118355856a0d5611f8355814a0d561b7835596020d560eb835595b20d561eb835587720d56584835595ea0d56573835589660d560228355934e0d565798355957e0d5619b835596620d56239835582be29ea1a9c2b515e10c561a9831588320c565838315862a0d5611f8355821a2c021a9c31506a72b84580431580462ba217ec0830ab90b860dc8228856b068415acb07056b102c15ac02315d1023e02c808e8523074457f406d8a0a01b2135c75d0759096e578825b8cfa1c7211fcb01047f096c11fcadf047f2c1c11fc0a5047f2bbc11fcae1047f08fc135c1a515d9096e0118ae88497110c3c8423f82822bba110c09f0443085c110c2210ed108f60118ae883f30eac28841af80462ba20d0c0a503432c040d0cae90343008c0d0cae1034306840d7c141035f2bb40d2c4ff034b0e3c0d2cac915f9)) (q (ReplayFast.packedGroup 6 0xeb20d9cb0103672b4410241859602061656d84d882771cbc09dc08102350236578808d811a04ee580813b95d204ee583813b821a04ee15a813b95ee04ee48c813b8e5a04ee138813b96120812046c1b3011b2c24046caf1011b0684046caf7011b00e4046ce15011b366c046c185011b3a5c046caff011b0014046c12f011b04dc046c2ff011b3de4046c519011b1444046c1f9011b2c04046cf09011b0d74046c3b3011b25c4046c385011b0714046c263011b077c046caf5011b376c046c16b011b04ec046c15d011b0a8c046c281011b3524046c213011b3dac046c279011b0dbc046c22f011b12e4046c3cf011b36d4046c229011b3d2c046c8c5011b0a74046cc79011909e6580827989ce09e64b982798dfe09e657e8279884209e6106827986e21372109cb0104270434109c3a3042729e43aa413b95e204ee0d0813b95ee04ee0e2813b84c604ee57a813b83be04ee0d9813b961204ee288813b876604ee04f813b8276084e14082138236084e04081c6838b2bc40e2c1a10e5906ce57881b3834206ce57b81b384e21cb20d6c045035b098c396418584fa06165778185850a061615f818595d206165848185835a061657a8185830a06ce01181b387ae2c020c2c185036703bc57b41ad826606b609b81ad84260b1a0c2c271030b09fc0c2caf7030b2bd40c2c0a5030b05ac13c4159858e2bd2075cb0101d72b6c075408d803e023616e808d8b2a02361cf808d9a2a02361fa808d8b1e02366d5808d8cf60236334808d8112023614c808d856e023669f808d83b602366d3808d8cca023633c808d8d1202360b8808d826e0236097808d811a056632e81598c5a05664f48159836605660ac818599fe061667e8185838a061659b8185830a06b633581ad857606b669881ad835a34ba163c12f058f04cc163c19f06390afe13e82bf95de0afe14282bf857e0b0e05282c3833e0b0e57b82c395ea0b0e13180ee857f2c0415fc27d057f0afc161caf705872b64161c02315d10afe09982bf826e0afe10982bf825e0afe57782bf81de0afe13182bf863a2bd2142c27d050b2bc4142c2b5050b04cc142c137050b084c142c3e5050b2bd4142c16b050b02e4100c08104030744100427d850a09f657b827d84fa0afe15a8af0850b0a1415fc16b057f011415fc3e515e9002600486ce85772bb415dcd1507910ade68f82b79a420ade68a82b790a60e82142c211050b04cc142c137050b084c05c427d826609f6108827d826e09f6109827d83160dfa106c8c1017904563a9811584ce04560ef8115850204561068115822a09f6131827d87a225ba106c281041b1b7410641158ea60456133811583be045613e811586c6045608a828595d20a163a082858bba0a161408285876a2c0213ec281035f1d4c0d7c1af06d108360ef820d8fa208363d7820d953a2332095caf30257077c095caf102570e74095c12b041b290c106c96f041b17a4106c519041b0944142412b95e204ae579812b873a04ae521812b8ea604ae1be812b83be04ae140812b822a04ae2b1812b86c604ae313812b82560832139c27315f9099e3968267847e099e07782678502099e02b82678f56099e3f382678c46099e5848267868e099e2a6826795da099e133827d960e09f64d3827d92e609f657e827d941e2c02133c23f04cf04345804045808a08fa12bc6ff04af26f43c8424988060672116cd9b045b03546cc407b83be01ee313807b84c601ee1c0807a841708cc1cc42079a3e34fa083c19f020d08063828ae683fb2c1c0fecad103fb16dc1d641af81aa1e1a05ac20b016b1cdc05ac11f016b02d443c417d97061c6a0b8c68d02e31b940b8ca611cbd055615b892c81ff176c07fc5d904b903661408006817f2bc405fc71d017f154405fc223017f290c05fc0fb10cd021614083ba80db01b4042cb01010b2ba4042c919010b2734042c9d5010b2bf4042c8d3010b113c244406d960201b60eb806d95c62bfa015c6c50e4d009656c81ae8037089400dc0bb119d002e584800b8a66002e5cf878c80130024005c00b00370a0400dcaf51555002e580800b8012002e140800b95ea002e0c5800b95e2002e031800b8362002e005801b95e6006e072801b81ba2b9a005c9c700170dec005c6a900171abc005c9c70017002c00dc96f00372c0400dcb0900372b4400dc6b10037295c00dc50b0037253c350400b83fa081a004cae30013055457f40079602001e57480079232001e393800795d2001e580800781ba001e57380079232001e2b680078af2001e34380078d0a001e30080078bba001e1d68007876a001e0fd80078012001e003800b9612002e401800b8842002e568800b83ce002e3aa800b9532002e091800b92de002e19f800b90f2002e166800b917e002e072877e800f0024003cae9000f2c04003c38f000f2bfc003c025000f2bf4003c0dd000f2b9c003c685000f2464003c601000f1774003c3ad000f07ec003c383000f0204003c1c1000f0e6c003c331000f0ed4003c0c1000f15e4003c02b000f2cbc003c00700170f4c005c0bf0017002c00dc3e300370b3400dcadb10d5001e004800795d2001e5808007871e001e57f8007804a001e57e800781ba001e57380078d0a001e48c80078c02001e2ee8007875a001e0fd80078706001e04080078382001e1cd800784b2) (q (ReplayFast.packedGroup 6 0xe402dc23f00b71cb402dc15100b7085c02dc2450a31015e38d805794621c8a021c36715e100de0af8037804e00de11f803795ee00de576803795e200de33e803795ce00de0b9803795fa00de0fb8037806e010e52180438cfe010e140804384f6010e21880438326010e22780438086015e1208057825e015e579805794be015e193805786d6015e1ae851a80870a04021c1690a9900de0138037847e00de57b8037873a00de1178af2806b24140db402780222c02010c20b0e4d00461408011821a0046010801195e2004601a80118022009e077802783be009e0228027806e009e57680278072009e021802795e6009e0468027936e009e13180279612009e07680279486009e4b78027804e0442021c281008700840b44037850200de0868037804200de5788037806a00de008803781de00de0ef80378cda00de01b804395e6010e1cb8043822a010e5218043804e0aca01bc10d006f00d401bc0ef006f077c01bc263006f009c01bcaf1006f1a0c01bc96f006f290c088403595ee00d602b83468043008401ac2b515ed008601b8021821a0086142802195ce00860ad80218022008602d802182e6008657e8021922a0086576802184ce00860228021852e008601f802183be008603c802190420086221802184f2008657f8021810600860e9802180be008604c802186e200862468021841200860478021872200860d58021843600860ce8021806a00860218021804201860308b0a8133043438c407982b601e61338079850201e202dc28100b700dc02dc28500b72b9c02dc15b00b7099c02dc1df00b7016c03cc3b300f3075c03cc1fb00f3058403cc51500f32bfc03cc2b300f3094403cc08300f31e6403cc6df03a5016e140805b821a016e01b805b850a016e573805b84ce016e0ef805b8022016e02d8079859201e6410807982b601e608d8079894a01e637d807995fa01e6058807981aa039a02dc15b00b70a0402dc0f300b7263402dc6fb00b7086c02dc1ed00b7091c3d74037806e016e15a8af6806f043401bc267006f077c01bc011004f23f4013c133004f04b4013c135004f0264013c96f004f1464013c48d004f14a43f5401185020046008802785c601d2008cae900232c04008c05b00232304008c29d00232bdc008c07900232b9c008c15b002304ac008c1a900230434008c2970023099c008c23900232bfc008c083002302bc008c265002307c4008c34d00230494008c71700231ccc008c583002315fc008c1550023009c008c02d00230674008c0bb0023004401bcaff006f00fc01bc1d3006f017c01bc4ad006f0c3c01bc03705ed04960c8812580ea262a057cae7015f0a74057caf7015f01e4057c15b015f08e4057caff015f020c057cb01015f016c057c10d015f099c057c1df015f0a04057c1d3015f1b7c057c24d015f0edc057405b9602016e086805b853a016e57b805b84ce016e573805b80f2016e0ad805b8256016e140805b95fa016e574805b8472016e57f805b8106016e0d4805b83e2016e0e9805b849a016e36f805b854e016e0ef805b815e016e12c805b83f6016e38c805b8616016e1b8805b877e016e38a805b8e1a016e189805b932e016e055805b805a016e07a805b80b604960338125824a1baa057c2b3015f02bc18e41f1826607c609681f1826a07c657f81f1810607c60ad81f183be07c608681f183e209ae4aa826b961209ae138826b906209ae04f883884732c0411cc281071d06a658081a992322ba2095c9cd0257272c095c2390257193457640ed835203b6076812b83f6142203ccb0100f3043403ccaf100f30a7403ccaf700f30a0403cc26700f3077c03cc079025719b4095c12b04d72bcc135c75304d70454135c95704d709d4135c34b04d705ac135c14f04d7290c135c51904d725bc135ca4f0fd504ae578812b84ce04ae0ef812b850204ae138812b835a04ae09581d480f32bb403cc07915d104ae520812b948604ae4b7812b85da04ae14683d080f30a7403ccaf700f300e403ccb0100f3099c03cc28100f304ac03cc91900f3077c03ccaf100f309c403cc1ad00f309ac03cc96f00f109ae578826b821a09ae156826b835209ae1e2826b83f609aa14ecb01053b043414ec02315d104ae095826684f30a0413c428585020a160e7832284ff020413fc21104ff073c13fc1c115cd09f60fd835084f308441c44241808a10b210ccae704330ecc10cc0e9043306c410cc71904330864120cb01048300a4120c34904832bfc120c25904830a9c07ac39b01eb03d439d41b7922606da117c045045f09c439641f1960207c63aa81f186c207c61d984bc82b309c40acc0450e5904be583812f937a1e0a046c12f011b02340accaf702b3008c5744137833e0c72046cb01011b023409bc1f5026f06b40ac412f811a04be580812f83ea04be097813795ee04de0d68137858e2bd2097cb01025f04bc09bc133026f04dc0f8cad903e32c240f8c0a503e30eb40f8caf50a95071609781c5826e071658081c583ea243a025caf50097098c025c1f100970ea4025c04b048101462c1805180a22bf20abc157104d023604681c5847e071657b81c5838a08be57a822f84c61cb2109c3b3030906ce58081b3923206ca0d8c223036306c405c41c5811a071657781c58502071658081c5825e071609b81c58266) (ReplayFast.packedGroup 6 0x34657380d181da034658080d18086034656880d1847a034657b80d18072034657680d1802a034657980d18eaa03464ae80d181a203ee0d68af481a31c64068c37101a31d54068cae701a32bfc068c08301a32c04068c02701a3067c068c30b01a30f54068c22301a3224c068c0c501a3053c068c0d115f903b600a80ed95e603b604680ed960203b602180ed95a203b611e80ed95ee03b601c80ed95da03b648680ed884203b64df80ed81da03ee07d81038586088a076c10301db0204076c21101db08040764103858603a2076c1d501db058c3be40159602005600a80ed92322ba200ac01501db2c04076c04301db2b44076c23d01db2bdc076c03901db2c04076c0af15d901ae57e806b888a01ae152806b891601ae03582f2802b2c0400ac043002b2b4400ac23d002b2bdc00ac719002b243400acaff002b0054076c20501db0dc4076ca5701db00e4076caed01db2b9c076c08301db03b4081c0bf02072734081c1e714e502fe58080bf95a202fe38c80bf86e202fe1ea80bf867202fe0c580be81db0354076c15b01db2a64076c44f01db04ac244401596020056021801595a2005611e801595ee005601c801595da0056578801581ae005657f801595d200560578015923200560d9801585d2005657380158e320056172801594e600562d6801582b600560308015810600561b8801595fa005612c8015909600564a38015854e00561cd8015862600561ac8015844a005628c8015814e005602e8015802a0d2206bcb0101af010c06bc90d01af108406bc91915d1034606b80d195e6034604080d195ce034627180d1897a034657480d191ea03462dc80d1873603461d580d18ada034614980d1819a03460c480d18be61802021c0d100872c04021caef00870434021c23d00872bdc021c04301db2bc4076c07501db046c076c08101db00e4076caed01db02bc076c70515cd0166578805995de01660a18059842e016602c81c8808703b4021c0d100872bbc021c10300872bfc021c043020f0fb4083c10702232c04088c10d022308f4088caf7022300e4088caed02230ce40d74043965a010e076804381a2010e57780439602010e0868043847a010e57b80438072010e57680439612010e088804381d2010e1118043818a010e08980438592010e021811582fe04563a981158eaa045638c811594de045606c811582b20456091811581ae24d2089c0d102272bbc089cb0102270434089c23d02272c24089c1f715e90446068811195de04465808111821a044611e8111961204460cf81118f622bd2081c0d102072bbc081cb0102070434081c23d02072bdc081cb0902072434081c1d702071c64081ca830207040c088c1b50e59040e580810395de040e086810383ae040e48681038e32040e4848103820e040e1d783ec81db0344076caef01db2c04076c10d01db08f4076caf701db2c24076caf301db09c439640d181a203b61d9851081a30344076caf101db062c076cb0101db2ba4076c91901db06c4076c38301db1804076c09901b329fc06cca430051034658480d19602034606880d99512036656d80d984de036606c80ed95da03b622680ed88ce03b625a80ed886203b6027872681b3034406cc0ed01b32a1c06cc1a101b32bdc06cc10301b3036457a410395562c22079c18b01e719b43c340ed834203b658480ed885a2bca068cb0901a30344076c1a101db2bdc076c1f701db10b4076caf501db2bcc076c28101db01b400340d195da034606880ed95fa03b622685e681a30684068c1f701a32bd4068c28101a324f4068c32f15cd02de040830a813f027c05bcaf5016f25bc05bc0e7016304a43d040af95d202be48c8308811f057c047c67d011f10c4047c08f15cd026657880998316026612d809983aa026638e809995ce02660af809988620266322808f80a21c9a03ccaf100f3067c03cc13700f3290c38e4035806a2bd2030caf100c3196c10b405b85b62c1a01acaf1006b067c01a405780ae016e0d8805b8766144202bcaf300af113402bcb0900af0f0c02bc03900af08fc02bc72d00af077c02bcae900af06f402bc06100af18e402bcafd00af015c02dcae700b7054402dc93d00b708cc02dc6b300b702dc02dc88900b71e1402dc4cb00b7088402dca7300b717a402dc1ed00b705b402dc18b00b7079c02dc19900b7086c02dcaf500b701a402dcaff00b70b4405d4057889a015e574805795e6015e01c8057847e015e396805783be015e58480578786015e0de805780c2015e0e780578ad2015e2ba80578ade015e0af805780ae016e57a805b8502016e185805b82fe016e0c1805b8e4a016e08c805b8a66016e1d1805b8e46016e08980d080af113402bcae900af2bcc02bc03900af08fc02bc72d00af077c02bcb0900af0f0c02bc1bd00af018402bc57500af04fc02bc15300af057c02bc56f00af15a402bc1cf00af18e402bcafd00af015c02dc18b00b701e402dc05b011f03ec2654057847e015e396805783be015e07480578e4a015e29980578542015e047805780ae0e32047c3a3011f040c047c0cb023101e60a58079961201e601c8079847e01e6396807983be01e64b780798a6601e615080798ac201e658a865280b72ba402dc44d00b7016c03ccae700f315d403cc86100f3054c03cca2d02dd0186145805280b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c032c24b00cb0204032cb0900cb08d4032c1cd00cb2b5c1c5406187ea01862c780619b56018633180618cca01866da80619b4e01862a08061864a0186683820680872bbc021c17d0e45005600a80438766144200acae9002b01ac00acae7002b018400aca8b002b1c9c00ac573002b2bf400acb01002b010c00acad1002b0054032caef00cb01b4032caed00cb013c032c60100cb2a04032c07300cb073c032c44f00cb08f4032caf700cb1d54032c71900cb06c4032c30b00cb0b5c032c37100cb2bd4032c25900cb01fc032c6f100cb20fc032c55500cb2bfc032c51900cb1b9c032c4e100cb0554032c35d00cb13e4032c4fb00cb285c032ca2500cb28cc032c06700cb019404cc53b01331c7c04cc2d3037d01ce57880738316096a035c06b00e70184039caf100e72a2c04c407183f61bc2035c06100d72c04035c04300d72b44035c06d00d72bb4035c15100d709ec218406180c201ae1d9851080c301cc030c0ab00c32b9c030c07100c32bb4030c06100d7129457e406180e60186055806195ce0186038806195da0186578806180c201ae0f6806b802a01ae577806b836201ae580806b808601ae568806b95d201ae47a806b923201ae2bc806b8ada01ae3aa806b8e3201ae469806b824601ae4ae806b80d602b60f080ad95ea02b614080ad84c202b643c80ad900e2392035cb0100d7010c035cad100d72ba4035c91900d71d54035c01500d72bbc035c1b100d701cc035c0ab00d72b9c035c07100d72bb4035c60100d70b5c035c25900d72574035c71900d7048c035c8f500d71294035caf100d70184035c1ed00d701ac056caf3015b295c056ca99015b061c056c0ad017f1da405fc8bf017f202c05fcaf5017f08ec05fc0cf017f1d3c05fc519017f0b4405fc4f900c902b657480ad8af202b657780ad8d5a02b635380ad8d1e02b626b80ad838602b6065871e80e32bc4038c06100e307b4038cb0100e3010c038cad100e308f4038caf700e30d0c038c44d00e30544038c5e700e3077c038cafd00e324f4038c071015b23d4056c21d015b1acc30e40ab8a3202ae00a80ab95de02ae0e780ab861602ae57a80ab80e602ae58080ab808602ae56880ab815602b60578aec815713cc055caf1015708f4055caf7015706b402b406b802a01ae577806b836201ae039806b95e201ae580806b808601ae568806b847a01ae57b806b92de01ae03580ab825202ae28c80ab95ea02ae05580ad95ce02b605680bf95fa02fe05f80cd8686033629d80cd848a033650a80cd842e03361c680cd82a6033609f82a0817f2c0405fc0af15d902b600a80ad95de02b603580ad8e0e02b60d880ad825202b657a80ad815602b657380ad960202b602180ad95a202b64de80ad86ee137a055c07301572c04055c04301572b44055c23d01571464055c061015709141a1406b802a01ae577806b815601ae039806b95e201ae580806b871e01ae074806b810201ae0e7806b8e1601ae573806b815a01ae46d806b859e01ae039806b95ce01ae030806b95fe01ae578806b95fa01ae225806b866201ae0e0806b854e01ae4cb806b809601ae1d5806b80ce01aa056c015015b2bbc056c0e9015b073c056cae7015b1c2c056c081015b2c04056c38f015b2bfc056c0ab015b010c056cad1015b2ba4056c919015b1c64056cb61015b28bc056c4e1015b012c056caed015b0b3c056c0bb015b0ba4056cafd015b0dcc056c1770a6d02ae38980ab8e1e03a203fc90900ff07ec03fca3f081d01ae573806b844a01ae05d821480cb2bf4032c1e900cb07ac032c22500cb0dcc032c06500d701ac114407380e601fe03f80999602026600a809995de02660c58099815602660d8809981d2026604c80ad81b21802055c01501572bbc055cb010157062c055c38f01572bfc1d8407f960201fe021807f80e601fe00a807f95de01fe0c5807f871e01fe57f807f86ca01fe5b0807f80fe02ae27080ab834a2bb203fcb0100ff010c03fc07300ff2b4403fc01500ff2bbc03fc18b00ff0e3c03fcaff00ff0d9403fc75500ff257403fc71900ff048c03fc18100ff2b9c03fc0e900ff28ec03fc89300ff28bc03fcafd00ff112c03fc27f00ff1c9c03fc60100ff014403fc0ad00ff086403fc1f304b901ce580807392322ba200ac075002b2c0400ac043002b2b4400ac23d002b2bdc00ac039002b2bb400ac0af0029012e57f804b8e86012e1cd8072802b2b9c00ac01500972bcc025cb010097010c025cad1009708f4025caf7009700e4025caed0097012c03fcaf100ff035c03fc0e500ff018403fc11b00ff056c03fcaff00ff2bd403fcae900ff129403fc1e300ff020403fc02700ff246403fcafd00ff072403fc71900ff0abc03fc94700ff0a9c03fc4bd00ff0dc403fc31300ff0e6c03fc0ab00fd012e573804b802a012e579804b9602012e021804b95a2012e11e804b95ee012e01c804b95da012e068804b9506012e521804b81aa012e3aa804b8e32012e433804b92be012e1b8804b921a012e001804b95fe012e041804b8a22012e28c804b83f2012e05f804b8426012e1cd804b95fa012e066804b844a012e157804b854e012e1b9804b80ca012e25d804b8626012e276804b86da012e053804b85b2012e114804b8b82012e013804b809606c2068cb0101a30344076c91915d1) (ReplayFast.packedGroup 6 0x11657a804595d201161408045923201163428045863a011651f8045906601c2020c03900832c1c020cae900832464020c00d00832bb4020caef00830524020c10d00830774020c041008b2b9c022c45f008b05cc022caff008b2bf4022c1d7008b2174022c2011059010657480419232010617380418236010603f804183ea29ca006caf5001b2bb4006c039001b2c1c006c00d00832ba4020c91900832cec020c68500831c9c020cafd00830a14020c4510b9500660eb801987622bfa006caed001b00e4006cb07001b2b9c006c151001b05cc006cafd001b2454006c00d00332c24008cb0700232b44008c2c1002308cc393400d95ea0036573800d80720036583800d95da003600680118022006647d80198556006657f8019810200660eb811a801b00e4006cb07001b2ba4006cc79001b2bb4006caf5001b2b9c006c151001b05cc006cafd001b2454006caef001b351c006c281001b003400cc01900831c9c020caed00830544020c17300832bf4020c041008b013c124401995ea00664e780198a8a006601c8019960e0066012801995ee0066396801983be0066216801982ce006613c801995fe006674b801995ce006601c8019960e0066576801982a200660b9801995fa006648a80199e12006600c8045830a2cb200cc0250033385400ccddb00332bdc00ccaf500332b9c00cc42d003336cc00ccd1700330bd400cc59500330e7c00cc3f50033022400cc2990033030c00ccd3f0033076c00ccd3900332d0400ccda90033197400cc677003327a400cccff00330e8400cc59300330bac00ccda50033195c00cc66b00332cdc00cc7c90033397400cc303003336b400cc663003319e400cc68900330f8400cc591003319ec00cc669003305c400cc72d003309dc00cc18d00333de400cc03900333da400ccb0700330064022c26d008b011402ac53900ab295c02ac8bf00ab2b4402ac49100ab0cfc2e340199a2e0066573801995da006615e80198032015623d8306808b0b2c022c6d9008b14b4022c333008b3bec022c2f9008b14d4022c335091900ee232820c8027004c01dcdab0077165401dc39f00770fd401dcd3d00770c9401dcda70077199401dc67900771a2401dcd070077347c01dcd3900772d0401dcda30077197c01dc677007727a401dc8a90077007c01dc67b007719a401dc17100773c2401dce97007725d401dc20d1e9500e6580803995d200e65768039807600e65788039802a00e622680398072011657e80458c72014a01ccaed007300ec01ccaf10073005401cc44d007313a401cc0530073013c01cc1a700732d9c01ccaed0073009401ccaf7007300ec01ccaf10073113401cc2970073005401cc343007313a401cc9ad00731bfc01cc93d00732b9c01cc0910073011401cc22b007300fc01cc069007300e402acaef00ab2c2402ac05700ab0b5402acad500ab134402ac48900ab049c02ac33d0241011601d804595e2011600a804595da01164d68045889a01160ca80458336011616f8045896a011627a851880772bb401dc02500772bdc01dc03900772bbc01dc18b00772c0401dc38f00772bfc01dc03b008b2b9c022c36505e100ee576803b804a00ee57b803b807200ee577803b831600ee580803b871e00ee57f803b9d2e00ee784803b98f200ee226803b963a00ee23d803b808a00ee045803b8faa00ee516803b918a00ee2cb803b80aa00ee57e803b9cd200ee49e803a80ab009402acaf700ab2bb402ac03900ab2bbc02ac18b00ab2c0402ac38f00ab2bfc02ac04500ab113402ac01500ab26b402ac6ff00ab01a402ac4e900ab109402ac08b00ab146402ac1f900a900ee012803b9c2a00ee576803b95ee00ee01c803b9a8e00ee009803b8b2200ee6ed803b9a2e00ee57a803b85ea00ee2ca803b873e00ee1fa803b9a7a00ee192803b9b5a00ee33d803b8cd200ee7bc803b802a00ee4d6803b8dfe00ee226803b89d200ee577803b9ed600ee6cc803b80b600ee6d3803b95e600ee6da803b8cca00ee32e803b90a600ee01d8073846201ce33c80738cee01ce6838073961201ce14d807398c601ce344807393d201ce68f8073915201ce32c8073811201ce0b8807387c201ce2878073874201ce7468073966e01ce2c98073860201ce4ec80739cba087a032c2d500cb0a3c144405b95da016e012805b95ee016e01c805b95de016e0c5805b811e2cc202ac07700ab13dc02ac84d00ab13bc02ac22500ab2c5402acb0900ab000c05e404595da011600a8045889a01162748045963a011604e80459456021a012c02515d100ee00a805a804b2c04012caed004b009401dc23f0077113401dc05500770f5c01dc76f00772bd401dc03b008b0114032c43100cb1bfc1434045802a1e42012cb07004b08fc012c025008b2bd4022c54b008b2c24022cad3008b01545744025960e0096012804595da0116022806580ca01ce0528073870e1eb2035c13501e1019611f8065960e019657680658fce019640c806580aa2ba2012c23f004b2c04012c02500cb2c1c032cadf00cb01545744025960200965768025847e0096052802584be00960128065961201960d08065889a01960a0806580ca01ae17d8af280cb0054032cae900cb08fc032c05500cb0294032caed00cb064c032c04f00cb0a1c032c6ff00cb04e4032c48500cb)) (q (ReplayFast.packedGroup 6 0x1544000ca4700031efc000c7970003008c000c01f000336d4000c667000319a4000c29b00033de4000c65900032b9c000cafd00030e3c000caff00030a9c000c22300030404000c0e100030e7c000c0df00032c24000c8a9000339a4000c96f00031464000c51100033c24000c421000301bc000c0f500030dc4000c01300030894000c0c700030c4c000c0890003005c000c5f70003029c000c29900030adc000c25500030f64000c145000328ac000c24f000334fc000cd4700033454000c32500030184000c5050003369c000c67900032d04000c65d00031a24000cda3000319dc000c1710003195c000c9e9000319ac000c3e100032cdc000c001006f1f2401bce8f006f00dc020c8cb00830764020c11f1c9d00de5848037884200de56a8037945e00de51d80378eaa00de3bd8720806b020401ac259006b2b9c01ac4bb006b12e401ac0d5006b0f0401ac6f1006b108401ac88b006b0ac401ac371006b2bfc01ac313006b12b401ac0f5006b051c01ac229006b029c28c40318c0200c60468031806200d6113803581c600d65968222806300c401ac383006b0ecc28840318bf600c6573803195fa00c60408031806200d61d9803583ae0702018c01500630094018cafd00632ba4018cb0900630624018c6010063178c018c727006315e4018c56d006325cc018c22300630314018c031006b2b5401ac317006b1d8c01ac371091100c61b78031961200c64c580318a3200c61ae8031893600c602483a2804b0094018c19f00632aac57a402595d2009657e8025804a00c6583803191ea00c65558031806200d65748035960e00d648c80358c0200d6521803595ea00d61a28035806a2bca018caab00632bd4018c037006319b4018c6bb006100de0088037835e00de2168af2806b08bc0104031952e2bba012c015004b25cc012c36f004b12cc012caf3004b0094018c02100632ba4018c26900630f9c018c89700632bd4018c5e900631774018c19f006306bc018c3ad00631a9c018c90b0e4d0096012803186762bd2012c021004b0054012c973004b12cc012caf3004b067c012c1af004b19b4012c0ef15dd008e0088e1480432bdc008c01100430ad4010caf100432c04010cadf00432b84010cb0700430094010c4ff00430c5c010cafd004323dc010c35515fd004e04680138d362ba2008c02315d10036012800d801a004657880118022004e009802182be00860108031877a00c60cf803183ee2bd2010c00d0043004c010c011004300e4010cb0700432aac010c03715e9004e0088013804a004e0068013936e004e579801386d2004e0fb8af480230094008c03900230034008caf100232c1c008cae900232bdc008cb0900230044009c01300431c74010c19f00432bd4010c1ad00432bcc010ca5700430e5458040139612004e01c8013960e004e006801395e2004e5748013804a004e57b80138026008652180218e5a008603d81b2802700e4009cb0700270034009caf10027290c009c02500272ba4009caf700272bd4009c19f002705a4009c625002725bc009caf3002701ac009c08d0027089c009c90500270a0c009cad1160100465848011801a0046578801180720046012801195ee0046576801182be0046009801195e6004600880218eda00863b98021804a008657b802195da00860d6802195ea008601c8021960e0086006802195e20086008802194860086574802192de0086312802187a20086035802180620086119802183fa2c02009cb09002700e4009c00d00272bc4009cb070027004c010ca4300432c04010cad10209004e58480138072004e583801394ae004e5748013872a2c02008cb0700232ba4008c08d00230084008c1ad00690036580800d801a00461d98510801b2bb4006c00d00232bbc008c1490023071c008c08102350036008800d801a004e5798013804a004e1f2801395ea004e140801380260106573804195da01060128041801a0106579804180720106583804182a201060b9804195fa010648a8041936e01060108b088027073c074401195da0046006801195e60046012801180720046583801187ca004657a80118022004e57780138502004e009804182a201061718ae6802700e4009cf6900272bb4009c00d00272bcc009c02500272c1c009c9b700270a6c009c3e500272bd4009c01100273de4009c65900273854009cdb5002708b4009caef0027345c009c85300270bd4009c59500270e7c009cd070027347c009cd470027143c009cb370027273c009c28100270354009cb090027376c009c72d0027085c009c20f002708dc009c1e3002707fc009c19b00272ba4009cafd00270e3c009c4370027110c009c91900270214009c01315fd00460a48011804e04ea006c025001b0034008caed002300e4008c1f700231cb4008cb0900230104008c011008b0544022cae7008b2824022cafd008b1144022c019008b2c1c022cad1008b2bdc022c8d3008b2084022c96f008b1254022ca050a7500460208011807200465768011804a0046006801183ee00460088b08808300e4020cb0700832464574400d95ea003601c800d960e0036020800d801a011657380458d0a0a12006cae9001b00e4006cb07001b0104006caed001b0034022c919008b0544022c173008b2bf4022c045009f07ec027c1f514e5) (q (ReplayFast.packedGroup 6 0x860488021804202e64cc80b981722c2205fcb01017f246405fc6a30019021e06a808781e6021e3dd81b080db196c10b4053818a014e57e80538182014e0368053817e014e015805395da014e043805395e6014e57480538afe014e02980c382be030e10b80c383d2030e06180c78dfe1c9a061c79101870c7c061c44f01870114061c9dd0ce5014e062805395fa014e060805380da014e05f805380a6030e06180c78dfe031e12b80c7863e031e02280c7945a08a2061cae9018700ac061caed018715fc39340538056014e57680538186014a062c02b018b2bb4062c06d018b0304062c47f018b1e44062c069018b1bfc062c061018b0c24062cae7018b006c062c4fb0a31030e0f480c3828e085a060c2110183062c060cb010183075c1c140bf804a2bc205cc91901732b4400a40ad8316043a008c01103ed00863138020801f00440074007800e0082055c01103ed0296008842c814700441ba409d83be008204cc01107c902461348020811f09c4010408b80221cb2044c011052d01fe578802480db00ac036caed00db2c04036c06d00ff022403fc1d700ff009403fcaf100ff227c03fcafd00ff2cbc03fc0af15cd01b6044806d960201b6043806d95e601b603f806d94ae01b6036808b802a022e48c8ae880db00ac036caed00db0224036407f80fe022e045808f8112023e043808f95e6023e012808f8042023e580808f9612023e134808f89e6023e015808f95da023e574808f815e023e48c808f95ce023e234808f802a023e1b7808f82f6023e26d808f8796023e1e6808f8176161a045c089011700ac045c06d15d90226580808995a202265558b08810f00441f2405382ea2b9a004caed00130024363402b802200ae010802b8056014e5808053835a014e0fb805395e6014e58480538022014e0108053801a014e396805383be014e0278053935a014e03f80538dfe014e02980878612021e1e180878d8a021e35980878d82021e573808793ce021e00f822080ff2bc4012407b960201ee56a807b852a01ee329807b83ea24da015c00d00570044015c02100572c04015c07f005701ec015c02b010f0054043c6270e5901fe580807f92322ba203dc01100f72b4406d404d95fa0136026807b80fa01ee153806680ef00443964015802a1e0a039c015092d01c625d8b0680d712c4583406186f22c1a02dc447160d015e2198b0680ab115c583404f889a2c1a024cb57160d011621f8b068037006c578404385fa2bba01cc0391601007600e8b3080832cec574403180622bc201dc35b15d100e601d803995aa071201bcaed006f15fc01bc1bb006f270401bc607006f1ce401bc0b304b900d657e8035825a00d60d1803581fe00d645687168063062c018c66d0aa100a6006802993aa09ca012cb01004b00040064023802a008e4dd8023947e208a00fcb07003f000401c401787ba04da009c3df00850006507800195fa00065748001804a000658480018002004e5838013815e004e48c801395a2004e57380138c02004e0098017833e005e0c5801795ea005e5778017802e007e5b1801f80ea007e229801f91a6203a00bcb09002f2c1c00bcad1002f246400bcae7002f0e4c00bc7cd002f273400bcaf3002f290c00bc5b7002f1e0c00bc08d002f089c00bc36f002f0c6c00bc0e3002f005c00fc0190171005e0108017833e005e57a801795e6005e13180178316005e57780179612005e56880178102005e0c78017838e005e46980178a32005e5168017828a005e2298017882a045a009cb0700272b44009cae900272c1c009c91900271804009c51100270ecc009c3830027088c009c0290027290c009c06d13750006012800195d2000657e8001802a00064b9800186de0006000801395e6004e0098017802e007e18b801f8e96007e034801f8f22007e300801f8bf6007e393801f8d0e007e1bc801f8bd2007e060801f8af2007e00f80238102008e0188023804600d633680a280632b9c018cafd00630f04018c70500630e3c018caff00630704018c2a700630cc4018c3e3006303d4018c7f70625008e2f280239612008e2a880238f16008e596802392de008e11180238842008e0058023818a008e1b880238bd6124a00bcae9002f2bcc00bc015002f25cc00bc36f002f2c2400bcad5002f1d2c00bc601002f1c9c00bc357002f17a400bc0c9002f02f400bc01f002f0d9400bca1f002f088c00bc0c5002f005c4b7401f84fa0e0a00bcb09002f142c00bc533002f2564405401395d2004e009801795ce005e3a583088027067c009caf500271464009c18b00270044009cb03053d000600080138316004e1618aee80032ba4000c4e500030054000cafd00030094000c97300032c24000cae900031804000c727000315b4000c579000300c4000c1fb00030e0c000c22300030204000c0c500030404000c0010027004c00bc6e9002f004400bc021002f2c2400bcad5002f25bc00bc519002f174c14f40138022004e5778013928e004e1ba81c680032bf4000cae900030094000cb0900030054000c973000317ec000c72700030304000c031000307ec000c383000300d4000cd9900031804000c22300030314000c08100030964000c12d000304c4000c579000315b4000c4bb000312e4000c36f00033dac000cc79000319b4000c2b90003) (ReplayFast.packedGroup 6 0x1b54005c6dd00172354005c6cd0017090c005c23b00170a04005c00b002325cc008c4e700232bf4008c09b00232304008c01115e5002e1b7800b80d6002e038800b9612002e00580218fbe2bca002cb01000b2bfc002c365000b0014010c937002d007e573801f807a007e07c801f8d8e007e57e801f80a200ba00ec3ab0a21006658080138502004e1c780138616004e1b28afe801f003c009cb010027004c00cc28100330e3c00ccaff00330eac288400f9602003e009800f8502003e1c7800f95fe003e1b2800f8026003e0d8800f800e003e3dd800f801e0066018800c801f2c04007c761001f004c007c281001f0e3c007c30b001f0204007c017001f001c007c6f5001f0cbc007cae7001f2bfc007c00f0033007400cc07d0033013c034401795fe005e3a180178096005e278801786e22712007c013001f0a04007c32f001f2b9c007c151001f001c007c00f002f005c00cc2170033021c006401795e6005e0f2801795e6005e0f180178f3a005e3a48017844a005e027806880272bbc009c0750027001c009c30b00270204009c80500271cbc009c1cb00270aac009c14d002704f4009c1b900272bc4009c79d0027067c009c01d15e5004628880118dfe00461d980118776004605e8011961200460478076801f016c0ab40078116001e04e8007800e003e140800f8022003e578800f8026003e00b800f801e0066171801995ce00665948019869e00664b7801983da006200bcaf1002f0a0400bc247002f094400bc34f002f147400bcb29002f0ecc00bc2e315cd004e0088013800e004e14080138116004e04e80e680232c0400f400f87661442003c08b000f0274003caef000f001c007c08f001f0044007caf3001f003c009c19f00271d4c009c01d00271dfc009c80500271c94185400f800e003e577800f95e2003e009800f95ce003e00780178dfe005e18480178e4e005e020801795da005e10185b0801f022c007c4e7001f148c28c400795de001e003800f801e005e57880178026005e5738017802e00860108037823600de1d9851080431bfc010c31f0043139c010c79100432bc4010caef00430224010c08b004300fc010c08100432014010c1d100430f1c010c1cb00430164010c2ab00431c0c010c0f700432bfc010c15d0043017c010c065004308a4010c08d004302a4010c1090043000c010c9371601005e5778017801e005e57880178026005e5738017802e0086185802181020086155802186122bb200bc3b30a21003e006800f80022c02003c007001f003c00bcb01002f005c010cafd0043245c010c021006f2c2401bc03700732bc401cc19f00732cb401cc30500732bfc01ccb0100732bbc01cc42100730aa401cc3710073230401cc34100731cbc01cc1cb007301143a34037960200de03a8037861600de2108037810200de46083f88043001c010c08b0043005c010cafd004325bc010cb010043245c010c09d0043023c010c01100432bcc010c01900431d4c010caf10043004c010c04115cd0066058877e802f001c00bc00f002f006400bcb09002f005c010cb01004311fc010c8f700431224010caff00430dc4010c1d700431084010c30b0043242c010c8ff00430804010c13715e100660078019811600664b980198a46146200bcb09002f28ec00bcb01002f2b5400bcaef002f01ec00bc131002f01d400bc30b002f1c6400bc0170033020400cc6ff00332bc400cc72f0033072c00cc05900330c7c00cc519003305742e8400f801e2c02009c08b00270274009caef0027114c009c15b0027093404f400f800e003e577800f801a003e03a800f8616003e040800f900a003e397800f801e004e09680138146004e03c801391f6004e0578ae6801f2bbc007c075001f0c2c007c081001f2014007c00f00272bcc009c36900271c14009c0af15cd003e045800f95de003e03a800f8616003e040800f900a003e086800f813a003e046800f811e003e4b7800f8fd6003e09a800f80f2003e382800f81ba2b9a003c007001f0064007c013001f25bc007c00f00430ecc288400f9602003e006800f8572003e045800f813a003e140800f8776003e171800f95ce003e00780219612008628c802184a200863cc802182d600860bf8021926e00862108021861600861b88021891200862278021809e0086022802188fe008626e802195fa00860a38021915a008601b809e801f022c007c09d001f003c010c0a500431dfc010caf30043024c010cb2902d9004e00c80138116004e04e80138502004e3a2801395da004e01580138042004e1ce8013802600e64b7877e80270a04009c093002705b4009c15f00270524009cb29002500863a2802195da00860158021800e00860458021813a0086140802195e600860478021961200864b7802181fa008657980219602008603d8021807200861968021943a008657e802180aa157a00cc2810033022c00cc96f00332cb400cc2e300332b9c00cc019004300945784019813a006606a8019867e00663bf8019848e01b2003c0bf000f2bb4003c281000f2c04003c019000f2c04003c919000f01fc003c281000f0e3c003caff000f00a4003c073000f2b44003cb09000f0294003c00715e500660458019813a006603f8019803200864b7802185c600865738021867e00863bf80218132)))) (q (q (ReplayFast.packedGroup 5 0x764a8887880332c0400cc00b0033057c00c400596020016003800595e20016002801d828e0076007801d95de0076140801d871e0076009801d95fe0076040801d854e0076198801d88d60c4a002c00f000b2bbc002c281000b0e3c002c0050033000c00cc9190033003400cc00f00332bbc00cc2810033001c00cc38300330e3c00cc0810033005c00cc019003b00cc47a4019850200661c7801995fe00661988019870600660408019854e0066189801985c60066006801995e2006605d801991ea0066252801980a20066016801980ce006621a8019842e006602e8019845200660538518801f000c007c027001f001c007caf1001f1444007c3b3001f0c2c007c0810e09002e1d98510800f0034003c001160100161b28afe800701d4001c0b70007000c002c00b000b2bbc002c1c7000b072c002c005000f011c003c15d000f01a4003c007001f015c17040039602000e007800395da000e001801980022bc2002caf1000b2c04002c00f000b000457640039602000e007800395da000e00080038016000e577800380ea000e1858003800a000e00180198a22006628c801980de00660088019844a0066573801987560a42002c00b000b01d4002c30b000b0204002c019000b08040024019801600665778019802200665738019801e00665768019803a006657e801988fe006200ecb01003b245c020401981a61e42008c15b0d21002e007800b95da002e00c800b8102002e0e7800b8422002e573800b95fe002e005801186ca00460428011800a0046008801d800e0076043801d803a007e4b9801f854e007e23f801f9296007e198801f861a007e034801f8926007e189801f83de007e04a8942803b003c00ecaed003b2c0400ec019003b084400ecaff003b0d9400ec011003b001c00ec087003b1be400ec6f5003b1bbc00ec6fb003b1b7400ec6d3003b1b5400ec085003b073c00ecae7003b090c00ec281003b2bf400ec917003b15fc00ec6f7003b05e400ec6cd003b2bcc00ec08d003b039400ec1b1003b05fc00ec7c1003b1edc00ec01d003f089c00fc603003f02d400fc0b3003f20cc00fc31102150076046801d95fa007648b801d806a180a008caf10049002e00c800b8102002e108800b95fe002e1b2800b810a002e002800b801e002e576800b8e8a002e0e7800b95ce002e003800b8daa002e36e800b8dea002e46a800b8362002e3dd800b8062002e043800b803a002e0058011844a004605d8011803e0d3a005c00f00172bb4005c00700172c04005c01900170844005caff00170d94005c1b100171f04005c7b7001705fc005c16b00171d14005c6f50017) (ReplayFast.packedGroup 4 0xa9c006cb61001b1254006c2ef001b025c021400b81562bd2004c02b00132bb4004c0010013047400840079602001e001800795ea001e015800795da001e48b80078afe1c9a002c003000b2bd4002c02b000b2bb4002cb01000b0004002c005000f2c04003c919000f001c004cb2d0d01001e001800795ea001e00280079602001e086800795de001e029800780522bfa002cb01000b000c002caf5000b0014003cad1000f2c2455540059602001648c80058006001657a8005805600165768005802a00160028007815e2b9a002c003000b2bd4002c0e5000b2bcc002ca57000b2aac5844003800600160068005800a001e2528afc800b0014003caf1000d001600280098012002e573800b82ca140a004c00b00130014004c009001f2bbc007c15d001f1c44007c081023500260048b00800b000c002cb01000b0014007cae7001f02bc0064009839e004a002c0050013003c004caef00130a04004c0070013000c004c00d00131d14004c9cd0013002c004cb01001303ac004c91900132b6c004caff00130214004c185001321ac004c8d300131d54004c719001328bc004c8c700130b14004c0810013005c004c0190013002400ec4510099002657780098502002639080099232002600a8009832e0026004801d804600762b6801d844e)) (q (ReplayFast.packedGroup 3 0x26578800995ce0026004800d88fe01a2005c00b001b000c006caf5001b00ac006caed001b2c04000400b9602002e001800b95ea002e578800b80c6002e005800d95fe00360eb800d870600361dc800d81020036573800d82b6003610b800d83920036129851880170014005c00300172bd4005c02b00172c04005c00b001b0034007caf1001f018c007c791001f01d4007c31f001f0aa4381400d95da0002005cb010017000c005caf50017001c005cafd00170014005c02b00172bb4005c6ff00170124005c72700170c24005c03b00172b9c005c08300170a9c005c00b001b2c24006c331001b0284006cafd001b) (q (ReplayFast.packedGroup 2 0x2c006c487001b0184006c00d001f2b9c007c11d00350036005800d8dfe0036001800d95ea0036015800d86122bb2005c0050017001c005cafd001711fc3c8400996020026001800995ea0026015800995da00260058009800a0026003800995fa0026029800995fe0026056800980ea0026000800985c6) (ReplayFast.packedGroup 1 0x2ba4000c00300032bd4000c02b00032bb4000c0050003001c000cafd00030024000caef0003014c000caff00032c04000c0010017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000010010000120121001000000001101000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000010010000120121001000000001101000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000010010000120121001000000001101000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 48, 56, 60, 96, 108, 113, 116, 125, 128, 148, 160, 184, 252] 0x1000000000000000010000010010000120121001000000001101000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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

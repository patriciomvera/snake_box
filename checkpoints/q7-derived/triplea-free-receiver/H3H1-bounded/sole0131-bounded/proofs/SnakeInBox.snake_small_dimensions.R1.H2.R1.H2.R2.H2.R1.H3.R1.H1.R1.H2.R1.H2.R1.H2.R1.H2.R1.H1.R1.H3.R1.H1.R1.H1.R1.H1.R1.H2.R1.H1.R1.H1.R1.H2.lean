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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2162da808595ce02160428aee81030204044c08905d72b9c175c5b115dd007e173801f803e33a2173ccdb05cf0ab466e401f803e0b9e6658cd8803f0a9400fc01f19910a9665d82a5854a32f200fc01f05cf0b84173c03705cf32dc173ccb905cf3284173cca305cf313c173cc5705cf31cc173c2e305cf326c172cc8905cb2cfc64542e398f2321201bc2e1006f00dc62e42e185c20b8e16e8c4685c30b84171c2a1186d0b8616d82e185c2309a00fc2d9003d0b6e16c82db85b6305216cc2d905c70a7460042d985b20b8e14c82e385ae0b8e5f582e397da0b8e5f082e397c60b8e5e982e3977e0b8e5dc82e396422eea00fc01f05c70b6c171c2e105c700dc171c2dd05c70a84171cc9f05c731e4171cc8505c73054171cc2705c730dc171cc4705c73174171cc7305c7313c62b4037806e0b8e16e8c48806f00dc171c2a1187100de1708037806e30a2170c2db05c30b8c60c42db85b60b8614e8c0285b70b6416dc2e117e10b6614c82d985b62f5214ccbcd05330a645e7401f803e0b6663c8c86803f007c16cc2e305b300dc16cc2dd05b30a8416cc29d05b331d416ccc7705b3319416cc2d905cb300c172cc1905cb30a4172cc3905cb3124172cc4f18b50b6617082d985b60b665f782d997e20b665f182d997aa0b6609d8bce803f0b6400fc2dd003f0a8400fc037003f0b8c00fc29d003f0b8400fc2db003f0b5c00fcc5f003f318400fcc4d003f312400fcc39003f30a400fcc17003f306400fcc0b003f300c00fcbef003f2fc400fcbe1003f2f5c00fc01f05cb2ee45df42e3853a0b8e1728c04853b2fe414ec29d17f50b6616e82d985b2312a16ecc3d05bb000c61f42d985420b6616c8c3a854330b4150c2a1185d0b6601b82d985b230aa01bc2eb006f0b9401bcc1b006f307401bcc0b006f301401bcbf9006f00dc5fd42d985b20b761758c1e85b30b7416cc2d918110b7617182dd85ba2fda171c2e705c70b8c5ef42e785e20b9e1738bca85e33e5c178cf95176d0bae16c82eb85ca301a16cc2dd05b30b645fa42dd85c60b7616e8bdc85c70b9c171c2e317910b9e7ca82e79f262ed2172c2d905cb0b845f942d985ba0b6616c8bda85bb0b8c16ec2dd178d0b8e7c982e39f222eca170c2d905c30b6c5ec42d985ba0b6616c8bc485bb3e4416ecf8f17610b6e16c82db85ae2f0a16ccf8f05b33e345d742d79f1a0b5e7c58bac85a30b447ab42d59eaa0b465818f528017002c71c42c9801638da162c00b1c690b060058e32857b002c71842bb9c5e002e57c8e2c80130024005cb6700150ad600482b596ca002a003c009000f2d8c0054005800a001e5af800685670014159cb5d000d0abe00282af96b6001a156c009055b2d0c0054003800a000e59d800680030004001cb3700050aae00082ab966a000a152c001054b2ccc00142a180020a865988002853b000414ecb2f00050a6600082999656000a148cb0505232bec58a428f96060a3e57c8b12851b2bec146cb0516210a2e57c828b96062c3a144c9e500150a164f0800a8507277c005427d935e002a13dc9a90015095e4d3800a849b267400542499336002a122c9990015090e49a8006848324c40034231925e001a111c92d000d08864958006843f249c003421b924a001a10bc8f9000d08564798006842723b4003421191d6001a107c8e9000d082647180068407238400341ff91be001a0fec8dd000d07ee46d800683cb001c0f2c8d90009077e00381df91ae00120eec00703bb235400241db800e076e469800483b3001c0ecc8d10009075e00381d7919e00120eac8a7000507164518002836f197400541a78cb6002a0d2c6510015068e32780028343175400341998ba6001a0c5c5d1000d06262e78006830f173400341818b96001a0bac5c5000505c62e1800282cb1634001415d8b16000a0aac5890005050e2b180028277157c001413988c6002209bc461001104d622f80088267116c0044131885e0022097c42d001104b621480088257109c0044129884a0022093c4230011049620f80088247107400441218832002208fc4170011047620a80088237104c00441178012045e208800a822b002408ac40f001504460048111881a002a087c009021f102c005410d80120436204800a82170024085c407001504261ca8004820f0e4c002410587220012081c38b000904061c2800481ff0dac00240fb86d20012079c3650009035e1b1800481a30d7c00240cf86ba0012065c35b000903061ac8004816b0d5400240b3869e0012058c34b000902be00280af868e001a056c005015b0d0c00340ab863a0002054c31b0001029e0ef8000814b077400040a383ae0002050c1d50001027e09c8008813b04dc004409b826a002204cc1330011025e0988008812b04bc0044093825a0022048c12b0011023e0948008811b0434000408b8216000203dc107000101de082800080e702cc002406f81620012034c0af00090196056800480c702a40024061814a001202fc0a300090176050800480b70274000405781360002025c0970001012600080498126000a020c00100830244001403f800200fe0478002807b000401ec08d000500ee000803b8116000a01cc065000100de0308000806b0174000403380b60002017c03f0001008e01e8000803b00e4000401b806a0002008c0330001) (ReplayFast.packedGroup 6 0x12741bec37d160d136e57784db8296136603e81c689a30a9c18644cf920e133e47d828c899b2c1c266c9cb1519132e07b8aea8993071c57744c78326131e0a683d885d30ba457e44c595d6131631e84c596e61902261c7db09872bd4261c4fb09870e6c28a44bf93fe12fe4fd8290896f2c0425bc981096f260c25bc93f096f255414644ad893612b624e877a847308e457944ab940e12ae50482908953182c254c61516191286134829e878b1a2c1e2449f9182127e462848889172bdc245cae1090b1d2440f44839602120e4c08483973e2622240c741052d11fe417855688232b7c20844558e82115622a8aec88fb2e8423ec9d508fb276423ecafd08f70cc42444473829e11ce33c8aec88cb0524232446b8ea62bd20cac19515d911960a7877a88c7103c248446195da115622a819488bf2bb422fc19508bf047422fc437051d1176105845d948a1dea22dc6750f0908de11b8af288b32bb422cc68f08b31ce4366428395de0a0e4e3828393760a0e35f828385220a0e38c828385061c8a222c40f092500ae573802b964e00ae0158ae688632bac218c9410c6d109e2138ed6884b1094793442f884e3b62216c4271db510ae2128f2888532bac214c9390853186431d44279da6109e1598ed4884b3c8c212c2b51e490f9e36e83e688472bdc211cad108472c24211c271053d10861cc8af4883f09c420fcaf3083f09c420fc269083f09e420fcaf5083f1d4c3d6440188023baa20ec4011dd9106e2008eee88333d0420cc47b1e85105e2448417891a105e08d840e882b13c428a441395ee104e56884139612104e134829e88232bdc208cad108232c24208c2690535103e237840f88ce0a3a206c7cb15e908fe11f8af28763251c1d8c3b115fd102e577840b8e32102e391840b85060f9a1fdcb0907f714f41fdc3fb081711bc1474197832e2bb2070c61b01c3038457a4409903e2bda203cad3080f2c24202c4f30a29100e57b840395be207a177c2ef15f90bb64ea82ed93b20bb61768afc819f0e04067ca8d019f095c067c9bf0521030658480c18182033e067854083071a640c1c18315e510067738401800a3ba21ffcaef07ff04d40e743fd95de0ff609c81ce87f714f41fdc1330a810fe622c83f993a62bb21fbca93160d0fd64a083f592860c321cac39507eb082c3bd43f396020fce45e83f3926e0fce4c183f192ae0a321f7c93b07df251414643ed95da0fb60a083ed82d60c1a1f5c21707d717a41f5c21507d72bcc1f5c27107d32b2458443e78daa0a421f2c75307cb2bd41f2c26903f10f8e03e8ae687c32a441f0cba515190f7e3a983df8fb21e0a1eec07107bb019c58543db95a20f6e48c8a9284632c24118cac5046308c456543d995da0f660c983d9832a0f6604783d7825a0a3a1eac13509210f4e10a828c87a3253c14643c995e60f263aa83c98d3a1eba1e3c28d078f1d5c1e3c5dd0f590f1634b8290878726ec1e1c9c705210f061318af2877f098c1dfc28106510ef636b83bd8dc20a421ddcb010777253c1ddc939130d0ee64628b00876f29841dbca59076f2bcc1dbc4c516110ed61d983b5875e0ed64c083a991622bfa1d3c44d074f113c1d3caed074f15fc36343a58cfe0e9633382908747260c58043a18ce20e86330829082c72bbc0b1c163038d0e7e27a839f95422c221cccaef0733073c1cbc1a9072f06c41474395829e0e563408aee87272ba41c9c5dd0c010e462a18b08871f0ad4147405395d2014e02985fa871b1504584438b95e60e2e345838b8eaa1eba1c4caf1071319d43bd4387903e2bda1c2c81f15ed0e0e56d8b0087032c1c1c0ca9307032e8454842f385e62bf21beca4506fb12a4578437b853e2bda1bbcf891f3100060008eb286eb0004758437180023aba1b7c0011d590b861708d6e86d70b846b6436985c235aa1b3c2e11ad10d961708d6686c70b846b2401f803e33ea173c2e719cd0d861738ce486bf0b9c671435d85ce33821adc2e719bd0a961528cc686b30a946624357854a330a1aac2a519810d4e1528cbe806f00dc65a4351806e32ca16dc2db19310d3e16d8c9685b30b64637434d85b231b21a5cc4f18a50d266278c5085bb0b74621434785ba3102150c2a118650d161508c30811302246114085810a30421a1c085181d0a7614e8bfe86830a745fe429985322f4a19dc29917a10b5e16b8bc086730b5c5df43339f162eaa197cafb10950ae657c82b884330864578432d95ce0cb6013832d962e00a2194c82515ed0c962b883258b0200c60188ae686471d4c191c321064712cc57941f995ea07e627981f9835207e60fc825e86431d4c190c75f063f08f4579431d95e20c763f2831b8cda1dea18ccaf1063309c418cc26906332bcc18ccaf506331d4c18cc7db0f010c5e57483178afe17ea185c26304790c1e0ce8aec860b02f4182c5fb060715cc57342f5960e0bd652b8a8e85e31a34178c69b05210bae0a481c685c711b4171c475051d0006754800180023aaa170cd6105c30aac6b1403785b600de64e8037806e0b8a16dc2d905b70b8416d403785c200de01b8c7285b3313c16cc2d918a90b8616c82e185c2316216dcc7105b731e464142d985b20b6e16e8c4485b30b6416dc2a118690b6604482d985b63092044c08501130b6460940859816021660680818102021657580858b5a)) (q (ReplayFast.packedGroup 6 0x1b9603e81628dc319d457346db96121b6e10786db84222b22335c6870cd719ac14846d796021b5648b8ae88cf32bbc33cc6790dab19d436ac3e3038d1b4e4908ae88d6b2bb435ac9cd0d6b1d3436346a794ae144a2cccaeb0b3302042ccc5af0b311a960a88ae68d4715c457346a18af21a862b68b0c8d37295c58446938ace2bc2185c30b15e5072e0e58aee8d230664146468d95da1a360c9868d82a60f62344c263053d19de4e6867793b21222135c26304d709ac33bcb090cef2bcc33bca57159119c633a86718cda19c633c867195ce19c6577867180fa0722334c3c50d9d116e578845b8f0a116e22d86698cda19a60b18ae68ccf1d543bf4665961219962798af48cc72bc4331c7570f01148e29186639612198e13985c48cbb060432ec1890819196e45c865b95fe196e03f85208cb31d4c3c244bd8a4612f658484bd897a19661398ac88a4322e4290c5210cb30a9c57f46578c22195e30c828c8cab1d4c3c345598e9a0a7a17dc55915cd09ce13982fb901e2bca17bc2f705f70bec585465395ce194e0138653963200b2328c5710ca315d4328caed0ca305240c9464f8e322bba2ffc5ff15d1181657786058daa1c821a8c5fb15d10ce645e833991721222173cae905cf17ec173c60505cf2414173c91305cd0a764e6829d853a0ce60c98aec85cf060414642d781ba0a2a152cc791901007e00f803785ce00de01b82a59996335a14cc299054b0b5c152c333054b2ea4152cba7054b0ce4152cbb9054b2c6c5dd4037854a00de01b8351869e0d46645835199120d461a8864f9942193e59f8ca28c9b1934327caf50c9f193c328caf70ca33814328c26b1c05193632686519612194670286519012380a327ce050c9f1504701464d9c0a193613c8e028c973b24325c2af1d951926324864b95d6192e778864b87663bca324cef30c930ec477846479e36191e0038f1c8c8b3cb4322c44f1e551906799864180123cd231cc6390c832bd4320cf730c830e7c7b846399ee618e627e8f708bc73d842f1cf630bc7178c2fec4bd1611178e2f185fd8bfa2c1a318c40f072118b604381ca803b0074585462b876e18ae52b838c8ac32bb42b0c7410ac1189e0bd862782e62c2a30fce3b0c3f20c471e400d801a2c2a0cec19d0c3f064c30fc44302ed1206240861e8c47295c1fb461f8e822bda30bc177032903ce57980f381e6185e06b82348a07140c1d346158f5a2bca306c5bd15d10a6e14d8af6800b001414641f58eb207d60fa8af28bfb3d842fec4b51ec517de0a285f782c2103a2f8c78515e117be7c08f828bcf1d4c5794465829211962328af08bc73d842f1c3b71ec5097e1be8f5a82db097c57a416982da05a60b48b0a8bb72bb42edc1490bb712942ecc177033517560b785d582fe0a3a2e9c1cf15dd171e2e38b088ba3318c2e8c5eb18c9173e24685cf824612222e6ccfd0b9b1a6467f458b8d2a2c32229caef08a7162c0e7444f889e114e22985cd960e17364eb8afc8b972bfc2e5c8990b972e4444b45578aae2b9a2e4c2690b93098c2e4c26b0b932c242e4caf30b8f295c2e145c59612171625e85c287f32734576429d939e0a761fc8b06810b0a7404245bb95d616ee03e85ba8b872b2c58445c18ae2155a2dfce3b0b7f211471e42c39c9a0b0e72782c3858616fe1668b0a8b5b16b42d345bd8bba16f62f4828c8b7702f426545b594aa0fda2d8c1cb15dd16b657f85ad96da227a2d3c89915fd168e5638b088b33132c2ccc0bd15cd15262fe8ae88a8315242a04591891a1646244859182661646091828e8b1f2c042c7cae10b1b23044c0431595fe0c561888315964e0c522c5caef0b172c940e5458993b216264e684908afb1fb42bec7f50afb2bd42bec1e115e515ee3d78af28ad71b9c2b5c6d50ad7073c57745678cea1dea2b2c07d0acb05140e3456386fa158e26e83e08ac32bb42b0c57f0ac3275436343a788960e9e1d38afc8abf034c2afc0d90515156e583855b9232156e1db8a928a972bd42a5c25b0a9701bc12f417782ee152e0b5828e8a930a042a4c7ef15e9150e2fd854380a6150e2c18afc850f2bdc143c7e1104509e613c8287850e150e57b85418fee2bca07bc08701ed14f6583853d959e14f652a8a968a77240c29dc9110519139649084e5923e139206fc0df0a7703841454537960214de4c28537841e2602299c7fd0a671fd4299caf30a6705ac299c1f1047d14be3e9852f8fda208a293c75d0ef912f625e852794ca2bca292caeb0a4b01fc07c423d95e608f60fa823c8a4322e4290c8c90a3b0c3457f431b86362bc20c2c185051d146e3208aea8a332ba428cc57f0a33247c2fd44ff810213fe03e84ff810613fe2188afe88d711ac57944fd89fa13fe27f8b0889fb2a8427ec4fd15e9145e5838517939a145e1db8a948a23144428bcb1f0061144e54a8b06897b0edc25ec4bd160d1446573851180be144603480288a1b1814574450b95e6142e11d850b8ebe142e0fa8af48a132a34583423b84762bca283c7f50a0f1fb4283caf30a0f2bd4283c1f5047514162728b068a0719b4576450184ba2bd227acaef09eb052c0e344ed8e9213b63a684ed95de13b657684eb8296071a274c3b309d30ebc274cb0109d32604273c8b915fd138e2b886c689c31d24414449d96121276569849d94ae12763fa8aca86fb) (q (ReplayFast.packedGroup 6 0x1d0e74e837086df3a6c1b7473f9d320dba39cc7391ca90a861508e428e730a8471f400b9c56002a39ace2900150b2671382c88e67389416442c59c460b12398ce2105890b0670e82c0857b1cc415e42bb9c320af2150c2a105751cc61508e1a86d337cc1b4472f9be20da21b3cdef06cd1cb66f6836686cb37ac1b2472b9bd20d921b1cde706c51ca66f2836286b71ca41ad43539bc20d6a150c2a106a51ca61508de28e4f372c399471b9b921cca38ccdc70e691c4e6e287348e23370c39c47099b821ce2381cdbf0ee51bf66de87728df31be43bb434b9b721dda150c2a106951be66dd82a18542367237acda105430a846c146e38542361a170cd5d05c119366af82e08693356c1a4464b9ab20d221a3cd57068d19266aa8346868b354c1a246479aa20d121a1c64706850d066a6834285430a841a046479a9e0a861508d328c8b34dc150c2a11a31190668e82a1854234022f1cd0505430a84677442f854233ca1b0ccd506c10d7e669835e86bb10bc1ae433b999e0d72150c2a1067510be1508cd086b332c41ac442d995e0d621abccad06ad10ae655835686ab10ac1aa42dd994e0d52150c2a105b910ae65482a18542323216cc2a119210a9616c82a4869b0d3415242a198fa0a861508c6685330a84635408585320212213c78901090dde7c3837686672e9c19942d597520cca168c2d10dc5097e12f85e285a30b4437a425f85aa097a212c4250e05107620e8640884b1094384441d883a1912212c4270855107620e8424884f3c64388441d9e2e191a20dc41b0e251006200871886d70dac324441b885a106a200c42708390dae1b58400885b10b47724427884e3b8a1b5c36b1dc110b6326842c884f192c217436b86d6109a326cec70e35192e762872686d73b0c32542bb9c2e0aea1b4c72d0df10d9e397872886cb1cc439543638ec21d421adc76f0c990d4e3a783539bbe1d6a1a5cdb70ee10b8617086fc86930dac39f434786d21d0a1a2c3670ef10d0e1b2878286831e141a0cd4b06c50cee666835a85bb32941a9408981120d2a150c2a10691022604482dc85430cec1a3408981120a8219dc3450677308419dc34306772f941a0433386760cce1998bbc908b1b4c57e46f19f0a1bc67c383768843043421046378c6e2baa341c6830de1131e2638aec8a87150c57444b7877612da22fc45f060d0a0e35d8282819f033c58347ad8f5a2bba2ccc5b30b3119e6336867884d709a413545658aca2bba293c52715e114be2978af68ac7113c2b145678ace2bc2283c5410a0d208e2508af688472b7c211481f903e2bda209cadf082516de04085b687bf0f7c57843db87b62c1a0e4c1c915dd071e0e38aee805700ac018426184c22bd212dc25b15e908d611a8af28f9f1f3c57a473790462bda155c2ab0e6d1c863908aee8e3f1c7c577471d8e3a2bba413c82715ed20864108af68f8b1f1457a47c98f922bd2189c31315fd21065628b0890732b0c584463d8c7a2baa016c02d15cd00a60148ae68337066c576419383262bb23d4c7a915e520965478b06902f2a5c58347cd8f9a2bd23bfc77f15e11ec63d88af28f5f1ebc57947ab8f562bca409c78115e120464c48b00901b2614580480b930e2c02404c89715fd201e00489ea8cbf0ab432f45d78006175a402c86d15f90db6159836c8a7f14fc584425984b22bd22a2c5451611200e44d8afe8ffb001c4d147f7839e2bba0e6c1cd15dd07460e88aee8fa3071c57747cb853e2bda366c6cd15d90f861f08b068f8f2a445834297852e2bda364c6c915d91b3e3678aec8d8f1b1c57646cb8d962bb2391c72315dd18ee31d8aea8f8718dc575463f8c7e2baa2aec55d15cd1f062fd8ae88c07180c574477d8efa2bc23dfc77b15e103f607e8aea86230c4457f40f981f22baa3ddc981160118063008ae8804f009c57347b990d62bf23dbc86915f91ece0e38aee8ecf079c3b3c76715e51eb60ad81c6823b2bbc08ec1cb023b071c08ec1b1023b06a408ec11d051d1e861988afc89fb15d4574439f960e0e7e520839f937e144a187c89515fd0c3627e830d873e2bd217bcaff05ef0c3c17bc30d05ef0cd417b479f855e239a2feca010bfb280c58643b7876e17f2348c6370d23146c348c1fb0d230884348479b95da1e6e22681928e4b1b74392c9f10e490a6614c8be88f130a645f347859ae235ca3c1cd711ae91de66b88d768eef37346e847739b9a374a3b8cdcd1b9d1dbe6fa8df88ec337d46fd475b9bea37da326c64d1c111d463268e0a8e9f1934703464b8c963b32324c6491de9191e3238f1e8c8b191479746418c823cda12fc25f1eb9178e2f18f648c7318e47ba47439ae235e239fcd711af51ce66e68dd48e6b37346eb47339b9a3762398cdf51bf91cbe6fa8dfe8e5b37d4700472b8c9a3832394c64d1c1d1c9e3258ece8e37192c76847198c923bda389c6491df11c463238f208e13191479847038c823ce237ecd711af91be63268e108def18e47bb4037806e33e237ac25f1ebd1b8e2f18f66803f007c68946d98dc61b6636c8290896b04fc25ac153051d0ede25a83b7876e2c1a379cb070de72464549410182021bce1e6828a8de320e4378c9f513451bbe57786ef810e071a12ec55f04b91ba61be86e989362a3206ccaeb01b30e7406cc0d901f91b9633a86e58cda1b9657386e595de) (ReplayFast.packedGroup 6 0x2c7407fc1570c2d0176578805d95e6017627d805d83c2017610c805d894a0176253805d82ee017611f805d863e017602e80ff81fe0a2a45ac04f116b15c40ca48b3860e22ce0cf88b38a3222b62288afc9153013c454c13f11530544454c15311532b9c454c177115315c422f48a795d6229e3eb88a78cae146a452cbe1114b013c5f148a39afe228e0fa8d8091433d0c450c2e31e81226674088999cfe2266440889990ea2c323fdc89916011fae22787eb93961fae0c987eb80a62bf2332c7eb0ccb1fec332489f95ce227e2b4889f8a1a227e0a182fa82f333fc0bcc17919f9053e0a4814f829e1efa1e8caf507a306a41e8c1f104c106162b987c0830725541e840cd8c02031e06680c7818e0a2a079c1830309018e079806380c60a2a255c2ad09552276094828e8dbb2bfc36ec08309a1181639086058c0a1b7244dcb071137290444dc9c70a1109f6576827d960e09f64dd827d904a09f613e86cc8d4702f4351c6a30f81036e64580db81b63222440ce811103220473f42cb9c9e0b2e1658e4c9133202c44ccb97074513462688afe912f023c0c243d383020f4a05fc0bf15cd22564e58afc846f05dc11b42fb95ce0bee17d889596da157230aca570c29224e10c88938336224e04b83d690fb020443e482f95fa20be2b9882f905e1eda445c1e30431217e576885f87b2217e58e819a909310cc424c43f051d1e164f682908d6b3d0c35ac4ab1e81189e0408627810e189e03e862688ff11fc573464582921f4212bc50904af095c1fb46278aae189e4178afe8bc72c1c2f1c91f099911fe2b9847e88932bb4224c5710d690d76224835d887a0a3a11acf43046b28147a040858bc602160428235885608d61af823599ea08d61ae823586aa08d668f82358df208d632382358f0a08d61b0823599ee08d668582359a4a08d601b823586b208d668882359a4e08d617082359a8208d63258235909208d632282359a7a08d632482359b2608d66c7823590be08d66d582359b4e08d66d182358e5e08d638c82358e2208d638182358e4e08d639682358e5608d63948235909a08d639982358e6208d616082359c9208d672382359c8a08d672f82359cb608d672b82359cee08d673982359cde08d63a882359d1e08d6745888a82f72bb40bdc7f702f721dc0cd4173899a2bf205fcafd017f247c05fcafd017f20bc05fc9cb017f15cc05f416982d205ce313828e80c701bc031c063046901c6038817382d205ce147817382f605ce0b983dc912326e4448ca5d0f8d1b7636e829090f32bd443cc30d10f3221c43c488f8266124243dce8110f721ec73f488d9cc2223672e888d90a6223673b888d9ce62236746888d9d12222e3a788578e86215e75e88579d76215e42b888b8ee6222e7878760910f1f9c443c7f50cc9200e4018aec8b2f165c586488589de221627c88839612220e3f68af490fb1c543e847f98ff221f63f4866490f31d4c3e64877812a21de1478877886e21de0968490900705dc0cd421f861e087e401821f83f6087e10f828c90e713cc439cb0910e712fc2e144fd809a2b9a181c30315f902fe45987b6809f013c05fc4fd15cd02de05b80bf817e0a2a438c45103250dfe1bf887192362c1a437c49f10db0cfc57e486b87aa1fda434cae910d315fc2a445a58b4a2c32433ce6b1d0d218e7358e8290c3390472942a1854239621adce411cb10aee1ad82ba86a70d4c15d47039b3e1c0a1a5cd9f06950d0e1a18d8486830d046c2485f8686362a2fac5f51a69216e68d8d34909f17d469d46f99a3634ea217c42f1a051bd66788d0286ab33c4684433b86aa0cea16ec2dd06751b8e37c82a185420af615e835b86b61b8e37a86e38dc6191632283438686190632085f58bea178e2f1842f885e0d761aa835c8d072704341468992322c021aac2d906a9109e3448af6810b021442d4089884e02221a6c42706990a9621382a48e73109c42d46f9884e1ce2150c42705410af621382bc86b7109c1ad46f5884e1be2371c4270de9191621386e28687109c1a14641884e19122fac4270c81178e21385e2885f109c217435d884e0d721aac42706a90b6621382d88533109c14c42bf954e213a149c293057d0b6e55285f4854b0a9416d485b854a324a14cc2a505310d361a6885a8113022464742998532325242dc08919290b6604482d88def1bdc7be42d19e920b4242ccf4705a11dbe7a4876e8eef3d1c3b74425884a3cfa3b0c7611e7d106e20d87768eb71d6c3bb485788363c1242ac75b1e09000674980008ea33a4c3a848539d221d42428ce651cf521367318e7a8e6b399473e400b8016392a393c7351c950da639383688e371c6c1b4472f8e4e1cba425c71b0e5d21266cb8dae8f1336546d7464d9b2a36c2170cd4505c110b66a2864c803f007c6964359803e34aa1a7c34f06b10b6e16d842c8f0b0d3c2164299853231fa044c08918fd1e0e7bf8f8286672ee4199477997760cca16acbb905a91dc65dd82d4883b107479e440188021dc23bbc4011e0d1dce2008f0086d70dac77f477186d63c0a044c08918d10a9604482a48533022414c46f79ede1bda31ccf6d0c710b467a882d08edf3d3c168425f9e9a097a212cf1508491d86789842488373b0420d475b9d7e106a000cea700011d46752800086eb3a8c1ba474f9d420dd21b8ce9f06e1)))) (q (q (ReplayFast.packedGroup 6 0x26c40f3c3b303cf0df40f3c9af03cf0fdc0f3c51503cf0c340f3c8ed03cf095c0f3c9e703cf09140f3c44f03cf26d40f3caed03cf26dc0f3c48103cf2c240f3ca5703cf2bcc0f3c6a303cf0c340f3c1e716011206294849083cf0ecc0f3c63303cf12040f3c27303cf098c0f3caf503cf0f9c0f3c1a103cf1f340f3c7c903cf079c317c2210c5f18bc469c99311a70a34469c8d313d724f44f5c0f715fd26de4d889b7936a26de57489b7960e26de4d789b7876626de28a89b795da26de4db829691db09cc476cb0711db297c476c92911d926de1d989b78d4626da319c0810c65279e57489e78936279a4f4c57f0f81279e58389e786fa279e4d78508936f18d44dbc7d5136f03f44dbc24f15e926d657489b5936a26de24d89b7960e26de4db86e893cb066c4f2cb2d060d278e3f6882893c3295c37949df861a277e1d7851493bb318c4eec0c718c9276e57f89db875e257e198895f92be2bfa4ecce3b13b30ac471e461795fa185e2c086178ae2185e30b89d9854e2b9a48dc07f15cd097612e8af48f4b2bbc3d2c40b0f4b246c39140c98f4a0326178831e818b0314064c0c90515257e03f84d086db257c1b649d7867e1eea019c4cb006700cc07e49d38abe096a4e8c7e7105118c63188b08939f216c1a049c18afe270657e89c18ae2270214ccc7905312726169836c93832b9c4e0c0bd137b16044dec57113732b9c4dcc2a7004d26c624d89b195d226c658389b1936226e64da89b98dd226e651287ba936f113c4dbcaef136f215c4dbcae7136f19443e049b5893626d658389b592322c024d8c49b13632ba44d8cb07136326bc4d8c6e91363113c4d149af92322c024d6c5cf135b249c24649ab88e61fda4d4c01b1615269e24689a796aa12424d2c44b12f5268e4c38488881b322c206c621191106863e481a183321f320c5c18b0343068420649a195fa2686458882e91b32c2446cc8d9121d267e3b3899f8ea608624cdc99b15e9267604381d293370f9c3e649998a2626665ca83f6911704fc445499795de265e0a486ee932b04a418f4523861a148a4c9c679132719cc10c4991866219da139c27904e50936122824c8ec70f143b1c7630f5d22264448e80931f1f4c57a4989889e262207bc3af01ed263625c831e931319dc4c3cb01130f21bc3dd492b8eba204a223c447125526162fe85c293072bbc4c1c0830f591ef657587bd8b521f0a3bec7bd0ef9260621c8981895e141214fc29f15ed183e57a860f83e2183a4bfc439023925ee198848892ef25cc4bbc84112ef0edc4bbca790a0911ee225847a92e30e6457a496f8a6a3bea4b4cf4312d312ac7a049479602251e784894692cf3adc4b3c3b91d6912ae25582e2926724cc58049659c9e25965a88e4c92c738ec4b1c2b71c790cce6bf83338ece3602030c0610665186e645861b8c36322246dc72911b734e446dc8db0df9255e67f895785e233f24a8cd7f12a3079c6c048db91b6368a4a6c2a90f3d252e77d894b9dfa25261e6894987960a2a4a3c9211119250e416830e926b3a0449acb591cfd24ce4ae880c9263060c406492f95ce24be04187d08a9b2c242a6c2910a9b12fc2a6ca630b850b5616a854d8a9a0cca41dce3b107720ec71e492d9d0224b673f892d860224b617c8b0a925710ec14746698cd22bb2494c27115e50b1e72782c7858e3932339c15f0ce719cc57746338c66132a091c123124f04d414749258d9e24965be86ca9247157c12c42ff9d020bfe17f8e7e8c27187430943139b1a369a055c0ab0625215e577885780fa1eb2178c2f110af0024079468386b61a0e73a86839d1e1a0e3a7868390c21a0e73886839d16215a309c0df0c27184c159c2b30519001e003868280f3114423d406d80da01e603c8b0a92433bec490c95f1df9246e36c891b95ea246e0f0816c921f060c1f4490781be1402480ca53102d09ce1398b088d3b1a7c34e42fd9d020bf617e8e7e91f7062447dc213051923ce58488f38c2223ce479865691f323cc14648f79a3e23de68388f599fe23d62ea8cfc87a709041e9469d8d3a0a42479c18311e729541f448f191fa23c6484865691df079c477c1e1081923b658488ed960e23b652a88ed8db60fda475caeb11d7195c28d48e981021322238cb0108e324542c6446988e211a6234828e91cf098c57a48e58b5618fa471c61d11c7184c14648e195da238636688e196d21b2246fc0810c7d237657a88dd83d2183e0d4816c8c13182430748db8c8e362246cc7a911b306243d746959c761a561548e3c836734c40d9c1b31a5d183e3078b0c8b171a3c2c544a9889e12a6437867686431a3c190c695095108f6190823d847a2bd246bcaeb11af157c07e48d595fa23561dc882e8dcf2bcc373c5bd0dcf0a34373c7650f6115f63f6857d8afa1b9e57a86e785020c7a239c6eb08e71b9c148415f88e6057e0af8af0866f0cdc25b48d3960e234e32788d38816234e4e3824d849a1422468c57111a315fc468cae711a3232c57e48cf89d2233648c8b0091972bfc465c3310db9232652188c9927a232641f879e918b2c04462c1830ff5230e57588c38b521f0a457cb01115f22bc3dd48bf960222fe0c1880a917b16043e040cb85de032e06582e88fd727343f545078a16141e28388bb84f22c2245bcd31116f1b64697461795fa185e19882e881ff) (ReplayFast.packedGroup 6 0xa3408fca5f083d003608f800d95a20036584800d95be003656d800d973a00360c7800d801a06460c881af88de06be23381af8ece06be0c981af809e1f020c8c46f0323119c0c8c767032311440c8c44303231f2c0c8c529032314540c8c0ef0323217c0e9400d95ee0036584800d934e003657e800d82020036415800d8f96003613a800c82032ba4080c14b02030614573400d961200364d3800d95fa0036246800d87720036248800d8886003621b800d889e0036574800d823200360c8800d835e0036147800d89de00360da800d8a2a00361d7800d876600361d6800d81da0036077800d95fe0036408800d91aa0036431800d907600361e7800d820200360068ae6835f02540d7c307035f013c3e04191933a06460e9819195fe064603e819191aa2b9a0c7c11f031f2b7c0c7cad1031f2c240c7cb9d031f2b6c0c7c1af031f2bc40c7c149031f1f2c0c7c297031f2ba40c7c6a3031f08640c7c4a5031f063c0c8c5290323103c0c8c5150323026c0c8c0ef03a5063e248818f8322063e0c788b2835f047c0d7cb9d035f06bc196cae7065b136c196c14b065b2ba4196c32d07bf1a8c1efc41307bf2bd4452432d95be0cb657b832d823e0cb633c832d835e0cb6573832d89b60cb6568832d96120cb63e5832d84d20cb6138832d95ea0cb6579832d86fa0f7a0d7cb9d0bf5047e568811f9612047e5ce811f95da047e08f81af835e0cb62fb832d8bf62b9a0d7c11f035f0cb40d7c15f035f2b7c0d7caf7035f2b440d7cb09035f10440d7c269035f06bc2bbcae70aef056c2bbc57706f917fe74085ff90fe39fa2bbcaf50aef2bc42bbc7530efd06be56d81af934e06be57e81af95da06be2c481af892206be19681af823e06be0af81af973a06be2bb81af86fa06be26e81af835e17fa208cadf0f950cb62118af2823f2bb408fcb9d023f2ba408fc11f065b15c43e041af8d9606be3d187c6823f2b7c08fc11f035f2ba40d7cb9d035f2bb40d7c6a3035f2b440d7cb09035f234c0d7cae7035f01f40d7c1d3035f06bc196c5290f9506be57381af8a2a06be25281af875e06be20781af95fe06be04e81af806206be01481af864a06be58f81af95fa06be4ea81af916220c208fcaed023f2e7408fc11f035f17ec573411f95be047e57b811f95da047e578811f8cf2047e568811f9612047e469811f88ee047e23c811f9056047e5ce811f80fa047e3e8811f83a6047e1be811f8822047e08c811f8bf6047e476811f95ea047e0d4811f89e6047e0d7811f881e047e28a811f9616047e08f832d81da0cb2476caed11db01f4476c7d111db0df4476441195be104657b841195a210465848411882224d614d893595ea24d6138893587be2bca2fdcae90bf715c42fd48d391a62ba2452c37d114b1f64452c679114b1e1c452c423114923b657888ed8fb223b633c87be91a72b6c469c9a711a72e74469cafd11a72bb4469c57f0f81229657988a5933e22963a98af090c72ba4431c9a710c72bf4431c48d10c70ee4431c49110c7113c431c82f10c72b9c431c44d10c7110c431c14b10c7074c431c85f10c713bc431c54510c70df4431c3b70f8d217e574885f95fa217e43b885f8f82217e2c188b290772bf441dc031107700a441dc04f106320c43db482b822620ae13b829a8ecf04f43b3c14d051d1c065748701923e1c063e087018a321c062c181928ce720ac3cf462f95e218be575862f902618be3df862f8ea618be43e862f95ea18be3e1862f89e618be1d88514821f2bbc087c1c7021f0204087c7f7021f1bbc087c079021f2bf4087c10f0c5f0454317c6730c5f06a4317c0950c5f06b4317caf10c5f2bd4317c62f0e032ddc380c2730e03126c380cb070e0318fc380c3b10e031724380c7c50e031c043b3c44f0ecf27540cd470195e21c0624d8701960e1c061be870180f21c0657e87018e021d9e584876784e21d9e57987678eca1d9e5808767922a1d9e49c8767927e1d9e146870b94be1f1a380c0790e032ba4380cb070e032bf4380c91f07c11b4e39f86d386de1a562c088628ce71f94339c7db0ce72bbc339caf50ce704f41cc462f827e18be3e5862f8fc618be3eb89708b930c3428a43a981220a3a1acc44d09110b961d782e587522c02152c3d3101507b60f682a58ece2bd200fc037003f0d6400fcd17003f345400fc01f054b33f4152cb4519fd09161a78245854a091665182459942091617282448b033a542c0c9351d2d115676e845588aa160657e85819dbe16061bf8b0088ab3b7422ac6d31dbd00de01b815988aa056657381598b020566576815999da05660ac8cea88ab11542e4caef0b9333b42e4c68519d5160667585818ce633b222acceb08ab057c676434f95d20d3e5f1834f97c20d3e452834f8b022bb200fcd0f003d091639c834e83cf1a540f3c83b15f9068624d81a1854606864d881a18766068628a81a1861a068625281a195d2068658381a186fa06864d781a184ae06861fb81a193ce068612281a1889e06864da81a184e6068647681a183ce068614b81a18922068609981a18a52068658481a194ae068625581a195e606862e481a18b4606860bb81a195ea068610d81a18faa06861f381a1905206860d084558e82115638584558e02115622a862f851a18be42f862f809e1206101855683cf2ba40f3cb0703cf)) (q (ReplayFast.packedGroup 6 0x218e0d481d2800b177c002485f84c60a8a313c07d0c4f2b9c313c6750c4d00162f68005800a031a42acb0710ab275442ac91f0a11213e3f3884f8fda213e579884f89662c2241bcaf3106f078c41bc219106f023c18f482b90561f0a418c08315cd20ae110851a803b025400e47cd95d61f3647587cd927e06d23c9c44f0f27137428444e389c62bb2371c2790dc709c439b46838e821a0e2268aec830b061457444559e76115622a8682869f11541a7cf3b128d056679d815988aa2232042c159010b1154042c34f010b3cec042440188aa1002320c1590c830d3c37142bd82b20af61a782bc85c30d3c170c1590c81007e00f82e0885b007c2164089869e02221a6c34f06990b661a782d885330d3c14c4361869e0d860ac884e86ab05641aa433b869e0cea122c24506c11ce61a787388eb711543ad42a182b20a861a782a08837115420d44259e761092217c34f085d1bd60ac86f48ec33cec3b0441d9e7610723b9c45510a91d9622a877286d711541b545f5869e17d60ac85f485770d3c15dc15905750d0e1a7834382b20d0a392c15919e91c360ac8cf6806f00dc688470b806e343a110c1810443088414646d588261b5636a8afc8e0309e4380cb090e031fd4380c7ed0e032bcc380c3bf15e91abe1c286af90521abe13982a28d5304cc44e457787ce2bd22aec0bd0c7911f60c1847d851a11f654f83e888532bac214c6570c79108e580842391622042209caed08270134438441195de104604184f487032c1c1c0c9050703297c1c043d7889e0f5e51a89a2879f0edc1e7ca5707210cb6573832d8aba0cb62ab832d8c0e0cb641f832d830e060a0c8c435051d007609a83d6801b2b7c006cad1001b2e74006caf7001b2c24006c00d003b2bac00ec01d03232bb40c8c191065b09a4196caf5065b0cb41e7c411079f2bc41e7c3cf08271f74209c7ad0827043c57343cf803a0f3e57683cf973a0f3e1e78413821e2b9a1e7c411079f2e741e7c3cf0827104c211c42308531f1c1be442395be108e57b84238822108e578842382b6108e56884239612108e006842395d6108e0c8842384d2108e57a8423803a108e576842388fa108e57f84239282108e02d81b488272bc424d43cf88220f3e57883cf95be0f3e57b83cf865a0f3e3d683cf879e104e56884139612104e0c8841384e2104e579841384d2104e00e8413801a104e538841394be104e3c984138826108e38684238e2a1b32209caf508271d94209caeb082710a4209c28d082724fc0da43cf95be0f3e57b83cf95a20f3e58483cf801a0f3e57583cf88220f3e57883cf865a0f3e0c883cf84e20f3e57983cf84d20f3e57a83cf84e60f3e00e83cf95da0f3e5ce83cf88460f3e57383cf8f5a0f3e0ad83cf83a60f3e5a383cf8f9a0f3e18683cf8a2a0f3e24d83cf87620f3e1e7841394e2104e0da84138e1a104e38a84138d9a104e3d18600879f0df41e7c7ad079f0f3c209c7c7082716cc2094423803a108e5768423973a043a20fc40f134d1046196841195be104657b841195a21046584841183221046138841195e61046134841195ea104600e841195da1046006841195d610463ed84118ea6104620f841195ce1046208837c883f2bd420fcaf3083f1d4c20fc417083f1e1c1be44178cda058a1e7c37d079f1eb41e7c49b079f0f3c20bc7c7082711f457f44118cea1e1a196cadf065b2bdc196cad1065b2c24196c191065b09a4196caf5065b0074196caed065b0034196cb9d06590f7e4fc87fc879f2bcc1e7c7af079f1f1c1e7c6af079f1a2c1e7c6a9079f1c941e1432d81020cb6575832d821e0cb6573832d81060cb657f832d928206d657581b58c7e06d65bb87c2835f162c3d5419195be1f2a087cae9021f15c43e0401d803a043e2098af4803b2b7c00ec7cb003b0df400ec00d003b2bac00ecadf003b2bdc00ecad1003b2c2400ec319003b2b4400ecb09003b2b7c00ecaf7003b09a400ec273003b2b6c00ec18f003b0df400ec423003b2bcc00ec00d003b2bac00ecb9d003b052400ec01d021f0ec4087c939021f24fc087c941021f1454087caff021f0c34087c4ef021f14a4087c4a5021f126c087c28f021f1244087c44f021f043c0c8c70b03230a340c8c657032319740c8c7650323062c2eb410f8fba043a00ec149003b003400ecaeb003b00740c8c7dd03232ddc0c8c1c70323020431f405b8102016e2d987d0803b052400ec00d003b007402dc1c700b702043e1402d916200b64568338803b2b7c00ecaf7003b2b6c00ecb9d003b2b4400ecb09003b003400ec423003b2bcc00ec37d003b09dc00ec275003b0a5c00ec4a5003b064400ec149003b2bac00ec7c3003b18f400ecae9003b020400ec5b3003b16a400ec243003b074c00ecaff003b0b9c00ec601003b01e400ec04f003b16f400ecafd003b22cc00ec79f003b21dc00ec095003b20dc00ec1b5003b105c00ec02d003b016c00ec3270039064656f819195ee0646568819196120646006819184e6064613481918292064624d819186fa0646211819195e606465758191973a064656d8191832206be3e181af8b6606be37d81af95fe06be3e681af8c0206be03c81af8f2a06be57e81af8f8e06be2278700831f11bc0c74191829206460e3819181021f0a0c7c4370921003656f800d801a0a5a08fc5bd023f) (q (ReplayFast.packedGroup 6 0x29062ea87ae94731a0c0c94a3387de1f0a07ac08101eb0ec407ac0f50f8528be1308a2f82721402516c6d50a8528667348a1992ca399a322c7490c8b1d34322caef0c8b2bb4322c0870c8925f6576897d8ae625f62ba897d95fa23b622b81928187030c476468d82661a322e3c4f30b8d220e278888389f6220a4bbc9bd15fd20de08383108edf184c3b7c26304c11c364de8afc8d0b2ba4342c9050d0b17a4300441d92fa25da1ebc3d70f750b4620e82d08d0310743b74037806e34a223ec0371a4d0916122870c82cf1a140b3cae702cf059c23ec68115e1032623e8b0880e30edc064405d89f20172033c06700e1108608884208afb20dc57841058fea15f207fc0ff15d9018e0828062913f227c57446918d222baa32cc65915e1279e4f38b08940f281c575495192a22c1a242c48515ed222e4458af08c2f15fc30b498193022c1a464c909119123a62d488e887d709cc1f5479386fa1e4a459c8b315ed27964f28aec90fb057c43e490d921a2b9a0ffcaff03ff057c0ffc1ff14332bc450cc1491433056c50ccaed1433286457441ff83fe2c02515c1f502d9289e41e87fc944b290c512c913144b2b3c512c9cd1447295c54c4a1d95ea28761348a1d89e605b250ccae7143316ac50e490d8ae22432492c92515d927ce25c828e921b2b9c486c5ab0aad133e006850883ff2bfc0ffc4cf03ff290c0ffcb0703ff21bc0ffc1ff121b2514486c483121b243458446598fb61962486caf7121b057c486c823121b1f2c486caf5121b09c4486c7db121b2bcc486ca190cb121be458886f944e2bf22e7c9cd07c1133e51184cf8fb6133e57a84cf899e173e4118b08899f2894267ca23099f1f6c267caf5099f1f94267caff099f2514267c4cf0b9f28ac2e7c1450b9f05842e7cafd0b9f2bfc2e7c9450b9f114c2e7c1b10b9f0a3c2e7c5cf10df22e4437c48310df242c57444cf83b2133e0ed84cf899e19ca2e7c5cf10df269c437c43510df04a4437c86f121b120c486c909121b2434282478593e61e12515caed14572bfc515c15f14572b9c515c5ab145720fc515c557145715c45744a2788960ce2512caff144b2514512c02d144b120c512c90b15d1288e57f8a2382be288e2328a238f7e288e5768a2382b6288e5738a238b56288e41f8a238aae288e2b88ae8943b20fc2e04a1982be28660a48a1982b628665768a1995ce28662d58a19907e28662ab8a198ae22ba2509c7791427004c3b848059cde20167388805900a39a2507c2110a2528265748a098a7627a24f3c27f13cd254e5048af687e3254c1f84a098e9a0e12503c5ab0f8528160a58ae68c3f079c30fc61f15fd0cfe4ea833f95fa0cfe198833f867e28165808a0595fe280e4a087ba94032bdc500c7e70e6d27fe58389ff93aa14224fdc23913f70edc40b49f795da27de0a7819293eb2ba44fac57f0f810d462bf835093df2c244f7c279071927b657b89ed8fea1cda4f0c9e1160d0fd61fa89ed92822bfa4f5cd7f13d707b46c04237846e2bca4f3c4b307211b2e3658aec92cf113c4b3c6830a112016733880592ca21823dcc8050f732e443dc46a58afe1a9216bc88d05af259c16bcebb11d5035606a82d6939f0dd44e7c8eb139f3aec302c7430c0b0dc4302c5811d0909f613e8604936f05444dbc1670d990e3e0df838e92a329544a8c90507ed1dee2de87a88c43188457a46158c2a2bca392c67d0ef5121656e84848e170ec429b442f825e10be0968390884b2464574441b95d2106e580841b922e1f021afc33106bf112c249431390a60c4e74683138e9e0c4e75e83139d120c4e3a183139d760c4e20d83139d0a0c4e39f83139d720c4e2008313884a0c4e7878f0881c30ccc070c95101c31c2c070c24501c31c34070cd0b01c334a4070cd2301c3350c070c64b01c33644070cdab01c3007c070c78901c31c4c070c36901c31c9c070caeb01c33284070c0e1062710ac189c35f06271c94189cd070627347c189cd3f06271924189cd8d06270c4c217cda7085f1ccc217c709085f3924217c851085f186c217c72b085f34e4217c42f136f19044dbc731136f191c4dbce47136f36244dbce61136f368c4dbce77136f1bf44dbc751136f26c44dbc2c1136f39144dbce5d136f0a844dbce73136f39bc4dbce8f136f3a2c4dbc867136f1d3c4dbc743136f1cfc4dbcebd136f3aec4dbceb9136f1dcc4dbc765136f0dac4dbcf110849038639c80e1869a038607089dc936b322c4dacc89136b186c4dac0df15e90e3e45b838f83860e3a4d8c72913630d8c4d8cddd13630d2c4d8c333139d038664580e181c2322212fc25f135f3c344cfc41d1e89005e57380178ef2005e00b877093270d7c39243339a620cce36f8d2e86271cb4189c36706273774189c70906270ccc18948eb9d7a23ae20d88eb8eca23aa42ec85d1c9d1b2e36486cb96f21b2a42ec85d1c99258e47e896392120a324a3c91f15d124d602787c083cf258c0f3c1e715cd23b605d828a91d73c3c3b048d58f36235609083d891a7060c58446a595da1a9602786a58ae61a96352879a916709c43e548a39afe228e6c088a3914622ce3af8af4838734c40e1cd2f03871b7c0e1c1c315e922b60c086028f572bcc3d5c7b10f572e2c3d548a584e222962b18b0880cb019418f488d9e96223620c877690ff03cc67e4863828a) (ReplayFast.packedGroup 6 0xd76414835d910a0d76045835d86ba0e7e4e6839f8a120e7e574839f92322c021aec0fd06bb126c1aecb0706bb26f41aec03306bb0df41aec4a506bb082c1aec20706bb0c341aec0a706bb03141aec10906bb0a541aec82906bb1fb41aecaf506bb2bcc1aec88506bb022c1aec20d06bb269c1aec39f06bb296c1aec02706bb2c1c1aecae911990a56579829586ba0a564d3829582660a5614a852b811614ae3f6852b8e8214ae57a839f95de0e7e3fb839f932a0e5a1aec74d06bb1d241aec3fd01150a565798295960e0a56099829581160a563a082958fee0a5600e8295863e0a561db82958b8a0a562898295938e12aa084cb070213203c084cb010213246457440c581fa031624d80c5960e03164de80c5841603161be80c589e6031606281098a56042657a8109910e042652b810990f204264d38109905204261cf81098a2604263a48109936626aa07ec49b01fb2c1c07ec9bd01fb082c07ec4a501fb0df407ecb0901fb13cc07ec4ef01fb2bd407ec0c501fb221c07ec87901fb1d4c07ec82901fb03f4084caed02132794084c56b0213042414ac7f7052b21dc14ac6eb052b033c14acae9052b246458041098dda1e1a07ec74d01fb1d0407ec9a701fb2bbc07ec7f701fb06b420740c595e6031627980c595ea031627780c58936031658380c5937a031601980c5814e031610380c58416031625280c586fa031604580c5818a03f64d380fd8e9a03f64e680fd8a2e03f628480fd8a2603f618f80fd842203f60bb80fd81e603f647080fd8d9a03f657480fd95ce03f633680fd8dca03f60b180fd922603f604088a6818b1294062c20b018b2bcc062c4ef018b022c062c49b018b2c1c062c9bd018b00cc062c0a7018b081c062c20d018b147c062c31f018b0074062cae9018b1fdc062c741018b296c062c027018b246458040a794a6029e14a88ba806729a4019c35d0067126c019cb07006726f4019ca6500672bf4019c9a7006714a4019cb09006704cc019c0a70067143c019c2070067082c019c4a700670834019c4a500670df4019ca6700671424019c79300670fdc019c80f00671224019c3b700672bcc019c03301172bb4045c17713c900ce1958033867a00ce5798033867e00ce07e80338066022e084808b849e022e04580c595ea031658580c58fde03160628a77905229de11c8a778e821e92533cb0714cf1a245744a6586ba299624d8a65960e29965348a65841629962528a6586fa29961fc8a65923e2ba21fccb0707f31e4c1fcc9ff07f312441fccaed07f3066c1fcc52907f304cc1fccb0907f305dc533435d89360d761be835d86ba0fe657e83f98bc62ba21aec9bd06bb29a41aec20b06bb0fe41aec35d14cb1c04414435d8e920d763a6835d87fa0d763fb835d95da0d76183835d83260d7604a835c87f3126c1fccb0707f32ba41fcc37d07f30fe45324a7387fa176a1fccb0707f314241fcc05307f129b6029819294d32ba4534c9bd14d3126c534cb0714d3081c534c4a714d30df4534ca6b14d3221c534c88314d31a245344a6b85461cda534c3f714d30edc46e4a6592322c024dec7d3137b2bd44dec9bd14cb13cc532cb0914cb082c532c4fb14cb126c532cb0714cb081c532c4a714cb0df4532cb0114cb2994534c91915d129963e98a6595ea29963ef8a6594ca29a612587f6937b26f45744a67901e2bca4dec7e1137b2bac4dec9bd14cf126c533cb0714cf233c28a4a6587ee29964078a65876e23724dec49b137b14544dec3b1137b2c044decb07137b26f4532c91915d126f658389bd8f26268a407cb07101f295c407cad307ed0a06140880f84f2203e579880f901e2c2246ecaf311bb033411d4027840e009e1058027894a009e583802786fa009e2848027939a009e1fb8027876e009e3c98027804e23763ef88dd8fa6237657788dd8f1a237652b88dd8f4a0c7a3c6caf50f1b2c243c6c4f30f1b2374318402786fa009e1fb80279052009e013878d8f1a1e1a013c89b004f0df4013c3f7004f1294013c207004f20a4013ca65004f2c1c013c509004f2734013c3b7004f1e4c013caf3004f0c7c013c027137b1b3c4dec16b137b05dc4dec3d5137b22144dec16d137b1fb431847a58ba61e9600e8490804f0df4013c509004f081c013c3f7004f0edc013c23b004f2bcc013cb07004f2734013c829004f082c013c4a7004f0834013c9d5004f2bf4013c257004f1e4c013c89b004f2ba4013c601004f0014013c0c7004f220c013c0270f4b2bac3d2c33f0911009e2b8802795ce009e5808027804e1e9604087a580fa1e92013c571004f2b9c013c051004f009c4dec9bd14cf0ac4533caff14cf24f43cf4a6580e229963ce8af28e4b1c945784a6195da298602688ec94b7059c52dc66d043129665748a59923e150a14ac29514b32b4c52cc52f14b3294c52ccaf514b3203c52cc28115e51a7634e85d494a70a5439b4995803a2652528cae914a324643e04a4f8102293e04387c28f731ee457e45758aea293e2c18a4f95ce29360268afc86531d04194486d8b661f0a1dcc3b910d9292e5778a4b810e132248ecb07123b115c28240d7881e035e31880d781ae14fa2d2c91d1601166e2cd85a487672c241d9c3e907672e8c41c43b187620ece1d98aea94932ba4524c5bd0c011a76004869c8b1b16345804a4182ee))))) (q (q (q (ReplayFast.packedGroup 6 0x109657a842595de10965838425884a123e2e9848f8352123e4d6848f8772123e580848f9232120a212caf7084b2c1c212c9cd084b2b3c212c3bf084b145c212c513084b295c212c559084912164118af4885f082c217c42f090b03f43e1442f92822c020d3c1a70e4510962108028879f2c041e7cad111890efe58383bf8a120efe28983bf920a0efe48983bf8cae0efe57a839f84c60e7e134839f8d362bca0d6cb07035b00340c3c9190a1103f604080fd8b66071a07bcaf501ef184c12c40f387de19ca062c1ad051d029e4488b06814321c457e407789de1452025c91f15d1008e24d8023960e008e011804b95be2c0201acb09006b045c01ac4ef0c6100ce4a2865680532bcc014c31f005305dc014c0f30d99009e0188027963e00a2011c49b00472c1c011c37d00470e7c011c509004700d4011c023004f0cfc33b40238936008e1cf802386fa008e01a802393fe008e57e8023960e008e28480238046009e1fb8027876e009e019802795e6009e4de8027840e009e1058027841a009e2528027804e012e0258077863e01de1518077939a01de40f8077818a01de00e89a680972bac025c0f700972bfc025c6e500971abc025c74100971afc025c7d1009701f4025cae900972c04025cae70097181c025c8c900970bec025c6e300971fec025c18711a5009e575802786fa009e24d8027960e009e1cf80278a12009e01a8027938e009e4e680278046009e12b80278066009e5798027937a009e1038027841a009e57780278e82009e013804b8e02012e1df804b8aee03f2013c20d004f00d4013c207004f2bbc013ca5b004f1d04013c49b004f0e7c0134035893600d65838035873e00d61058035806a012e14a8afc806b126c01acb07006b0e7c01ac793006b082c01acaed006b29640c940238936008e5838023873e008e3c980238416008e011803595da00d614a8035832600d652c8afc8047081c011c37d0047126c011cb0700470e7c011c3f700470edc011c033004726f4011c0a700470c7c011c23b0047008c01ac077006b1e4c01ac509006b082c01ac4a5006b273401ac9ff006b2bf401ac3cf006b1fdc01ac7d1006b007401ac03500970284025c04b084b123c212c32b16150f3e24d83cf960e0f3e4de83cf814e0f3e1cf83cf840e0f3e10683cf8e820f3e52d8026873f126c1cfcb07073f2ba41cfc91916010ca621b819a82f721ac0bd4033893600ce583803386fa00ce019832995fa0ca6105832995d20ca642a8329923e0ca63c9832995da0ca62a18192839f2664583410984861f3a07ecaef01fb1d0407ec32901fb296c07ec1a10e4103163a080c5839e2bba019c49b006726f4019c0fd0067082c019c207006700cc062c0c5021304241cfc3cf073f09cc1cfc829073f0df41cfc5d3073f1d041cfcaed073f0e7c58043cf82da0f3e3f38a6a821326f4084c49b02132c1c084c20b02131294084c37d021304241e7c01d079f0f3c212c9e5084b2ba4212c689084b1424212c3f7084b1afc212c6b9084b181c212c7950f0d0f3e07e83cf818a0f3e4de83cf90520f3e13982a2821303f4084c033021326f4084c49b0213082c084c37d021304241e7c829079f2c041e7c39f079f2bb41e7c74d134d0e7e583839f884a0e7e284839f8d860a52084cb07021309cc084c3cf02130fdc084cae90213246458040fd806603f64de80fd893603f658380fd840e03f610580fd894a03f61be80fd8e6e03f650080fd8fea03f657a80fd850203f60b680fd81fa04264f28109803a042604a8109879e042621781098a2604261cb8109851e0426227810995de042624283d4818b126c062cb07018b082c062c0c502132bf4084c109073f0a541cfcae9073f2464580429595da0a563c98a6c82130314084cafd0213126c084cb07021326f4084c0a7021300cc084c20702130834084c4a502130df4084c29502131424084c80f02132734084c109073f1d4c1cfc7e7073f20a41cfc6b90f0d0d761d88514852b2c1c14ac8cd15d10426584810982da042657a8109960e0426084829595de0a563a0829594b60a564148295852a0d760df835d8e460d76390835d96ea0d7657f835d86620d7603c835d8cee0d76289835d8f3a1b3214acb09052b103c4d341098352107a07ec95301fb1cdc07ec38501fb280407ec7f501fb1d0407ecaf501fb05b407ecaef01fb0e5c07ec78d01fb04a44d340c58936031658380c586fa031606280fd928e27fa062c49b018b2c1c062c947018b2bb4062c49b018b2c1c062c20b018b1e4c062c543032500ce4de8033893600ce5838033840e00ce1058033894a00ce1be8033861a00ce062803395fa00ce01980fd910e03f639b80fd928e03f628480fd8f2603f612b80fd899a03f64ff80fd901e03f64e280fd892203f60cd80fd961203f600e80fd8f4a03f627980fd943a03f63a9899a80670314019cafd0067126c019cb07006726f4019c03301fb029c07ec20701fb082c07ec4a501fb0df407ecaf301fb03f4084c29502130d74084caed021305dc084435d90aa2ba214ac133052b124414ac9470f25042618f8109833604261db8109889e144a07ecb0701fb251c26640c58936031658380c5937a031601980c5814e031618680c5840e031610580c5894a03161be80c581fa0316062810982120a565798295852a) (ReplayFast.packedGroup 6 0x2c0413ec42504fb2bd413ec75304fb150c13ecaf304fb22940c942078046081e1be82078936081e1058207960e081e2478207834e081e268820795d2081e5808207884a081e57a8207840e09f6568827d961209f6459827d8bce09f633f8786840f2c1c103c509040f0a54103c9c515f9069e26881a786fa069e24d81a78046069e05381a795d6069e58381a795ee069e57481a79602069e21281a795ea069e0d3820795a2081e58482078cf2081e3e5820784e2081e57982078ea61e1a08fc271023f047c579410995ea04261f381098212266a0d3c0a7034f2bac0d3c023034f126c0d3c4d1034f0df40d3cae9034f2c040d3c425034f2bd40d3c679034f069c103c7530f0d069e10581a78046069e05381a795d6069e24d81a7960e069e24781a78bf6069e57381a786fa069e26c81a78cf2069e26881a795d2069e58081a7884a069e57a81a7841a069e10381a795d2069e42a81a795fa069e44d81a78a12069e58381a78f0e069e3e081a7834e09f6362827d8d7e09f6141827c840f126c103c37d040f029c103caeb040f2ba4103cb07040f123c103c509040f2734103caf3040f2154103cafd040f2c04103c55b040f1e4c103c5fb040f2b9c103c207087b082c21ec4a7087b129421ec43d09fb01f427ec48909fb269c27ecaff09fb074c27ec98709fb007427ec93d09fb08e427ec0050c01136626c8aee89a30df4268c49b09a3008c268c0a709a32bac268cb0709a3123c268cae909a32c04268c42509a32bd4268c7c109a31f64268caef09a306b4268c44f09a31944268c85715cd109657b8425960e109621384258f961096579842584d210962128b0888432bd4210cb0908432874210c4f3084300741c8438386621342141c08105072dd44bb40a78842029e57f80a78046029e24d80a7960e029e10380a78416029e10680a786fa029e053828395da0a0e1c1828395d20a0e0878283917a0a0e57382838f820a0e30082838a320a0e57e828393720a0e040828381060a0e57782838fca0a0e52d82838f0e0a0e0d3828387c20a0e3e382838f2a0efa0d3c283034f1afc0d3443d960e10f61be843d801a10f6284843d8f2610f64e6843d93aa10f63d08488877f2bdc1dfcb09077f0efc579438389360e0e583848e814f126c053cb07014f029c2474173810205ce2d4817389fa26e2053c173014f1f94053c0a70707008c1c1caf70707082c1c1c49b07070df41c1c543070718041c1c7c107070e0c21ec193087b1b1421ec66d087b0f8421ec7c7087b1e1c21ecb09087b1e5421ecaf3077f09c43e5438387620e0e011838395ee0e0e24d8383960e0e0e1be8383889e0e0e2b183838f8e0e0e58483838f960e0e28a838384e60e0e138838384d20e0e186838395e60e0e52e83838f2a0e0e4cd83838cfe1e1a0b9c0a702e70ec40b9c42102e72bfc0b9c49b02e72c1c0b9c20b02e712940b9c98302e71fdc0b9cae702e706140b9c10f02e7150c0b9cafd02e727940b9c19302e702540b9c43d02e7158c0b9c28f02e72c240b9c4ef0a29029e21080a795fe029e10580a7814e05ce3ba81738ed605ce3f281738fb605ce37781738fa205ce0408173877e18fa053c421014f2bfc053c49b014f2c1c053c37d014f029c0b9c48f02e72c1c0b9c173070727341c1c509070505ce03c817393ea2bf2053c421014f2bfc053c023014f126c053cb07014f0df4053c577014f2bcc053c173014f1f2c053c079014f2bf4053c947014f029c2e2c1850b8b008c2e2caf70b8b126c2e2cb070b8b082c2e2c20d0b8b12942e2c37d0b8b2b9c2e2c9830b8b150c2e2c1930b8b0c1c2e2c02b0b8b158c2e2c1270b8b02642e2cb090b8b0a3c2e2c2690b8b00242e2caf50b8b0e9432a4173893605ce5838173891e05ce1be8173893605ce1058173960e05ce580817395b605ce14a81728aef2c042bbc4210aef2bfc2bbc0230aef126c2bbcb070aef082c2bbc37d0aef15dc2e2c8b30b8b01e42e2cb090b8b2bf42e2cad10b8b251c2e2c50907ad15de583857795b615de2bb85c58fd614222bbc91915d110be247842f960210be4a0852a8843082c210c02308432bdc210c0fd084310bc210caf508431f6c210c4210aef126c2bbcb070aef0df42bbc48f0aef2c042bbc9410aef14ac2bbc6430aef18642bbc7cb0aef15ac2bbcaf30aef09c42bbcb090aef158c2bbcad1134515ae3a9856b949215ae3c3856b919215ae339856b8cf215ae573856b88262bf2217c023085f2bdc217c42f0ad72c242b5c2690f9514ae580852b870614ae45c87ba885f008c217c49b085f0df4217448f919a2ba2217cb07085f109c217cae9085f2c04217caf3084b2b444f044218046108624d8421960e108621784218ed610863ed842195ea10862108425928a109649d8424890b13e428a442595ee109641184258f961096213842596121096139842595e6109630686148843082c210c421084b03f431f4421885e10863ed84218fca10863b584218eea0efe57a83bf80460efe57b83bf89360efe58383bf840e0efe10583bf894a0efe1be83bf95d20efe24283bf96120efe21283bf95da0efe24783bf959e0efe2f183bf95fa0efe4f283bf852a0efe21083bf8f960efe21383bf8baa0efe13983bf877e14ae53a857a891f2bbc247caed091f174c247c17b091f10dc1cb442595d2)) (q (ReplayFast.packedGroup 6 0x1914435c3b710d71e54435c60110d71434435c5a510d72dbc435cafd10d725fc28246a782421a9e57986a789721a9e18f86a782be1a9e0bb86a7912e1a9e57686a78e9a1b32322c4f30c8b2c24322cad70c8b0c34322c8870c8b28542e145179612145e56b851786fa145e26b85178a2e191654c864592322c0228bca790a2f295c46e449d835a2c02140c3af0a2904962a08820820b126c082c105024b2bb4092cb07024b2b74092c9cd024b1ba42474105820a04961d78514820b1274082c6a7020b265c082c7d5020b2bd4082c7df020b1914082c4f3020b13e4082cb09020b2b5c082c86b020b0a04082c153020b12d4082c177020b0414092c1250a2f12e428bcb070a2f0df428bc51710db065413e486b8faa21ae57a886b89e621ae584886b95ae21ae27c886b893621ae1be886b894a21ae0bb886b904221ae583886b83c221ae185886b891e21ae1db83f6893b265c24ec86b093b126c24ec7d5093b2bd424ec37d093921ae1d785148d4f0ebc353c86b0d4f2bbc353c7d50d4f2bd4353c49b0d4d133648a84cc8d4f2bcc353c37d0d4f145424ecb07093b2b7424ec30d093b13cc24ec49d0d4f2c24353ca110d4d21ae043886b8e2e21ae3e8886b932e21ae0ad886b95ce21ae24d886b82be21ae583886b88922ba2403cb01100f3c24403c9210e411fbe63187ef967a31923f5c87f19fd1f9e48581828f4339bc390c4fd0e411e76577879d810e072a3bdcae110511b4e43386d28eeb06cc3bac8b715dd1dae122876b99961dae2df876b83ce1dae27e876b9a161dae691876b9a7a1dae324876b9b1a1dae6d3876b8e121dae1a6876b88561dae4c9876b9a0e1dae68f876b9a721dae323876b9b121dae6d1876b8dfa1dae1b2876b8e621dae723876b95ea1dae6ee876b81b61dae394876b81121dae160876b85ba1dae722876b8dea1dae72e876b90b61dae739876b86821dae747876b86961dae000876b86a61dae1ad876b9cde1c8674589ce8a8f2bd42a3c1eb01a72bd4069c0d30a0111f62e8847d93ba2bca205caef0817102c23ecb750e4110b65b08546803f00dc00fc42d003f11f400fcaf5003f007c3b5c3331a9111f601b847d885a11f600f847d8366351a01bc245006f00dc23ecd0b08fb1dac23ecaf308fb11f43bac1791a291dae122876b806e1dae685876b88fa187e2e68d168b7f228c2dfc9eb15e1079e30f81e795fa079e0f385bf8b7e2bfa216cd4108591c8e0c9872387da111a380c6c10e03013c0c946ed8fa21bb60e586ed812226b2122cccb0489031627e80c59cd2031673080c59cee031657e80c595e2031645180c59b32031642980c582b2031672280c59d1a031616080c58e9e031639480c591d6031637e80c59d7603166d180c58e8603166c480c59d12031632380c59ce6031669c80c59cb6031669880c59a5e031616580c48b7f16fc376c9d915cd1bae57886eb8ea61bae3ed8812808b011458546c38f2a1802357c44f0d5f27344bd469b81061322267cb07099f24542674289911a1bda142c289050b0a142e146699e8619a635a8669955619a6557838a8cab27c432ac7070cab27e433440198ef2006600c877085af13f416bc53b05af3a3416bc74f05af1d4416bce5d05af106416bcf4b05af1ddc16bc2d70cab056432ac7430cab399c32ace890cab259432ace571ce9190e77d864387e23bf2312c62515e918563248615868e18366a3860d836634e229dce610a7739dc29dce790a77399c29dc9651cb503ce29d80f381e60a322f3c7650bcf0dac2f3cf0f135d178e258838c8b8b1b5c2a445838dae1f022bdc6d70f8115de4fe88068aeb2ba42bac91713e915ae2ee853a8acf15cc3e0451988f62bfa27eceb709fb0ee475a44e1852e138615184e18e821386139882889a30edc268ca570a0911ae3f08566887b008c10c43a58faa27421acc14715cd0a561dc835885071d34414416795e6059e52f816783ba059e0eb877a82bf057c0b3c16715dd00ce57580338f8600ce01984c485032e34140c88705032bd4140c28100b908263e18209841220aa13ecb0104fb2ba413ec57504fb24643e0427b8b062ba2106ce57041b1d0c106ce751d11082e3f684e0840f119c24841bd892206f624481bd815206f609481bd961606f60de828e834f1d240d3c7df1051049e4478514823f2bd408fcddb023f0ccc46d410995d604264a0886c814f204c053cb7b0efd0266137809984ce11aa011c49b00472c1c011c20b00471294011c37d0047123c011cae900472c04011c1a70047008c04ccaef013306b404cc00d0133113c04cc295013322540bd402384fa008e011809995ee02661be8099893602661058099960e0266053809995d602662478099834e026657680998f960266139809989a20266574809996020266212809995ea02661068099894a0266103809985060266584809984e2026657980998726026613d80998212026608f80998f0e02662a18099874a026633e8099832602661838099801202660938099851e026604c843d805610f657f843d927a15aa13dcaf304f72c1c13dca5d04f71f1c13dc27b0af50a0e24d828384160a0e5838283891e0a0e0d3828395da0a0e2b182838a86064a13ec02304fb0df413ec49b04fb082c13ecaf704fb2c1c13ec48f04fb069c13ecaed04fb1f2c13ecae904fb) (q (ReplayFast.packedGroup 6 0x55e1708157868a055e3d081579b46055e37e815786ca055e39881578ac2055e73081579cee055e39481578582055e3ce81579cba055e73981579d1e055e3a781578a2e055e00f815786d2055e393815790a2055e3a881578682055e1a5815786a6055e0ab82cd86b60b3640282cd9d160b363a182cd8a4a0b363b282cd9e1e0b3634082cd9e1a0b361b582cd8e2e0b3636982cd8f120b3632082cd9c9e0b3672682cd859a223a0a0c141033d236e57788db828a236e0d481c88c8f191c5804779895e1de62588779872e274a323c917084513ae3d084eb8c8e13ae1a284eb9a8e13ae0d9885a880f2bd4203c55f080d004e577801380fa13aa007cae7001f1dc4007c779001f003c009c0131615234e1ad88d39cea234e40288d39d1e234a00cc01915cd234e0008720919b2e3c413440784ba101e04d825a85673224159c0d50567101c159425f9e1e097a464c407051922562258b06812b025444ac09702d92186577886180fa2186430889489d713ac57748bb8e7e1c5a144c2890bdd229e39584738e62158222acd3108ab11cc69740d59916035606a8c8882af11540abc35b02af28640abce7502ad223e698888f9a5e223e0e0888e914b191c3d048a381120b721c7cd31071f0e3c697489b98c6226e2f68c64912f12cc28248958aca118a448c2c10f39223e0dd8b0a8a071134281c6830a0521fe1cb81ca8fff1ffc35048798a2221e669188798d4e21e632588798c4a21e66d588798e2621e61a68879885621e627e88799a0e21e668f88799a7e21e632488798c8a21e66d388798e1221e61b388798e6621e629588799a7221e632388798f4221e66d188798dfa21e61b288798e6221e62b088799cc221e673b8879803e21e61b488798e4e21e6428887995ce21e6044887985ba21e637a887990aa21e616088798f3a21e672e88799ce621e67478879800221e639088799cde21e672b887986b621e6161887994260aea438c407191121b642d8340804f009c573486b80fa1f42430c1610fa116fe11185a683cf2c1c0f3c9cd035903160f380c4823f16fc08f480583ce201227ecccb13250c4e27e831290ab16fc4d840e1999603860f380e189fa038222ac1e708ab13f422a434f89fa0d3a042cccb010b079c042c4fd010919062df8641999619060f38640857b16fc15ecccb05790b8666582e086c3332c1b0433b99960cea16ecccb05b9002e0f3800a8f13079c430475b89fa1d6a150c5bf0543332c150435b83ce0d6a3b9c4fd0ee517d666585f4857716fc15dcccb05751c9e0f387268687332c1a1c5bf06850d062df8340803f007c3c4c5bf0f1119362df864d803e19323d0c5bf1b111e760f38e448e2f13f475c4037806e3502122c2451a191a9e01b8d428c8b16fc6c646258b7e36422b0c1e71c8d14ae0f38e488a4b13f475d451789fa3af2288c2451a15138e0268196893b39cc24ece5702af3a3c3d0406595e6019624b80658932019611b806582ee0196032828a828305040abc157051d106e57b841b8fa62802203cc8b080f036c312406995ce01a6034851083ef125c0fbc49903ef157c0fbc28b03ef14040fbc25b03ef07dc49343f9909e0fe61cb8af486b31f7c2454281891e14aa106c20d1601024e0488093812605b2106cad51261073e1d7852482b313f40acce6102b339740acce7902b33a340acc74f02b300040acc8eb02b305640e7cebb039f2864106410595de04160a48398816b1134248404b875e012e28a804b820a012e577804b8fbe012e578804b809602d605a81cf8faa073e57a81cf8502073e1ac81cf89f2073e24e81cf896a073e03c81cf886e073e57e81cf8922073e1ec81cf809e106a025c35900970414025caef00971f54025caf500970ebc025c0b500971f7c025caf10097126c025cb070097101c025c28100971014025cb0900970df4025c4e3009701e4025cafd0097073c025ca5700970174025c04b07f1138e1d78514893b041424ecaef093b1f7c24ecaf1093b0df424ec359093b1f5424ecaf5093b0ebc24ec0b5093b126c24ecb07093b101c24ec079093b2bf424ec85515d10d66082835995de0d663ea835995ea0d661d783598fbe0d66578835989360d665838359880e0d66387835997020d66576835986b212761be849d89c61276198849d95fa127624e8b0089c72c1c271caed09c72bc4271c67709c71b1c271cae909c72704271c4e312350d661d7835986b2145224ec91513fd0d6605a8359820a0d6657783598fbe0d66578835989360d663ea835995ea0d66583835985020d66387835997020d6627c835995d20d662b0835995fa0d66198835989120d662278359886a0d66271835986b20a3a140c10505032bbc140c7df05032bc42524105810e041638b81058992041609081058e2e041605a8105810e0416082828195fa0a0619886ec820b1c5c082425593fe095648a8b06820b2ba4082c10504ab2bb412ac57f083504160438105899204160a5810595ce04162b981059602041648b87c0816b28a405ac105016b2bc405ac7df016b1bbc05ac15f016b0df405acaef016b021c05ac7e1016b0ebc05ac7d3016b2bd405ac79d016b0a0405ac255016b03e405ac77f016b02d424ecae9093b13cc24ec4fb093b094c24ec24b093b048424ec397093b06c424ec49d0a2f145c322c6a70c8b) (ReplayFast.packedGroup 6 0x1f2a144c28916111d6e2b8875b8afe1d6e573875b92362bf206ec73901bb0d3406ecc8b01bb322406ec0dd13b90fb645083ed851e0fb61f687768e2f34e438bc6f90e2f070c38bc8f512c91bd61e886048ad317942b4c5690a9116b641f82238b5a088e1118a4882cb05942d346cb866212520c3c187160d0496131812485e32bb4178c6c705e30bc449246af8ef22bd234ac133092114ae5a68258880316bc200c8430aad0dc6576837190d20dc62bf83718f461b2a1b7c37106df14ac1b7cf0f06df10041b7c8bb06df1a541b743a995ea0ea625d83a88d4f2ba4353c5710f810ea625c83a98abe0ea651783a9875209821bfc37f10890fc64a483f180060fc2325c44f0c972754325c4930c97275c57e464993aa19263578afc8c8b2bbc322c0870dd918965778625872e072217ec28b05fb252c17e45619d2e158657f856185f2158609885619d121586726856192ee158672b85618eca158673785619e1e158674285619332267a295c75b0ec114963b9876086df0dbc38b43498d4e0d2201bc0370c89145e3538644848b09146924511848a348a1aac5111a450b7616e835486770cec37a437586ea145a1b8c3710a490b26164852a858b0b142b0434986921892322c64b0c490d1e1a3864489fb1924322435786ae13f20dec3d5037916362c689a29077009c41d407184c601c243fc87f15dd1c3e43f8aee8983130457946558e1e195206bc0d71611082e56b820a93ff280c580474f8e9e2ba2369c6d315d9274656c8a128b9f173c58349c393fe2ba22c0c58115e11cc63988b06912f225c58349318faa24c246dc8db15dd0d661ac8af6839f073c575469b8d362bba216c42d072125f62568af088bb15c44be439582be1172034c37d0729017e02f8068814f029c578498d8a82294a0dccd31037306e469747a18e9a1e863a487a192fa1e8657387a180fa1f4224ecafd093b39a424ec2c70939181e47f859792160a32196c50d065b1f04196c90b0009050e58081439232050e57381438c0e050e17d81438ff6050e0a1832d92ba0cb64ac832d8b2e0cb23a7c9190f810bc64e182f08e872ba43a1c50d0e871f043a1c90b0b7914ee10b83b2883339dc20cc53b1cd10d161a287a084bf3a2412fc74304bf149412fce8d04bf1d3c12fc51704bf106412fcf4b04bd258635a8961852225864e887768e671d3c28b47238e6614aa16ac2d515cd0fb617f815881ff0fb407fc72301ff111c07f495b8b5e256e421830e8da70544530460595e618160bb8605931a0a3a2f3c6050bcf1b4c2f342e987720ba21dec3bd15dd228e6a388a395de228e08f88a390aa228e06d88a291373bec44dcefd1137258444dc95b1619177e157859598c616566328595913616562ef828c877b0ef42ca46d18f461b422cac5950e3d284e3fa882891931b043e0440d9912103620688c89423259442d49ff8bc218024fec4f902ed274e3a4879c9367274c2954901960e24064d9890093eb2bc44fac66d0f7d1d463a0875195da1d465c087518e4a1d463df875195ce1d460af8751945a28e22c0c13f0b0307a410c40018ea2000600085818b023a3217ecaff05fb3a5c17e49ed800a180a182c91f06091cfe1ad873f900a1cfe73a873f9d161cfe742873f8c0a1cfe39f85e78a4a179e38b85e693d70d6457b49e388fa1daa4ecc93713b324f4146407183c201c2319c3b10c65274e396873293a317fc0ac49c19382207a4e7c3b910190436044810c938b27544e2c915153116d658385b5851a16d64b185b48db71b6c146499993323c32435caef10d7056c435438795ee0e1e1c389c1971a2082159c40d056502fe05f8afe93631bd44d8c2c7136326c416e49bd96fe1f12446cb01111b245c2c646f195fe1bc674b86f1925a0562180ccff06031a7467e42f99d020be673f82f985fe0be618082f985f205a2215c42b09f90bf617e81588983054c260c4b5098305dc260c4c1063d097e189825f9d0a097e446825f8e7e097e37b825f8e2e097e378825f8bde097e200825f9ef6097e490825e9373253c1f449b181aa022231cc7930325097e1b5825f84be18e2451c8a30de926be5708b0089db1d24276caef09db01f427649ab90f60562316c62d15dd266e576899b832a266e0c9899b829a05da266c4cd160d266645d836a932b07c418f41bf837e0a3a4c3c94b130f000c321410d85ba261a01ac10d0069264e5838993892e200a46dc07d11b521b6436835282d705ac318498786a6261e37a886d90da0d2a4bfc4fd12ff10ac4bfc35712ff328c4bfc61b0111102e2058aee92ef1d0c292496585ba1bd24afc5d5060d251e5158af48bc72c242f1c4f30bc5160e2bf85828063010c01849318e821e72058c0b10a09249e57b892795b227b248dc95f15fd23ae57b88eb95c2254a470cb0111c30ee4470c33111c30e8c470c91715f9223e002850a8c2b2bd430ac61504b9102e1f3840a8f3b2b644f142cd859a2bb2398c4bb0e630dcc282461583e60a2a2d2c8790eed07de0fb8af486c316941b0c9190a090b061608b0085c3096c170c09b0a010b3602683d885832b6446241578a22055e69181578d4e055e1a681578856055e27e81579a0e055e68f81579a7e055e1a481578c4a055e6d581578e26055e30a81578c8a055e6d381578e12055e1b381578e66055e295815786c2)))) (q (q (ReplayFast.packedGroup 6 0x15672e80558542015673c80559cea0156402805591a6015674780559d16015642c805586ea015623f80559cd2179a008c45100232bc4008c13f00232bcc008caff00230cc4008c495002304cc008c3d900231aa4008c469002305dc008c8a90023011c008c239002301b4008c60300230c44008c107018d00160a9800595e200162528005893600161be8005861a001602e800595ee0016579800595d2001648c80058f960016459800584e6001612880059612001605f80058022001657e8005800a0156169805595ce015626d8055817a01564458055843201562c8805583da015610e8055877201561838055833601563dd8055874601560278055889e01563db8055840601560c18055915a01564de88ee80230174008caf100232bcc008c8b300232c24008c7cb0023054c008c49b00230df4008cae900232464008c0b90023061c008c6c50f8100165788005894a001605f80058302001602e800595ee001614b80059e12001624d80059ed200160a980059ef200161bb800595e6001645980058f06001637b80058232001658480058f960016136800584de001612880058a1e00161be80059c2a001657480059232001657e800585a6001611480059a8e00160028011934200462278011833600460938176800b376c002cdb5000b366c002c333000b2bcc002c179000b345c002c355000b34f4002c4fd000b369c002c709000b1cac002c473000b399c002c01f000b212c002c727000b0d24002cdab000b1c4c002c72d000b1c8c002c851000b2bf4002c573000b3d2c002caf1000b129c002cc79000b0374002c921000b143c002c4a5000b126c002c37d000b2bfc002ce97000b0014008c1110023045c008c4f70023049c008c3ed00231644008c47d0023113c008c89100230ee4008c8e10023047c008c7b700232554008cd1f002320d4008cd0700231034008c08906ad001657e80058ae60016578800595e600160bb8005860e00160cd8005889e001621b8005902e00161478005876e00160f180059116001611c8005817a0016075800580220016301800580aa00160028059818e016602c8293906a0a4e17b829385260ae2114cafd045315cc114c50f04532bc4114caf3045308a4193c02d064f20bc193c44f064f049c2ed422995fe08a64ce8229810e08a2169c9d5030d08a6579822995e208a62528229827208a60bb822995fe08a62878229894e08a624d822986fa08a62ed8229860e08a62278229886e08a640b8229851e08a61db822983c608a60d58229847208a600882298c0608a65858229818e08a61938836830301740c0caf103030a5c0c0caf30303054c0c0cae9030324640c0caef0303071c0c0c3fd030303ac0c0c88b03030a3c0c0c437030319443e040bf80ba02fe57b80bf95e202fe57980bf916602fe58480bf82a602fe3e580bf84a202fe13980bf8a1e02fe25280bf893602fe1be80bf861a02fe57480bf923202fe05f8181920206062e781818172060657e8181800e06064e5818191820606238818195ce06061d18181817a06064458181843206060f68181843a06061838181833606060278181886e060624381818f6e060614781818406060609b81818306060618a8181915a0606416818187ce1f1205ccaf10173129c05cc4a50173114405cc9e50173022c05cc193017308ac05cc21d017308a405cc4f7017304cc05cc4950173086405cc3b901730b7c05cc2d3017302e40c0c3a303030db414540079232001e57e80079396001e46080078ae6001e0038181874606063db818187ce060641a81818c0606060c1818183020cb60c487c4817f129405fc49b017f0df405fcaef017f079c05fc3fd017f265c05fc86b017f022c05f431f8c9e0c7e5bf871e82a72ba40a9c91902a7054c18fc3b50a29054e57481539232054e274851480bb2bcc02ecae900bb246402ecaf100bb280c02ec32d00bb2bd402ec4f900bb01740a9c14902a704fc0a9c153063f2bbc18fc31f09171504245c1250917098c245cb810e6d0c7e579831f82ee0c7e578831f83c20c7e302831f863e122e2ad837c80bb2bcc02ec05d09171e4c245c12509171c043e0432d95e20cb6574832d94060cb6266832d82a60cb6579832d92320cb61be832d89360cb6253832d84020cb63c9832d8a1e0cb62ad832d89160cb6093832d91520cb60bb832d865a08e2245c14909172bbc245c7d509171d24245c48b0983274c260c82909832c24260c2730981133650184cd95d2133657884cd95e6133648c84cd894a13363c984cd8a1e13362668a15824e28560bb8a15833e09f2266c49b099b0df4266c919099b1ba4266c793099b1294266caf3099b133450ac9cd142b2bf450aca15143b1f5450ec749143b273450ecaf3143b20a450ec885011528565398aee94072ba4501ca03142b246450ac3b50a29284e0bd8a138d8a2942501cae914072464501c4e90a2926660bb845e901f0df4407c49b101d21a61be8869893621a63c98869901e21a62318b088493092457743b587620ed61da886889831454260c201098313bc2604415873a1052434cafd10d311444d148458772120a1ffc3ff07211c761ad88048493193c124c71d049309241f342fd893a0bf241fcaf1107f04fc41fc219107f025c0cd4779809e1f023b9c5730f811d8657b876184e2) (q (ReplayFast.packedGroup 6 0x960d080258432009652d80258476009636780258ae20096573802580a2009601280d18fc6034632780d18b321d6a012c4cb004b235c012c02501a3034407dc0fb05d9036657880d995d2036648c80d982a6036640780d995e6036600280d995da03660ea80d995de036649880d995ea036624d80d986fa036612b80d98dd203664e380d9916e03666a380d9894a03664ab80d99b6a03664b480d99242036635180d9939a03667a580d985a6036673480d99ed203661fb80d9894e036668a80d986ee03666cd80d99c26036640f80d99042036606780d99576036655f80d99ef2036606c81e38f06078e63c81e38dee078e23e81e38eee078a0eacaf103ab2ba40eac91903ab054c0eac80f03ab2bcc0eac00503ab2bb40eac0eb03ab126c0eac37d03ab0b4c0eacafd03ab0fdc0eac1d504032bd4100c85f04032084100cabb04031fec100c8cb0403043c57341e386aa078e69e81e38692078e6d581e38e26078e6ee81e38e5a078e39181e389fa078e6d381e38e12078e39581e388e6078e73081e39cee078e00f81e386d2078e00581e390a2078e78481e39016078e3b581e38c6a328a0eacaf103ab2ba40eac91903ab054c0eac00503ab2bb40eac931020d054e574815395e2054e002815395da054e48c81538dd2054e0a981d58d7e1f020a9c15303032c240c0caf5030303ac202415395e2054e002815395da054e574815381d6054e0a9818195de060658481819232060635181818dd206064e6818186fa060624d81818ab6060612b8181894a06064e08181874a06063ea818195e6060613881818afa06060d08181881e060612481818c66192a0a9c91902a71e4c0a9c6e902a727340a9c48902a70cfc0a9c5bb02a71a9c573410790ae041e57381078ae21f02075cae901d72bc4075c91901d71ba4075c3b107ad038e57980e38ec60a42057c0af01c7252c24e40cf8fc6100a05fc0d7051502e618f8aee80b326fc54c401195ee004649380118fea033a002c011000b2bd4002cae9000b001402ccaf100b30df402cc49b00b3129402cc55b00b3278402ccb0900b313cc02cc059017309a405cc2a3017318c405cc2e10173038c2c0405995e201665748059800a01660088059894a016648c80598dd201661be8059893601662ad805993c2016657a80599612016602c80b989e602e625380b995ee02e605c80bf95fe02fe05f80eb8e6e033e5c08820817f2c2405fcaf1017f150405fc9ef017f151c05fc9490ff502e657880b995d202e600280b986fa02e624d80b9802202e657a80b993c202e658480b9875e101202ccb0900b32bd402ccaef00b3052402cc78d00b309e402cc26900b30e6402cc82100b328dc0c7405595fe015602e805580aa01664c5805996da01663cf822280232bc4008cae900230014008c91900230df4008c49b00231e4c008c9e100232c24008c01100b30ed402cc05901731f2c05cc491017314a428a406d926a0f6202cc01100b3001402ccaf100b32ba402cc91900b31e4c02cc05900db0e94036c741017100465748011800a004602c801180da00465788011893600461be80118de6004652f801193c2004658480119232004612b80118dd200463c98011894a004651a8011802202fe4e680bf937e02fe50d80bf946e02fe51480bf8f7602fe1d180bf8f8202fe13e80bf8f9602fe45980bf87ce02fe10d80bf88c202fe0c980bf84e602fe34e80bf82be02fe0a880bf829202fe37380bf855602fe57380bf8e3e02fe49e80bf8c0202fe2b480bf8ade02fe1de80bf8a9e02fe4e180bf95fe02fe3ca80bf8cbe02fe58680bf93be02fe06780bf83aa15da05cc0b9017f04fc05fc935032502e6252886880b32ba402cc91900b32bc402cc6e900b31e4c02cc4a500b32bbc02cc14900b3284c02cc49b00b30df402ccaef00b3079c02c406d95ee01b63ea8a0080bb24dc02ec93d00bb16f430040598292016648c805994a20166027863880ab262c02ac5ad061d001e73480079cc2001e73b80078002001e72e800680231d241d2400792960bf2002caf3000b0174002c005000f109c57a400582a60016578800595e600165748005923200162528005894e00162878005800a001e09f80078402001e00380118b2200461dc80118f760046008805588a2015603c8055934e0156093805595fe0156354805582ee01564548055927a01564f6823880230544008cae700232bf4008c5730f81001e02e80079c2a001e6da80079b36001e5788007800a001e0a4800795de001e19980079a8e001e01b80079b56001e389800782a6001e57980078f96001e12880079bb6001e39680078e46001e253800795ee001e63c800781ba001e78480078936001e7b480079ef2001e1bb80079166001e3c180078dee001e58480079242001e136800784de001e1398007894a001e09f80079142001e00f800786d2001e393800795d2001e0a8800795ce001e0af80078402001e287800786fa001e186800782f2001e48c80079202001e2e78007800e004668b801186aa004669e801189fa00466d380118e120046395801188e6004673080118e6a00460088055885e015614080558ff601562d78055926e015649e8055994601564aa8055830601562ca8055881a0156215805585aa01566838055857a015632080559a3e015608f80559122) (ReplayFast.packedGroup 6 0x1600280d9960e126a068c9d90f75005e73480179bb6005e6cd8017803e005e57a80178666005e01b80179b56005e39780178e4e005e38980178e5a005e391801790a2005e1aa80179a7a005e27e80179b4e005e38480178e56005e23980179cc2005e73b80178002005e1bb8017869a005e4bf80179a0e005e68f8017823e005e44880179cba005e0ac80179ce6005e05780179296005e12f801781aa005e00b80d19cde034619d80d190da0d6a012c9c115ed0016574800592320016002802595da009657880258dd2009601280d18d7e1f02038c0d915dd0096574802595e2009624d802586fa0096038802593c200965798025800a009657680259232009601280d18d46034637480d18ab603463c980d1894a034607580d181a2041e57a810784c6041e0f081078616041e2be810781f6041e4e681078b12041e0968107824e0a3a07dc0e701f7143c28040d180e2034608380d195de034600280d195da034649880d18f96034603880d1800a034657680d195d2034608380d195de034649880d19c2a034601280d181d6034678480d198f2034608980d18232034648c80d195e2034624d80d186fa034612b80d18dd203464e380d1916e03466a380d186ee034625280d18f2603461fb80d18ab603464e680d18d4603464f080d181a203ee3c180fb95e603ee4ab80fb9b6a03ee4b480fb92a203ee49080fb9e9603ee16980fb9cd203ee57e80fb9ed203ee68a80fb9b3603ee13680fb87ae03ee33b80fb895203ee19880fb8f8203ee1d180fb95fe03ee2b880fb929e03ee49e80fb928203ee7bc80fb8b2a03ee20680fb994603ee2d286f681d72ba4075c91901d72bc4075c49b01d70014075caed01d70df4075c25701d71ba4075c9c701d7041c075caef01d722dc075cd4701d70ddc075c4a501d71e4c075c3f701d7156c075c9cd01d71a8c075c07101d72784075c0d101d71e0c075caf301d7255c075cdb501d725a4075c92101d73d2c075c2d301d739a4075c4a701d73454075c81f01d72084075c38701d703ac07dcabb01f731e407d410795d2041e57881078936041e1be810780e2041e4f0810795e6041e002810795da041e4a881079232041e351810785a6041e57e81078dd2041e4e38107939a041e1fb810784ae041e3c981078912041e08381438772050e198814393ae050e3e081438746050e57f81438762050e4a0814393b2050e2b881439576050e55a814395ce050e0ad814380fa050e10c814383a6050e07c814383da050e0f081438db2050e31087c481f7384c07dcd9b01f70d5407dcd3d01f70d2407dcdab01f71c4c07dcddd01f71cb407dc72301f713f407dcda701f71c2407dc72b01f711cc07dce6101f739dc07dc01f01f70da407dc72701f7214407dcaf701f73da407dcf0901f7202c07dcf7901f7145407dc63501f71bdc07dc88301f7328c07dc9e30eed034657980d1957e034655e80d19042034613880d1874603462be80d187721112038c00500e32bb4038cae900e32464038caf100e31ba4038c07101a31afc3e0407181f601c6584807195d201c65788071893601c6002807195da01c61be807185a601c657e80718ab601c648c807187ee01c62538071894a01c60a98071828601c603880d195ea034613480d189e603463c680d18a8e034631580d195de03464a480d18ff60342038c00500e32bb4038cae900e32464038caf100e31ba4038c9c700e3126c038c37d00e3095c038c45500e33454038c15300e3050c038c5cd00e331e4038c5d100e30d34038c97f00e3341c038cd1f00e334e4038cf0900e303ec038cb0900e30b4c038ce6900e32bf4038c9cd00e33da4038c3f700e31e4c038c4a700e31294038c37700e3366c038c48900e3107c038c10700e30cc4038c9d700e30ab4038c3a500e30344038ce9500e30f0c038ce1500e31d84038c93d00e32504038cf7900e31014038c5ff00e336cc038c98700e3328c038c28900e3376c0384153870e06020a1caf302872c240a1cae902872bc40a1c00502872bb40a1c91902871a8c0a1c49b02870df40a1c2d302872bf40a1c6e9028727340a1c55b02871e4c0a1c4a7028712940a1c271028715f40a1c3fb0287103c0a1c4930287192c0a1c3b902870cc40a1c3a302872bfc0a1c949028724f40a1c00307e503ee57480fb95e203ee48c80fb8dd203ee1d883d681b31f7406cc5b30491034657680d1923603463ad80d195ce03462a480d18cde03463d186ce804b009414b407186aa01c669e8071869201c66d580718e2601c639680718e4601c61a380719b4e01c638480718e5601c623980719cc201c673b80719d1a01c63998071803e01c639780718e4e01c6428807190a601c60ac80718a4a01c644880719e1e01c639480718eca01c637e807192ee01c66d180719d1201c61a280719ce601c642d80719362396a012cae9004b2bc4012c005004b2bb4012c919004b1ba4012c153004b0094038c6bf00e31ae4038c74100e31d2c038c73d00e31924038c86b00e3050c57f402595e200965748025923200960a98025901e0096579802581d60096002802595da00963518025893600961be802585a6009657e80258dd200964e38025939a00962ad802587ee00962538025894a00960ea802595de0096498802595ea0096092802583c2009606c802580e2))) (q (ReplayFast.packedGroup 6 0x366c013caff004f00c4013c3af004f2244013c077004f23dc08f40179612005e57b801795ea005e134801782a60a6a00acaf1002b126c00acb07002b001400acadb002b2b7c00acae9002b2b4400acb09002b1d8400acaf3002b129c00ac415002b11f400acc79002b36cc00ac00d002b351c00acaef002b0ddc00acf69002b3de400ac289002b385400acaf7002b2e7400ac4a5002b0df400acd9b002b0ccc00ac06d002b173400ac16f002b2bf400ace69002b269c00ac479002b103c00ac2ad002b060400acd15002b0a5c00ac119002b044c00ac143002b1a8c00acf09002b2b9c00ac9db002b051c00ac0d5002b29c400ac9bb002b271c00ac677002b0f0c00ac40b002b02fc00ac331002b27c400ac7dd002b3a5400ac0b9002b328c00ac017002b020400ac0db002b009c00ac879002b00544a5418195e206062528181800a060624d8181960e060656d818195a206065848181934e0606207818188ce0606237818195be06065748181973a06063e58181852e060625a81818a52060635181818a2a060610c818181de060604f81818d4e009a0b7cb0702df27540b7c57f02df1f1c0b7c6d10b8901b6578806d893601b6583806d800a01b656d806d95a201b6584806d973a01b6252806d95da01b60b7806d88a201b64d3806d88ce01b20b7caf102df00140b7c49b02df2c1c0b7cadb02df2ba40b7caed02df2b440b7cb0902df12940b7cafd02df0c140b7c16f0303113c0c0c491030320fc207416f95e205be002816f893605be583816f95be05be576816f95b605be574816f95a205be584816f8ec205be57e816f860a05be6cd816f86fa05be252816f894e05be5ce816f9c2a05be006816f95de05be6a3816f9b6605be20a816f88fa05be68b816f852e05be212816f81c605be573816f82a205be10c816f831e05be63c816f869a05be4bf816f8f8e05be1db816f830205be448816f823e05be68f816f9a0e05be67f816f99fa05be47a816f82de068603b81a1875e068617281a180e62bfa0c0c37d03032bc40c0c49b030300140c0cb0703032e740c0cadb03032b7c0c0cae903032b440c0cb0903031d840c0c7c703030edc0c0caf703032bb40c0cafd03030c140c0cd9b030312940c0c4a7030338540c0c37703033da40c0cf7903030a240c0c00d03032bbc0c0cd47030336cc0c0c415030311f40c0cd1703030a5c0c0c42503033c240c0c0e303032b9c0c0c151030308640c0c333030300dc0c0cdab03031c4c0c0cddb03031cb40c0c7230303007c0c0c36903031c9c0c0cc7903030d340c0c97f030314440c0cd3d030313f40c0cda703031c240c0c72b030311cc0c0ce6103031cd40c0c11903031f2c0c0c275030309dc0c0c18f030317bc0c0c6f7030300c40c0c8b1030301fc0c0ce95030301cc0c0c09f0303025c0c0c1ef030320ec0c0c3070303252c0c0c0810303013c0c0c2d7030302e40c0c8890f6d01ce5848073881e01ce147807389de01ce03b80738a8a01ce1d8807381de01ce3238073907601ce039894880ff2b9c03fc3af00ff01fc0c0c077030320ec0c0c09f051d00c6573803195fe00c61d7803180fe00c628a803180ee00c62968031851e00c677d8031813e00c601886f081c72ba4071c5730f8102fe57980bf95da02fe74080bf9cfe02fe44080bf8bfe02fe43a80bf878a02fe07180bf8d9e02fe40087fe80e313cc038c1e900e307ac05f406f800a01be583806f95be01be70a806f9b3601be006806f9a8e01be577806f866601be01b806f9b5601be68a806f88fa01be63c806f869a01be4bf806f8a2201be69e806f89fa01be6d3806f8e3201be576806f8b9a01be683806f9a3e01be69c806f914a01be6d1806f8e2201be1b3806f8e4601be00f806f86d201be393806f8dfa01be1b2806f88e601be730806f8e6a01be337806f95ce01be330806f973a01be578806f8d4601be1bb806f9ed201be7bc806f95b601be568806f851201be584806f823e01be448806f9cba01be73c806f800201be0c0806f937601be4ea806f878601be057806f93e201be2ff806f851601be038806f802e01be03781a1839e3a520c0caed030317340c0c00503032c1c0c0c00d03032bbc0c0c66f03032b9c0c0c15f030331e40c0cb9d03032bc40c0c6a3030311f40c0cd150303351c0c0c37703033da40c0cf7903032b6c0c0cad103030a240c0cb0903032b7c0c0ce1503031f1c0c0ca5d03030dc40c0c3a1030302bc0c0c5ff03030a2c0c0c017030301cc0c0ce95030301fc013415395e2054e5848153882a054e2538153894a054e57a815389e6054e20281538a8e054e07d80d78516035e0f480d6820f219c1b740d59cd203566a380d595de035619980d5806e03566d580d5803e035668a80d5869a03564bf80d58a22035669e80d589fa03566d380d58e3203561b480d58e4e035657680d58b9a035668380d59a3e035669c80d5914a03566d180d58e2203561b380d58e46035642880d58dfa03561b280d588e6035673080d59cee035600080d58d8e035622c80d58d9a03562b680d58af2035608380d5817203562d980d58b3a035665180d59136035645180d590f2035644880d581aa054e72e80ae8287043c576410793e2041e4fc83c4818318c4060c0c1080d03ae69880eb9a5e03ae0e181be81b30b84318400595e2) (q (ReplayFast.packedGroup 6 0x1208ec44b023b2bf408ec005023b15fc08ecaef023b189c08ec4330239088e37e82238e06088e6da82238682088e2e68a10843b1b0c1fb407f95d201fe2a1807f809a01fa10dcaed0437150c3cd40f1846603c611380f1833603c60a680f084332ba410cc91703dd080e15a839684031544100c555061d07be08081ef8f421f020a2c14503df058414741eb8006060a0eac1d515d107a657681e9829629820f1cb4904b507861e38af283ab18040eacb6f0a19073e33a897c837f057c0dfc675032506860fa8af483030cc40c0c97b0303046c322416f8ea6204a0a9cb0102a724640a9c7931345050e4438820823f13443d441178d2a200a078c22f075100160028b0081cb1414072c6a90921038e0af839881ab2ba406ac5dd0a1902fe57a80bf897202fe25d80bf872e248a05ec7e3081102e602787c0814b0a241bb409f84be0dda04bc78306ed02161cb825880ff247c57e407382be01ce0a4807382b601ce2248ae680df222c037c17700df0ca4147406d833601b60c9806d814a26a2018cd3d0691009e6838244802f2b9c00bc151032500564ba80159216005647f80159dfa00564d5828c800b2bc4002c005002b0ddc00ac37d002b126c00ac4a5002b129c00acb07002b3da400acadf002b2b6c00acad1002b2e7400ac00d002b2bdc00ace15002b3de400acb09002b0a2400acaef002b351c00ac415002b005400bc761002f005c013cae9004f31e4013caf3004f36cc013c47d004f009c018caed00633454018cb79006300c4036c9a700db103c036c7cb00db0ab4036cd9b00db0ccc036c03700db36ac036c71300db0d34036c97f00db1444036cd3d00db13f4036cda700db1c24036c36700db1c8c036c01f00db0da4036c72700db1734036cd0700db347c036cd3900db2294036cda300db1bf4036c36500db11cc036ce6100db1cd4036cb0700db09a4036c52900db14d4036cddb00db047c036c51500db3bec036c89100db0ebc036ce5d00db2bfc036ce9500db3c24036ce7900db234c036c15900db0d4c036c5ff00db0d2c036c3c300db0d04036c7c700db216c036ca5d00db0a44036c3df00db20f4036c84300db0acc036c019067500c65768031960e00c6006803195de00c65ce803180e62bf2013caf1004f126c013cb07004f0014013cadb004f2b7c013c015004f2ba4013cad1004f2c24013c761004f2bcc013c415004f2e74013c4a7004f1294013c7cb004f0a5c013c18f004f009c018c9a700631144018c4670063103c018c529006314c4018c53500631224018c4b500631454018c0ed0063224c018c21900631b04018c097006307bc018c5490063067c018c28b006317ac018c2df1391009e002802795e2009e24d8027960e009e00a8027973a009e4648027800a009e57880278936009e583802795be009e70a802795a2009e58480278ec2009e6d980279b36009e00680279a8e009e577802795b6009e00b80278666009e01b80279b56009e389802786fa009e574802795ee009e21280279bb6009e39680278e46009e00f802786d2009e39380279cce009e428802795fa009e18280279e12009e14b80278232009e3e5802784ea009e13b8027831e009e2538027882a009e23e802798f2009e1a6802792fe009e1bb80279ed2009e7bc80278512009e5ce8027894a009e68b80278a22009e07180279a7a009e573802789fa009e0a880279b4e009e10c80278e12009e395802788e6009a00acaf1002b001400ac49b002b2c1c00acad1002b2c2400ac415002b003400acaef002b2b7c00ac4a7002b0df400ac017002b0054018c03100db19bc036cae700db01b4037c18100df276c037cf0900df2bc4037c00500df2c1c037c00d00df2bbc037c66f00df2b9c037c0bd00df2b7c037cad100df2c24037c76100df36cc037caf300df2ba4037c42500df01bc52d4073960e01ce574807393aa01ce1b887c680db0014036caf100db126c036cb0700db00c4036cae900db2e74036cafd00db15fc3e04031800a00c65788031893600c6583803195a200c656d8031961200c65ce8031894a00c65768031806201b64d3806d88a201b6233806d926a0f62018c00500632bc4018c49b00632c1c018cadf00633854018cad100632c24018c761006336cc018cd9b00630034018cd4700632bbc018cadb0063005c018c333006300dc018cdab00631c4c018c37d00632ba4018caf700632bb4018c4250063376c018c72d00631c8c018c01f00630da4018c7270063129c018c415006311f4018cc7900630d34018c97f0063345c018c511006334f4018c4fd0063369c018c70900631cac018c47300633984018c73500633c24018c29700630464018c7cb006309d4018c2770063063c018c0150063057c018c37700633da4018cf7900630a24018cb9d00631294018cafd00630c14018c0e300630864013c027006322c4018c03100db113c036c49100db119c449403195ce00c65788031960e00c657e8031860a00c610c80319cce00c678480319a2e00c6576803188fa00c658480319b3600c63e38031876e00c603f803180e600c674a8031822e00c600c8031813e00c604b803183de00c647a8031907600c61838031851600c64a5803181ca00c60788031809e00c60218031991200c665180318f7200c61ee8031810a00c61678e4c804f) (ReplayFast.packedGroup 6 0x2144062cd21018b1d5c062caff018b3a54062cf09018b34e4062c219018b2294062c777018b368c062c711018b1cac062c473018b3984062ce77018b0894062cdb3018b1dac062c0c5044f3454113c87b044f1b043a142259612089657482258f2e08963cc82258c0208963f383e8824b26e40f040dd95c203763a6814280cb2c1c032cae900cb2c04032c00500cb2bcc032c06501bb2bbc06ec7df01bb0d6406ec50301bb125c06ec27d01bb12b406ec15f022d01965798065960e0196580806580ca037624b80dd8a1e037606e812595da04962268125822e049609381259336049609e81258a8604961bf80e481bb001406ec02301bb366406ec01f01bb2c1c06ec49901bb125c06ec06501bb3d2c06ecaf301bb0374092cdb5024b384c092cf6b024b2ba4092cb01024b31e4092cf79024b08bc092c27d024b2bf4092ce69024b3524092c125044b2b64112c921044b14bc112caf5044b3774112c0db044b06cc112c4f3044b13e4112c4fb044b212c112c037044b025c112c7eb044b2774112c727044b36ac112c6f7044b0224112c713044b0d5c112c72d044b341c112c027044b1c8c112cd3d044b2144112c4fd044b369c112c709044b1cac112c473044b3984112ce77044b0004112cf09044b1b94112c181044b0ae4112caff044b1f84112cca3044b2594112cd21044b34e4112c8a5044b368c112c6fd044b1ca4112c891044b3974112ce73044b3a3c112c219044b1ddc112c807044b1dac112ce6f044b3454112ce57044b0b2c15e4219800a0866372821992d20866450821991b608660d4821995ce08662d8821990860866040823c824b2c1c092c005024b2c24092c4f3024b2bd4092c7d3024b089c2564065800a019610c80658fa6019657a806589f201965748065960201964f5806595e601965838065892e019603281258e9a0496576812582ee049615e81258876049625c8125832a031e1b0854280cb2c1c032caf300cb0014032c21900cb1f4c032caf500cb13e4032c4f300cb2c24032c49700cb13ec032c7e100cb2c04032cae100cb27ac032ce1300cb2084032c12500cb0194063caed018f031c112c177044b134c112c995088d01963fc80658cca019657980659602019657a806595c201960928065960e019627c806589e6019658480658932019624b806589f601966ee80659ed60196117806595fa01961678065846e019622b80658e6201960328225844a0ad62af82b4859f36d4167cd49059f06cc167c037059f0014167c023059f3664167cdab059f1c4c167c72d059f1c8c167caf3059f0374167cca3059f10ac167cc79059f036c167c4fb059f1264167c9dd059f0224167c2dd059f0914167cd3d059f13f4167cda7059f1c24167c72b059f11cc167ce61059f2c04167c22f059f39a4167ce77059f13e4167c497059f1fac167c965059f3484167cd39059f2294167cda3059f1bf4167c729059f2244167ce5d059f39cc167ce8f059f1934167c84b059f1c9c167c735059f0004167cf79059f13cc167c097059f1bdc167cd15059f216c167c341059f0d2c167c353059f2c04167c005059f2ba4167c22f059f39a4167ce73059f1c74167ce8b059f0dd4167caf3059f2b84167c125059f143c167c499059f125c167c023059f0df4167c4f3059f2c24167c235059f2484167c4fb059f13e4167c11d059f3c24167c807059f2164167c2cf05a71dfc169c1f505a708fc169c57105a715b4169c57905a71d6c169cae705a72264169c8db05a71cfc169c28f05a73a54169c4b905a7185c169c37f11b90b3e372800484332c0410ccae104332bcc10ccb07043323ac10cc38504331cdc10cc88501172bb4045cb0101170014045c497011701a4045c08b0433086457e416b86fa05ae13e816b892e05ae409816b95da05ae0b582cf8ea2209a15ecaef057b1d9c1cc42b986fa0ae601187be856b1bd457942b3919a0e12158c30d0b8d0ab657682ad8a1a0ab63d882ad809e257a155c37d0557008c155c7d302dd031e57680c782ee031e3fa80c78a82031e11b80c78932031e0ca80c7818e0aae027850c846f08dc155c53313e50a86011881281bb31e406ecae901bb1ce406ec0dd05430d34150c8710bbd05ae2a0816a847f2bcc11fc50d047f031c11fc23f054305dc178429b806e0a6e326829b90960a6e393829b9b560a6e389829b8e5a0a6e391829b90a20a6e39c829b88560a6e013829b9a7a0a6e27e829b9b4e0a6e384829b8e560a6e239829b9cc20a6e73b829b80020a6e683829b9d2a0a6e57f829b98f20a6e574829b9cb60a6e739829b9d1e0a6e399829b8e420a6e292829b9cde0a6e787829b9cae0a6e3b2829b91220a6e4bb829b8e520a6e744829b8dfa0a6e43d829b9b460a6e2ca829b914a0a6e044829b9a720a6e4b28d20852712e41fc427d86fa09f6011827c85232bcc148c12500510a262a0828984d2209a140c8871051034e57a80d383e6034a13ec7df063509262e582498492202213cc49104f304a4136426f8ece200a136caef04db1f44136c1cb04db0f543b3425f95de097e0b0887e84af25ec57e424985622bf211ec5c115cd08e63008239831222fa119c8ab101908be574822f922e27a2114c5d915d9078e57a81e38972078e05f81e3872e078a0b5cb0902d712cc0b5c78f02d705ac11e42278dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec406ec49701bb2c2406ec11d01bb03740facdb303eb1c4c0fac72d03eb1c8c0fac85103eb31e40fac5d103eb0d340fac0db03eb02240fac35703eb17340fac02703eb34f40fac4fd03eb369c0fac70903eb1cac0fac47303eb39840face7703eb00040facd0703eb12640facf0903eb3dac0facf7903eb02940facd1f03eb34e40fac8a503eb368c0fac6fd03eb1ca40fac89103eb39740fac0af03eb07d410cc6af0433101c31841f59c2607d66ee81f5806e07d66d581f58e2607d639681f58e4607d663c81f5869a07d657a81f581b607d604481f586ae07d601381f59a7a07d627e81f59b4e07d638481f58e5607d623981f59cc207d673b81f5803e07d639781f58e4e07d642881f5800a07d62a081f5850e07d665181f58ed607d64b7849083c72c1c0f1c05503c72c240f1cae903c700140f1cb0103c727ac0f1caef03c7022c0f1cae103c7106c0f1c1e303eb12640fac49703eb008c0fac37d03eb2bd40fac51503eb02fc0fac2b303eb12c40fac4af03eb157c0fac39703eb09640fac1f5043308641cc42b3800a0ace58082b395c20ace20d82b393d60ace57a82b396120ace57682b38a8a0ab623382ad88de0af20f1c08b03c700140f1cb0103c72ba40f1cae103c7106c0f1c9eb03c72bbc0f1cb0903c701540f1cb0703c71d340f1c82103c715040f1c49703c712640f1c6af03c727bc0f1c515017f13a405fc065017f242c1f8408b80aa022e583808b95d2022e580808b800a022e579808b86fa022e011808b817e022e576808b8116078e56c81e38a5e078e0f182ad844e0ab657782ad8fbe0ab63a882b2844f1134113c499044f125c113c0d3044f0d84112c3b50a29078e58081e38116078e56c81e395d2078e57981e3960e078e05f81e395da078e24c81e380aa078e062851481a72bd4069c4bb01a7157c0f140c5960e03161d880c5873a031627480c580ca031644680c5921603160c180c595fa031600180c588ae0316398828a81172bcc045cb07011702fc045caed0117125c045cae901172c04045cb09011712cc045c08b018b1134062c361018b150c062c207018b0f64248408b95e6022e583808b9612022e259808b8932022e02a808b9602022e570808b8116031657a80c584fe031606980c5871a03164a480c580ca1452045c00501172c04045c9eb01172bbc045cae101172bcc045cb0701172c24045c4b3011702fc045caed01170154045c7d301170e14045c6e3011701a4045c3ff011502fe00280bf95e602fe01180bf960e02fe24c80bf892e02fe1be80bf80aa02fe57480bf960202fe11780bf84fa02fe57e80bf95de02fe06280bf889602fe28a80bf876202fe06380bf95b202fe29780bf95ea02fe37280bf934602fe3bf80bf83ea02fe05f83608287251c3bf40dd95ea037625980dd84fe037630780dd881e037624980dd885a273a063c005018f09f4063caef018f2c1c063c497018f2bcc063cb09018f031c06ecaf501bb279c06ec27f01bb183c20740c7960e031e00280c78fa6031e37284ac818b0014062caf3018b09f4062cb01018b2c1c062c499018b0154062cae1018b23ac062c74d018b1f4c062c821018b1504062caf5018b1454062c39d018b13a4062c615018b2ba4062c4bb018b04741b04065876201961d7806589ce203202ace1300ab3dac02acb0700ab2ba402acb0100ab001402acc7900ab3de402ac06500ab174402ac88700ab0d3402ac37d00ab008c02ac2ab00ab125c02acd9900ab2bd402acddd00ab007c02ac0db00ab13cc02ac4f900ab022402acb0900ab025c02ac35700ab2b6402ac6f700ab050c02ac28700ab004402acca300ab2bbc02acd4900ab0b7402ac1b300ab091402ac03700ab34f402acdab00ab13f402ac72f00ab369c02ac72700ab1c6402ac72d00ab1c8c02ac0c500ab2bb402acd1700ab23d402ac2bd00ab347c02ac96500ab045402acd3900ab216c02ac8a500ab0d0402acda300ab1c0c02ac71100ab0d9402ac72900ab11cc02ac89100ab398402ace5d00ab1cd402ace7900ab000402ac08700ab36cc02ac34b00ab0d4c02ac71d00ab0d6c02ace7500ab3a3c02ac055018f3d2c063c8a1018f1ddc403405589f201565768055857a015608a805589e601564438055861a0156276805580aa2b9a043caed010f10ec043cae9010f12e4043c0c713350156576805596020156584805595b201565748055800a015651080559462015651d80558b8601562d18055929e01563a18055809e015606e805580aa021e485808792d6021e2fc8087841a021e3ab80878efe021e0af82ac80ab2bbc02acae900ab180402ac055010f1e54043c087044b132410cc15f0efd03764cc8aec818b384c062c005018b2ba4062c065018b0aac062cddd018b008c062cd99018b2bd4062c4f3018b2c24062cb01018b2b64062c011018b3524062caef018b06cc062c037018b36ac062cc79018b1744062c34d018b036c062c089018b0d5c062c887018b0a1c062cca3018b0b74062c245018b34f4062c4fd018b369c062c719018b1cb4062c723018b007c062c72f018b1c9c062c143018b3de4062cf6b018b025c062c6f7018b2484062c4f9018b2c1c062c497018b0df4062c30d018b08bc062c5cd018b0374062c6e5018b2bf4062ce69018b2594062cf4b018b1dfc062c181018b) (ReplayFast.packedGroup 6 0x2bd41554055817e015602a80b1960e02c605880c195da030622680c18026030658480c195d2030658080c1800a030620a80c18a2a030605a80c1831e03061da80c1855603061b080c18962030629881f6817f004c05fcb09017f001405fc4f3017f2bd415540b180aa02c600980b1961202c600880b1960e02c658080b1800a02c611780b18cf202c657e80b186fa02c601180b1892e02c613e80b18efe02c657780b187ca107a045c25d011712c41b04055802201565848055800a0156574805580260156580805595c2015602a808b8556022e57a808b84d2022e583808b8932022e20a808b8a2a022e1d8808b89d2022e05f808b911a022e1bf808b8bc6022e29f808b95fa022e4c081f680ab004c02acb0900ab001402ac4f300ab2bd4155403589e600d64c7828080270044009caf30027004c01acaed006b2c2401acb07006b12cc01ac271006b001401ac03500ab113402ac99300ab141402ac0b100ab01a402ac12100ab0154045c7d30181015624b8055804601561be805589de0156279805582ee015657a8055864600c63e9881280272c24009c0c700270014009cb07002713cc009caf500271f4c009c6e5095900467b58011960e0046574801196020046002801198f200467bc80119c26004602a8011811600462e88011869a0046018801195b200464908011924e00463fa80118a5e004600880138fc2004e57a80139bba004e57780139a92004e651801381b6004e0d980138856004e0448013806e004e16e80138c9a004e12280139a7a004e27e80139b5a004e39780138e4e004e1be80138046004e24b80139b32004e6d380138e32004e39680138e46004e074801395da004e68b80139a3e004e69c8013914a004e6d180138e22004e395801388e6004e73080138e6a004e0b580139e96004e0fa8013844e004e22680138026069604b81a59b66069628a81a59e12069624481a595ce069637b81a58dfa06961d881a5875e06961da81a58772069639481a58a6e069640681a595fe069674a81a59216069644881a5929e06960c181a58b7a06960f081a58eae06963d581a594c606963bf81a5834a0806343896083c72ba40f1c39303c718040f1c7bb039317a44ec416b81d205ae576816b960e05ae24c816b800a05ae011816b86fa05ae574816b960205ae018816b95b205ae045816b8fea05ae410816b80aa05ae28a816b89da05ae1d8816b875e05ae062816b89d205ae032816b95ce05ae57f816b921605ae47f816b929e05ae4b9816b830605ae3a1816b83c205ae2de816b8eae05ae531816b8f5605ae3bf816b834a05ae3c2820081d30014074c02301d30df4074cae901d32c04074c03101d32b64074c08b01d31fd4074c82101d30154074cb0701d308bc074c74d01d32bf4074c44b01d31454074c48901d31b94074c3b101d30ee4074c9d701bb1dfc06ec80d01bb242c04ac757030500c6583803183c600c6002803195d200c6018809595de025628180958fbe02566a380959ed602567bc8095814a0256584809598f2025604580958ba202561a6809580aa025670980959602025628a809586fa025601180958556025624b809584fa0256256809582d602561d780959e12025605380959b320256331809595ea02566ee809595da025668b809582be025633f80959b66025657f80959d2a025600f809581b602561808095871e02564258095811202561aa8095806e0256393809586ae025669e80959b560256683809589fa025638980959a3e02566d380958e5a025669c80958e1202563918095914a025639580959b46025623980958dfa025673080958e52025639a80959122025606e8095802a02564e180958c0202562a180958bca02563c58095904e025639d80958e8e02562488095860e025644c8095881e02560ac809592de025206ec7df01bb0df406ec751070900c67b580319ef200c60f18031814a00c6584803195d200c604580318ba200c602a80319c2600c65838031800a00c628a8031893600c6784803186fa00c61558031892e00c624c8031875e00c66cc803195ea00c66ee803195fe00c674a8031836600c60fa803195da00c668a803184fa00c62e6803181ba00c608e8031806203a635780e880632c04018cae9006308bc018ce690063007c018cc7900630d34018c0db00630224018c35700631444018c031039336ac0e4c72f03931c9c0e4cd3d039335240e4c4fd0393369c0e4c71903931cb40e4c723039321440e4cd070393347c0e4cd39039322940e4cda303931c440e4c72b039311cc0e4ce61039339dc0e4c001039310540e4c27f039336cc0e4c6fd03931ca40e4c891039339740e4c0af03930a2c0e4c003039300540e4c5fb0393218457340e995ea03a631880e981b203a60d480e9812603a607481c883eb00140fac44d03eb081c0fac49103eb063c0fac2ad03eb0e5c0fac76703eb1f7c0fac72503eb0f8c0e940dd800a037657480dd811603760f180dd8556037657a80dd960e037624b80dd9612037613e80dd823a037606e81f59a2a07d6156849081bb2c0406ec00501bb2ba406ec22f01bb39a406ece1301bb022c06ec05501bb078c06ec2ab01bb377406ecb0701bb126c06ecd9901bb007c06ecaf501bb06cc06ec27d01bb352406ec03701bb36ac06ec72f01bb1c9c06ec51501bb)) (q (ReplayFast.packedGroup 6 0x176002805d845e017633c805d95fa0176225805d80ba022e579808b8912022e28a808b8936022e1dc808b8762022e1be808b81ba268a02ecb0700bb2c0402ec00500bb2ba402ec22f00bb2bf402ec44b00bb19e402ec04b00bb0174045c3610117125c045c499011709f4045c2b901172bbc045c7d301a50176583805d80220176580805d845e017657e805d88960176025805d8026017656c805d934601761d885148023012c008cb010023004c008cad900232c1c008cae900230014008c01100bb2bb402ec49700bb126402ec05d01171fd4045c2ab0117069c045caef0117022c04ac37f012b245c04ac90b012b23fc04acafd012b115c04ac91d012b134404ac0d3012b078404ac94f012b1454032408b9602022e009808b95b2022e025808b89d2145202ecb0700bb2ba402ecb0100bb012c02ec01300bb2b6402ec01100bb2bb402ec49900bb2bcc02ec0c50a290046025801196020046009801195b200465748011800a004602e801192160046008808b95e6022e1be808b8046022e002808b8a2a022e372808b80ca022e04a877e80232c04008c05d00230014008cae90023004c008c74d00230154008caf5002308bc008cafd0023012c008c01101172c1c045c26301170df4045c0230117125c045c499011709f4045caef0117034c045c361011710e4045c397011719c40a1405d96020176009805d8096017656c805d89d21452025cb010097004c025cad900972c1c025cae900970014025c30d0097022c025caed0097012c02ec44d00bb017405fcaf3017f1fd405fc0bf01830dfc060c90b018323fc060c36101831344060c4910183147c09240bf95da02fe58380bf889a02fe2a180bf8a1e02fe2488087824e235202ec08b00bb2bb402ecb0700bb012c02ec44d00bb2c0402ec01300bb2ba402ec00500bb0174043c37f010f242c043c8ff010f0d84043c897010f0df4043c497010f143c043c3b7010f12e4043c117010f0304043c069010f1f7c577405d95da0176226805d8a86017605a805d82662352025cb070097022c025caed00970c34025cb010097004c025cad900972ba4025c005009702fc025c7f50097069c025caef0097012c02ec37f00bb245c02ec90b00bb23fc02ec2ab00bb126402ecafd00bb2bd402ec45700bb247402ec4f300bb03c402ec4d100bb078402ec94f0765012e045804b95da012e580804b8026012e56c804b95d2012e002804b817e012e3fa804b834e012e577804b960e012e186804b8c02012e2a1804b86fa012e011804b8556012e24b804b95ea012e279804b89f2012e15e804b810e012e21d804b8326012e0ca804b93ee012e0af804b8296012e0bf804b8efe012e573804b8eaa012e3ca804b91b2012e2e1804b897e012e423804b8f3e012e02e804b95fe012e02580c794361ff205fcb07017f022c05fcaed017f2c0405fc013017f2b6405fcae9017f001405fcaf3017f0df405fc023017f125c05fc50f017f02fc063c37f018f245c063c90b018f23fc063cafd018f115c063c91d018f225c063c3b7018f12e4063c0c1018f2bbc063c7df018f069c063c069018f1c94063c885018f2b9c063c17709c5030657680c1861a030605880c1809e030628680c18182031e27c826e81832b64060caf501831f4c060c7ed0183197406440bf960e02fe24c80bf892e02fe57980bf811602fe57680bf960202fe00980bf95b202fe00280bf817e030657780c18fbe03060d380c1841603062a080c1910a030644180c195ea03060668236817f022c05fcaed017f2ba405fcb01017f001405fc543017f143c05fcb07017f125c05fc37d017f2bcc05fc013017f02c405fc457017f2bf405fc1ef017f040405fc055017f0c1c05fc9fd15e902c64cd80b193ee02c6242898e81172c04045c01301172b64045cb0701172ba4045c005011708bc045cafd0117022c058c0b1017f0df405fc023017f143c05fc0c1017f19e405fc44b017f1dfc05fc489017f060405fc757017f0ee405fcaff017f02fc063c90b018f23fc063c183018f276440640c1800a030657480c1811603061be80c18046030615580c195ea030627980c18a1e030658380c19602030600980c1816203063fa80c1861a030656c80c18182031e1bf80c79216031e08e80c7800a031e33c80c78efe031e3ab80c78306031e26883e881832c04060c22f01832b64060cafd018317ec060cae70183196c05fcae9017f2c0405fc7c1017f1d6c0f140b18fbe02c63a089d081170044045cb0701170014045c08b01632064058c6e50959022e002808b95d2022e13e808b95de022e583808b8932022e24b808b8022022e579808b9602022e117808b95fa022e009808b95b2022e02a808b95ea022e27c808b89f6022e131808b811602c622780b189a602c621c80b1851e02c61cb80b183e202c6338829081172bd4045caf301172c1c045c7310117157c045c28b01170f44045c1f301170a3c045c4b901170d8446e40558fa61e72009c01100272c1c009cb0100270014009cae900272c24009c01300ab0154045c81b011702c4045c0bf01172bb4045c44d01170df4045c02301170aac045c499011701a4045c81301172bd4045c21b01171d64045c269011502fe00880bf80aa02fe40d80bf800a02fe33c82b88163004c058cb0901630014058c4f30163) (q (ReplayFast.packedGroup 6 0x2c04122c109048b2bfc122c331048b2bf4122c567048b1a94122cae7048b2c1c122c151048b2b7c122c1930f250906008824182d60906120824595fe09160848b0084830044120caeb04832ba4120c60104831d04120caed0483150c120c143048305ac120cb0104830904122c93f048b0914129c8e104a70254129c82b04a71bfc15c424595da091656f824580d209165838245889a064a120c011048305ac120c7c304831bfc15c423795d608de2d98a3282871d240a1c2370287050c583423786fa08de3a48237846e0906244824192ce090656f8b00846f2ba411bc9191601089e120822784860fa20c7c18f1915089647c8b08838702040e1c5a90fa106e60e181b983722bba110cb0704432c24110c1df044323f4110c955044314f4110ca55044312dc110ca171081086e6cd821b8046366210cc7e115e104160bd8105886e041210ace75042b39cc10aca191cad083e1d8851484172bac105c63d041724fc0fb42078ede2bd202ecaf500bb062c02ec65d00bb195c02e420180b608062d982018b5608065028aee83ef2bac0fbc28d03ef24e421441f5862602920f8cb0103e322e44ff41ef82b607be04184c883d73c340f5c68103d70b440f5cf4b03d708d44cf41e395de078e57481e38732078e1cb81e382be078e0ad81e38396078e57381e38102078e2b8817e834f15fc38641a582ba18f20cbcb07032f14240cbc33f0ced04361a6810d88560436288810d9a7a043627e810d9b4e0436384810d8e560436239810d9a0e043668f810d9a720436452810d9b46043637e810d8e520436448810d9cba043601b810d9b560436389810d8e5a0436391810d803e0436397810d8e4e0436730810d8e6a0436064810d8002043624e810d91a604364da810c831f184c644417f8f8605fe0bf851a82db14340b6c16d0f8106065748181802206065758181918606062d481818ae2060608781818a360606286816d83f605b20bfc50d02ff1f040bfc48102db084c110416b8fc605ae3ef8153800a2baa0a1c6830911049629582608243241c57a411d8ca22bba08bc213105503c648e8afc810b037c04240e995d603a62d587c281bb113424440d78b52146a064ce610831031e42e80c785862bf2062caf5018b05b4062c54b01ad03063f68828817f004457b40b1841e02c610a8602812b083c04ac2150c01022e423879e80bb1d742eb4055877201564608488809712e4137403594862a62018c57100630144573401180620042009c37d0027008c053401196020046008801395be004e5748013802600d628a80358762054a018cb0100630044018cadf00632ba4018c0130063233c28a40138062004e002801395d2004e58080138022004e5288013802600d65768035809e00d648c803595be00d601a804b86fa012e287804b8f26012e155804b8922012e093804b95ea012e279804b9612012e46a8622806b00c401ac887006b001401acae9006b2c0401ac011006b246401acadf006b291401ac2ab006b2bd401ac4f3006b0ac401acb09006b295c01aca1b153100c6009803195da00c6579803195d200c65808031802200c65288031809e00c648c803195be00c601880358f2600d60c980358242022a018c01300632bb4018caf300630014018cae900632c04018c01100632944018c04f00632464018cadf0063233c018ca450063008c018c793006302c4018caef00631f7c018c1a70063029c018c39500632214018c8830063065c018c1770063125c018c4a30063156c018c0cd0a0d00960a8819e80270014009c013004b2bbc13e4013800a004e13e8013802600965808025800a00965748025845e009657e8025934e0096008802594a200962b8802595ce009603e802593b6009633c802595be009648c80258c02009626c80258f5a00962b2802582c200962fb80258b220096584802593ae00961be8025927a00963bf802583120b02009c00500272ba4009cb0100270044009c91900272b7c009c9cd00270094009c0130063291428440258e9a0096186802595d2009648c802595be00964438025806a00961c980259612009652b8025944a243a009c74d00272ba4009c01100272c04009c00500272464009caf300272914009c49b00271264009c4d700270094009c03100272c24009c05500272bd4009c4fb0027098c009c0cd00272374009c50b002500c6579803189e200c6279803184e200c6066803195ea00c62858030804b2bcc012c74d004b0014012cae9004b2c04012c919004b2b7c012c821004b0094025c5410097220c025caf500970334025c8dd0097141c009c253002719c43bf401195d200465808011800a004658380118026004656c801180960046008805d80ba02565768095889a025604a80bf95e602fe3fa80bf817e03061bf80c19216030647f80c189a203060f080c1929e030628a80c1852a03061d8880c817f004405fc05d017f2bb405fcb01017f004c05fcad9017f012c1124095960e025657480959602025600880958026025656c80958096025602e80958932025624b809595da0256226809581160256485809586c2025625d80958a2a025614a8095876202561ce8095901a02560f5828a81172bb4045c54301170654045c1770117049c1da405d80220176025805d96020176009805d95b20176583805d95d2) (ReplayFast.packedGroup 6 0x4a41c3c197070f0d84574438389360e0e1be838382920e0e576838380460e0e0028383960e0e0e56f838395d60e0e0cb838392322ba21bfc91915d10dde4a088e4802f005c57643719a3e0dc669083719a2e0dc62e6896486df2bac1b7c7e5046d0db6523879e83932c040e4c60103930724241435b8f022bc20f8c9af03e10d663f087ca82a71f640a9c7dd02a50cfe584833f822a0cfe085833f84d20cfe2798630865f057c197c1d5065f1434197c30f15f90b6657482d995e20b6640982d9911e1802137c2d904df2594137c85b04df0d04137c34b04dd09d613a87ca85bf1f0416fc56b0a190a4e0af82938292196211dca0f0a11082611d820984120a4e577829382fe0a4e197849a841308ec104c20905270cbc24d420982fe082611d82098292082624d8209960208265748209960e082648c820980220826104860081432ba4050caed01430524050c7d101430204050c51b01431f0c050c16d0143013c050cb6f014108ee16f823b95e208ee11d829285bf2bc416fc17f05bf2bb413e429395de0a4e574829380220a4e150829385720a4e43e82938d220a4e47f8b0084770b7c11dcb0704772bbc11dcae904772bc411dc98d0477004411dcaeb04771f0411dc60104770ac411dc2a104770ae411dc4970477068411dc1890477057c11dc87d04771fdc11dc7d104771f0c11dc0f504771e6c11dc6b70477234411dc82904770fbc11dc78b047717b411dcaf304770a4c11d42df95d20b7e57882df86760b7e3e082df85620b7e57482df8c020b7e3e082df95de0b7e00882df95d60b7e1be82df872a0b7e15082df85720b7e3c982df8fa20b7e0c482df90fa0b7e07a82df8f860b7e0c982df91a20b7e35d82df85be0fba19dcae904890cbe008832f95d60cbe576832f86fa0cbe0cb832f960e0cbe574832f92322c02196c26303c10c3e027830e85430df4150432995da0ca6027819c8433126c10cc21912f906863af81a084b711ac5784103861a21ca062caf5018b2c24062c4f3018b1014062c25b018b040c0624327892e0a3a191c271064709a4068431f95fe0c7e1d7891a8637079418dc1dd0635034600280d195e6034657a80d18ea6034606882d586fa0b5218dcaff06372c0418dc9d906370a3418dc5bf10190c4e574831396020c4e300831387260c4e0e487ba81a30bb4068c31301a3034418dcaf30637001418dcaf506371d4c18dcb010637003418dcaef00250c4e5768313817e0c4e002831395e60c4e57a83138ea60c4e583831386260c6e36b831b95fa0c6e009831186222bba189caed0627057c189c79b0627013c3e040d195e6034624780d1800a034657680d182be034657a80d18ea603461c980d18d0a034600980d19602034652580d195fe034601680d0842b397410a4311800a0c46574831180220c460af83118f960c46139831196020c46188831380a60c4e3e0830f8d7a0c3a188c45706232bcc188c15f06230d84188c49706230edc188c7af06231aac188c9e5062307a4188c69f06232904188cae706230024335430f91da2bb205ec14301790c2e573830b95da0c2e57e830b809a161215bcaff056f2b9c15bc2b7065d0c16085856085030a04576406f80de2bb2180c37115d102be16b841c80bb076c02e404b80962bb2056c0ad015d06760ce8aec84bf097c3e841cf8936073a0f7c1ef15dd033e0678af685fb188c58340ff81fe2bb217bc66715e104960928af485e31b9400242ed8cf20012172c16b0635009e28880278c3e009a00bc573002f09ec00b42e182be064a16fc21715310b5e1bf8b0085a72c04169c2d309050b56011877e85a7242c106416195de05860b087b285a3160c57442cf96020b3e48a858c8597113c2894233960208ce4ac82328583112c36542bb9b6a0aee6d982bb8fde0b6215acae7056b19ec15ac84312190ace57682b395d20ace0c982b389ca1de2104c7c104130a1c104c7d104132094104c50904130204104c21704110ac602782b1917a2bb2156caf7055b09c43e542ab95be2c02148c7d705231f4c0a9425d88861a720bfc16b02ff00440bfcaeb02ff05fc12ecb0704bb060412ec25d05230df4148c31d05231c94148cae705232c04140ca2d0f3509760b5825d830209765788068830305fc0c0cb07093505fe008817f95d605fe0b5817f828605fe148817f82be05fe574817f86fa05fe3df817f82a205fe573817f8b5205fe461817f82fe06061d881818a2a06060c0825d90520976140825d910a09764548af283030a440c0cae9030305ac0c0c15f03030df40c0c7bf030305440c0cae7030300440c0caeb030316a40c0c17f030315cc0c0cafd030311440c0c04f0303230c0c0c3b10303060412ecadd04b90a46574829180220a46575829186fa0a4614882ab96020aae48c82ab94a20aae02782ab850e0aae28482ab8f360aae18e849a85232b7c5804071961201c61348070850f013c143c44f050f1b140c9427f87062bfa137c35304df0aec137c61b1bb90976248825d8d1a1452120caeb048316cc120cb0104832bac120c9410f85050e0b5814395d2050e008814382860906120825d9602097648b825d95fa0976198825d82122bfa129c82b0a19091648c8b0084831d04120caed04831f04120c04f04830904122caf1048b050c122c011048b2ba4122c16b048b)))) (q (q (ReplayFast.packedGroup 6 0x1965808065921601960028065834201963a980658eae01960ac806586460196584806583060196032851482b300140acc1a102b303ec28a408f8306023e4b6808f908e0db202cc2f100b331e402ccae900b3174402cc34d00b30f1c02cc0d100b3036c02cc08900b30d5c02cc02700b336cc02cc00500b3040c02cc7c100b30ac402cc60100b308cc02ccd1700b32bb402ccf0900b32c0402cc11900b3044c02cc01100b3385402ccf7900b301b402cc7cb00b308ac02ccb0900b3025c02cc27300b32bfc02cce9700b308d402cc92100b32b5402cc3af00b30f0c02cc44d00b3065402cc19300b3057c02cc08f00b30df402cc49700b3126c02cc21b00b3004c02cc06900b30ef402cc2f900b30bdc02cc01f00b31e5402cc79100b31f9402ccddd00b333fc02ccca300b3212c02ccd0700b3259402cc72700b3347c02cc6f900b334fc02cc26d00b313ac02cc34900b336b402ccda700b3368c02cc71300b31c2402cc6fd00b31cb402cc72b00b31ca402cc72300b311cc02cc89100b3398402cc0c900b3085402cc73500b33a3402cc15900b31ccc02cc51500b3277c02cc4f900b3236402cc3d900b30a3c02cc05905833dac160c6f705830b04182c859060b399c18243c785e20f1e57483c78f820f1e15883c784660f1e57683c780220f1e3e583c7845a0f1e226819485e32bcc11fc22b047f2bfc11fc011047f1f2c11fc233047f001411fc263047f2bd411fc3bd047f057c11fc6ef047f19f411fcae7047f298411fcafd047f1b5c178422b802208ae3e5822b846608ae576822b960208ae002822b95d208ae11f822b95e608ae131822b95ea08ae1de822b82be08ae178822b85ae08ae247822b922e08ae57e822b93ca08ae115891c85e3057c178cae905e31f04178c2b10f3508fe008823f80da08fe584823f846608fe57682f083772ba40ddc50d03771f040ddc1890b2d019608180659602019603281bb81f606ee56a81ba84671264119cb0104670014119c22f04672bf4119cae904670044119c3c704672c24119cad50467125c119c3d104671454119c30d04670bb4119c3bd04670b54119c233047f2bd411fc1a1047f121411fc4fb047f08fc1ebc57107af2b9c1ebc65b07af0e8c1ebc3a507af0a7c1ebc4bd06c108fe286823f87ae08fe579823f84c608fe2ac823e87af1e541ebc78b076508ce11983d795e60f5e00283d780220f5e1de83d795ea0f5e131829e84670f1c119cb0904672ba4119c23307af2c041ebc94f07af0f441ebc75b0e850f4658083d1878e0f4658483d195aa0f461d783d180ca0f461198afe878f00441e3c3230f950f1602783c580622bb2197c3c30f950bc658082f191720bc656a82f1800a0bc657482f186260bc647f82f1876a0bc61d482f1865e0bc63ab82d484672c04119c00504672ba4119c01104672554119c3a9046708cc178c2f1078b0a7c1e2c3bd11cd0ea61d48b008207004414b4059959e0166489805980b2040a1e1c3af078718b41e1c24b0a290f063e583c183920f021d4c8b907510ef61de82b887130df41c4caf1071319d41c4c389077b2e1c16a42e9924a0ba63c8850c8493169c124c24905d1055e74a815795fe055e490815795e6055e2e681579b66055e56881579ed6055e37b815782ae0ef63bb83bd801e0ef64ad86688467253c119c955046722e4119cad504672ba4119caf30467076c119c75704671774119c50d04671eac119c6ad04671ac4119c68b04671a5c119c785046728f4119cac104672ae40f0416595fe059645c816595aa0596574816595e605964a08165926605961698165846605960f281658eae05962ee81658e8605963d581658ada05962bc81658d1e059634581658d2e05962c581658c1205962cd81658f0a05960b285d684072bbc101c7850407080c22943b591720ed62f483b58bba0ea64ec82d2868f057c1a3c66d068f19d41a3caef068f20c40e341c18ea6204a0ddc3231611031e06480c78002031e57f80c79d2a031e43d80c782b2031e74680c79122031e39980c78e52031e29280c78dfa031e78780c79b46031e3b280c7914a031e4bb80c79a72031e74480c79a62031e69780c78eea031e73980c78376031e0e080c7818e396a136c4fd04db18341a3406d95ee01b619187ca80d72bbc035caed00d711d4035c46d00d709b4035c76700d701ac03643a5889a0e9622583a595da0e961178afc86a30d4457440d781ae2baa05ec0bd15ed0e6657b839984d21f2a1c3c4fd070f0d1c1c3cd49070f0ccc69c4383848a0a321bfc7c106ff23ec286437781020dde04183778a360dde573837788ba05b2122c92b15e104161d8810587720416122848280e701cc082c427020b2bcc082c823020b2c24082c377020b04141bfc37d06ff126c1bfcb0106ff27845744377960e126a082c00d160102e61bb8aea80e7126c039cb0700e70414039c0b900e701cc57440b9893602e658380b9820a02e656e80b986fa02e658080b981720dfe4e6837f830e2ba205ccb0101732bb405cc49b01732c1c05cc10501732b7405cc37f01731e4c05cc0b90325041658081058046041624d8105894a04161be810582d604161c18105960e041656f8105870e041612a8105820a2bb21c3c399070f2c1c1c3cadf070f00141c3caeb070f2bf41c3c435070f269c1c3c17b070f) (ReplayFast.packedGroup 6 0x41607c8105960e0416002810595da0416574810585da04161d3810580da04165808105802a04161d88105961204160828141828205564858155802605563ab8155830605564068155877212220a0caed028300540a0c0f902832c1c0a0cb0102830ebc0a0caff02830ec40a0c86f0f75041607c8105960e0416002810595da0416574810585da04161d381059602041600a8105875a04161ce810595e60416082814186c205062878141877a050625d814191ce1852082c0f9020b2bb4082cb07020b2c04082c015020b0ebc082caff020b0ec4082c86f0f7503e657680f981f2041605b810595d204162278105802a0416036810596120416082848881f32bb407ccb0101f303e40a0cae9028302dc0a0c015028301b40a0cb09028304140a0c3a5091103e657480f9960203e60c3837c816f016405bcb07016f2ba405bcaed016f2c0405bc919016f13a400a407d8b960922036c06d00fb0c8c03ec01115ed01b6008837a80cf0ebc28a406182c21bb200ac011002b0a5c00ac22b002b2c1c00ac2ed002b001400ac3bd002b2bd400acb01002b08bc00acafd002b019c00ac01500c30b5c030c37300c317ec030cae700c302dc030c4fb0a29005603380158022005605f8015845600565838015846600561768015800a00565748015877a00566ee801595ea00563e5801584c6005610d801580fa0056577801586fa00560118015863a0056651801595e600562e6801598f2005616a80158eae00567bc80159ed600560368015812e005637b8015893200565808015845e0056734801595fa00561d280159a8e005628280159c2a00563e5801584c600566d9801581b6005639c8015885600565798015804e005628b80159b56005638980158e5a005639180159a0e00562e88015811200561b880159a7e005613680159b4e005638480158e56005623980158192005600f801590960056393801590a20056580801580da005658480159242005678480159e96005628a80158b920056244801588f6005627d8015849600561dc801595fe005674a80159a5e00561e080159a72005647f80159216005645280158306005614680159b46005625e801590f6005637e80159d1a005639480158e6600564488015842a005600a80619d1201864bb80618eca018678780618d020186786806186d6018645d80619d0a018638e80619cde01861a980619cae01861a58061858e01861a080618516018605b806180c217d2033c01100cf3854033c0bf00cf08ac033cb0700cf08cc033c2ed00cf0014033cae900cf0ef4033cddd00cf2bd4033c7cb00cf098c033cdb300cf086c033c07d00cf2bbc033c37d00cf008c033c31d00cf328c033c0db00cf1ce4033c42b00cf2bcc033c02700cf1734033cd0700cf31e4033c5d100cf0224033c37100cf34fc033c26d00cf369c033c70900cf1cac033c47300cf2c04033c22f00cf39a4033c01f00cf212c033c72700cf351c033c51700cf36ac033c71300cf1cb4033c72300cf2144033c2d500cf1d5c033c26500cf09cc033c06d00cf025c033cb0900cf0e94033c12700cf125c033cafd00cf3c24033c11900cf044c033cf4b00cf3de4033c15500cf1414033c4d100cf1454033c5c900cf1224033c49100cf11ec033c24f00cf092c033c3b900cf02a4033c12900cf2bfc033ce9500cf03e4033cd2f00cf0f04033c08100cf34e4033c8ff00cf242c033c8a500cf2764033c18300cf368c033c4bd00cf20e4033c6fd00cf12ac033c72900cf27e4033c89100cf087c033c01500cf210c033c15700cf2b9c033cd1500cf0134033c067028105560088155817e05561158155960e0556119815585da0556002815595d205561de815595ea05563e5815584c60556579815585aa05563ab815580da05565808155961205561d28155845e055657e815585ae05562fd815595ce055648d8155878205561dc848880fb0bb403ec00500fb01f40aac3bd15e901f6580807d802201f6115807d960e01f605f807d846601f6202807d961201f628a807d861a01f624b807d85da01f6002807d853e01f6139807d84c601f6117807d874a01f6574807d95e601f657e807d891201f6248807d92f601f61dc807d95fe01f616a807d8eae01f61e0807d85ae01f6485807d89a201f6072807d830601f641c807d941601f6255807d941a01f603e815595ce055644f81558ae2055642181558a1a055617d81558aae05562f0815582aa08fe2d08b0c80fb01f4431423595e608d600282358eae004a115c515045708ac11acaf5046b13cc11acb09046b001411ac2ed046b123c11acae9046b158c11acb01046b2b4411ac74f046b0b5411ac601046b1d6c11ac189046b231411ac065046b24f44d1422b800a08ae17683bc82b3098c0acc0110f9503c616b80f1922e03c2081c4f902070ebc28a40659602019656a8065875201960eb88c480b30164032c23f15e5016602c806585ae0196119806595da0196247806595d201965808065922e019657e8065923a01964858065802201960028065820601963a980658eae019657a806580ca0566186815989e60566584815995aa05660c18159897a0dea032c06502072ba4081cb0102070164081c91702072bf4081c23302072bb4081c005020708fc081c01302070c4416a406580b20196081806595d2)) (q (ReplayFast.packedGroup 6 0x1624780058a86001603680059612001600280678ac6019e17083bc808f02fc023c011008f0014023cae9008f011c033cafd00cf02dc033c01300cf1b5c033c60100cf15ec033c54300cf2c04033c18900cf15fc033c7cb00cf019c043cb07010f03b4043c059010f1134043c153010f03ec043caf5010f2bfc043c103010f2354248406786fa019e5808067816e019e03680679612019e00280678ac6019e5688067893e019e2c680678326019e1d1806782be019e4aa8067877a019e4ec806795ea019e57f806784c6019e033808795e6021e27c808785fa021e46a808780b202d2023cae9008f021c023c2d7008f02dc023c451008f0014023c011008f123c023cb07008f0164023c37b008f125c023c013008f0a5c023c505008f0264023c1a1008f0464023cb01008f03b4023c153008f2bd4023c265008f036c023c50f008f039c023c0b5008f0964023c129008f0f54023c877008f06f4023c28f008f011c048c091033d036e04380db8022036e05b80db891e036e58380db8dae036e73480db9c2a036e16b80db8436036e00f80db9602036e07680db82a6036e6ee80db86f6036e57a80db84c6036e6d980db9096036e39380db95e6036e00280db8fca036e65180db81b6041639c810588560416013810598f204162e881058112041616e810586e2041669f81058692041613681059b5a041638981058e5a0416391810590a204166d381058e120416395810588e6041602c8105820a047e57f811f84e6047e485811f91fe047e228811f8a0a047e1db811f83c2047e43d811f96f6047e74a811f9e96047e24b811f9ef2047e036811f812e047e7b5811f8dee047e584811f802a047e093811f9a2e047e47a811f8e2e047e4b2811f89d6047e6d1811f8dfa047e394811f9122047e1a7811f8eee047e7a0811f92d2047e46a811f859a047e027811f88022b9a043c06d010f2c24043c005010f047c043c087028305040aacaff02ab0c7c0aaca4502ab04140aacae702ab2b3c0aac67d02ab0bf40aac3bd02ab2bcc0aac15915e9050608f8141800a050605b814188a2050603681419612050602981418c0205060a081559602055624181558762055649e8155802a05561e78155832605560c4815582be0b520a0c0b7028311440a0c3b902832c040a0c8b90911021e05b808788a2021e0298086823f02dc08fc451023f2c1c08fc053010d03ee58380fb960203ee00280fb8c0203ee03680fb961203ee07680fb802603ee07d811f82a6047e0c4811f87822bd2043c059010f02dc043c06d010f2c24043c295010f02d4043c483010f0ec4043c015010d041603c80b681f7016407dc295016d03b600280ed804603b61be80ed960e03b607680b681f3098c46e40ed8e4a03b63df80ed80d203b657380ed8cda0a02063c517018f1934063cdab018f1c4c063c84b018f1cb4063c727018f1c8c063c4fd018f2144063cda7018f1c24063c8a7018d034e16b80d38bf2047a05bc0b701a72bd4069caed01a70bb4069c005077902de05b80d380da034e58480d395da034e00a80d39602034e5cf80d3875e034e57f80d38762034e06980ed85ae03b624180ed884603b605b80ed80da03b658480ed960203b656a80ed95a203b658380ed95fa03b622580ed87721222069c0d301db01b4076c0b701db2c24076caed01db2c04076cad101db2b64076cb0701db0e94076c22f01db1414076cafd01db39a4076c29701db0014076cae901db008c076caed01db0df4076c31d01db328c076c0b701db01b4076cb0901db0054076cb0101db2b64076caf701db2b54076c2ed01db0ef4076cddd01db004c076c1a101db2b44076cb0701db125c076c2b901db143c076c21b01db0eb4076c39d01db11f4076cc7901db036c076ce1501db3d2c076c92101db0ebc076caff01db3c24076c3b101db3454076c09701db3de4076c11301db0464076c0ed01f303bc07cc0e701f303ec07cc25901f3099407cc26301f30f5407cc48901f3124407cc1bd01f32bcc07ccdb301f308d407cc3b901f30cac07cc12901f300f407cc5cd01f3072407cc0eb01f30e5c07cc28f01f30b0c07cc90b01f3351c07cc09d01f3024407cc29b01f3055c07cc3250ca9034e57680d3816e034e00a80d39602034e03680d39612034e56c80d395a2034e58380d395aa034e1d780d395fe034e1d880d390de034e14b80d38906034e07780d385ae034e1d280d38a0a034e24880d38252034e24b870e816f02fc05bcaed016f02dc069c01501a70ec4069c2ed01a72c04069cae901a70044069c0f901a72c1c069c0d3020b0a5c082c7cb020b03bc082c2d1020b0e94082cafd020b04140a0c9a3028309cc0a0cb0102830ebc0a0c005028323fc0a0c90b02830d840a0c023028325f40a0c3bd02830edc0a0c48902831c1c0a0c70502832bd40a0c3b902830c6c19641059602041658381058b6204160e38105934e041609a8105812204164d18105892e041644e836081a72bb4069cb0101a703e4069cb0701a702dc069c01501a70ebc069caff01a70eb4069c3b101a70bb4069c00501a72ba4069c01101a701b4069cb0901a70e9c069c10501a72bbc069c33901a70a7c069c9a301a714dc069c80d01a709cc069c50f01a7125c069c3bd01a7242c069c36101a7253c069c3b701a7034c0f04105816e) (q (ReplayFast.packedGroup 6 0x113c060c23b0183046c060cb010183133c060c0c10f9903461d880d1861a145202cc37d00b302dc02cc0a900b3207402cc09100b3113c02cc0d100b3016406dcafd01b7110406dc00501b7024406dc0a901b702dc06dcaf101b7207406dc37d01b7113c06dc06b01b7034406dc05901b72bf406dc43501b7050c0f140d195e2126a05bc37d016f02a405bc81d016f024405bc44f016f02dc068c43f01a31104068c05915f902de00880b7815202de0a180b7816e034622980d195ce034612d802281830204060cafd01832d5437640b7815202de40e80b7812202de22780b7816e030621980c1960e030619d8508816f001405bc011016f01ac05bc023016f02a405bc81d016f024405bc44f016f0e5c05bcaf5016f030405bc87d016f0d1c05bcaff016f02fc05bc245016f00cc05bc93b016f02dc11d40c180d6030601187be817f001405fc7c3017f21f43df40a981522c0205bc091016f112c05bca0915f902a603580a9815202de04880b7905202de00680b7874a2c1a054c815015309cc054c06b015308241514091800a024600880919602024604880a9960e02a656f80a980d602a605480b7891202de1dc80b7892202de05b80bf934602fe16780bf8f8602fe40680bf921202fe57e80bf810202fe4bd80bf95fe02fe02d80bf8b5602fe57380bf82b602fe2fb80bf961202fe0c180bf898a02fe0cc845a816f004405bc0a9016f2c0405bc091016f2c1c05bcadf016f250405bc37d016f2bfc05bc25504ad02d657480b59232043a054c09101532c04054c37d0153079c57440918022024604880a9816e02a61be80a9893602a612d80a995ce02a605a80a9892202a628280a9825202a603580a9817e02a60548afe817f001405fc011017f2c0405fc941017f18dc05fc081017f03f405fc5b3017f051405fc135039502d605a80bf961202fe03580bf960202fe3a680bf8ef602fe04880bf816e02fe28280bf909e02fe25780bf81322bd205bcb01016f01ac05bc49b016d02d603580b5960202d604880b5816a02fe24d80bf8a0a02de57880b7872a02de13e80b7839e02de3e880b789fe2b9a05acb01016b1d3405ac06b016b1dec05ac7f5016b2bcc05acae1016b030405acaf5016b12e404cc01101330df404cc49b0133125c04cc21901330b9407140919602024616b809181220266087809995ce0266035809995be0266583809989360266578809989fe026620b897c81230264048c091016b02d405bcb07016f0b5c05bc9cd016f14241be40b5802202d603580b58e9a02d641480b584e602d657980b585ae02d658080b5816a02de49f80b786fa02de24c80b7893602de26a82d8816b001405ac011016b01ac05ac74d016b20a405ac2d7016b07c405acaff016b2c0405ac273016b163c05ac7bb016b202c05ac8af016b2bf405ac8c7016b068c05acae9016b043c05ac7c1016b0de405ac373016b1f0c05aca4f016b2b9c05ac56d016b18f405ac15d016b148405acb0d016b0e6c05ac7e9016b1fe405ac28b016b2bd405ac1f302410266008809985ae02662448099877202664ff809981522bfa048c09101332bfc04cc0050133026405ac2d7016b01ac05ac0a9016b0a0c05ac7f3016b1fc405ac887016b083c05ac8af016b2ba405ac7c1016b1f0c05ac1a50d4102a658080a992f602a61178afc813301ac04cc81d0133205404ccb0101331dec04cc97b013308bc57e40918122026600280998022026616b809980d60266580809983e2026656c809992820266248809996120266503809995ce02662fb809980b610c2048c09101330ce458040918022024616b89fe810f0b8c248406b852201ae0358af480db07a4036c2b315f901ae008806b8fc201ae0398af080cf2bb4033c30700cf0654033c43b0ecd016658380598a12016648f8ae8808f0e645844015800a3282008caeb000b0014008cb070023004400ac059017d004605f8011960200460088015800a00565838015808e005605b801581ba0056226801589220056054801580ce005614b801586f60056089801582320056574801580da005624b8015802a01ae093806b8a2a01ae1ec806b80d6021e02780878a46021e1b087c080cf0014033cb0700cf02fc033c05900cd01b605b806d800a01b6583806d80b201b6023806d852a01b6226806d80da021e58480878762021e07780878906021e13c836080cf0014033cb0700cf011c033c0b700cf0374033c3b900cf1134033c06d00cf2c24033c067010f0ec4043cb01010f2b64043c297010f03bc043cae9010f120c043c27901e1019e0028067960e019e023806795de019e05b8067889a019e2488067802a019e0938067892e019e28a8067898e019e0bd8067809e019e09e806781ca019e16b87c0800b2c04002c00500cf0344033c04700cf019c043caff010f0044197406780ce021e4588087922a021e03680879612021e5688087800a021e579831280cf01b4033cb0900cf2b44033c00500cf2bcc033cafd00cf019c043c8b9010f2ba4043c9190625019e05b806788a2019e24480678772019e03680679612019e5688067800a019e5798067891e0c4a002c00500cf0ebc033caff00cf2c04033c3b100cf02dc033c06d00cf2c24033cae900cf2464033c02d0905001605b8005802a0016008800595ee00160ac800595ea) (ReplayFast.packedGroup 6 0x19c02dc14b00b70df402dc05b00db01b403ecaff00fb034c03ec7c300fb1f94229405b80b2016e3e5805b84c6016e579805b8732016e584805b80ce016e24d805b86fa016e21d805b80da016e57f805b80b601f61db807d94ae0392036c01100db2bc4036c41100db1f9405f405b800a016e008805b80b2016e3e5805b8296016e1cc805b9612016e033805b8876016e08a805b8216016e139805b95fe016e036805b81ca016e097805b833e016e027805b809a016e2a1805b95d2016e286805b95fa016e488805b81ce016e02d863e80db0044036c00500db2bfc036c49b00db2bc4036c05900db1f2c036c26300db2bcc036c11100db052c036c39900db2c24036c06700db0df4036c43b00db0454036c10b00db09cc036c4df00db135c036c07f00db01b403ec19f00fb038c03ec0bf00fb0e2c03ec31d00fb175403ec87700fb290403ec63f00fb080c03ec7a900fb2b3c03ec9cd00fb1da403ec07d01fb039c07ec28501fb021407eca270a99039628280e585ae0392069c01101a70204069c5b303a1019e008806780b2019e3e5806784c6019e139806781a6019e03380fd927e2c02069c01101a724e458040678732019e584806795e6019e57480678b7a019e21d80678222019e08580679492019e2868067809e019e06980678d66019e2ea806681cf0164073c39901cf0f4c073c0e7010f090c04340f3800a03ce0da80f38f8601ce0398af4810b0c34042c0f3010903ee2a1819e81e70ec428a408586fa021607d80858f3e021604280f381e603f657380fd8aa61f02079c08501e7126c079caf101e703cc07ec0fd01ff1c5415c40fd810a03f604084f481e70044079c37d01e703ec079c49b01e72bc4079c7e501e71f6c079c41101e72bd4079caff01e719cc079cafd01e72ba4079c0fd0f8102160028085802202161be808581f6021624d808595e2021624b808583b202160eb808583b60216186808580b202160da80858f86021631f808595ea02163f2808587320216584808595d202163e08085810a03ce57380f3882203ce57f80f381fa03ce0798afc81fb104407ecaff01fb052c07ec04f01fb016407ec39901fb2c2407ec49701fb075c07ec1db01fb115c07ec19f01fb1e941d4408580220216027808595ea02163cf808595e20216157808588ba021641a80858aaa02160ff808595fa02163bf808588ae02161548085834202162418085916a02161dc808585de021606580858262021207dcb0101f7242c57440ef82be03be0a480ef95e203be07680ef827a03be0a680ef87a603be04380ef848603be2de8ae881db1e5416a40e780b2039e3e580e784c6039e57980e78b7a2ba2072cb0101cb00b424140879072021e1d9808681bb01643e540c1889a118a05ec6431601028645280a1868a02866a480a18666216a034c0a100d301a405ec919160101a603480bd960e02f6578849a814301ac050c0bd0143082405040bd80d602f620480bd817a030606080dd8f82037635f80dd86fa1422060c06901832bc424d40a180d2028603580a1817a028605080c189c22bba035c16b00d701ac57740bd95da02f605b80bd82fe2bba05bc06b016f2bb405bc069016f2bc405bc0bd016f2c1c05bc0c1016f247c05bcafd016f039405bc0dd016d039657680e595e203960a480e588a2064a060c37d01832bb4060c06901832bc4060c149018302f4060c50901830a1c3e040bd80d202f6578849a8133001404cc81301331efc04cc87d0d21024622e8091809e024607f8ae680d30044034c0690123024404cc0bd01331f8404cc20909c1024600880918122026603480998fc20266577809980b2026620480998572026635b87c081230044048c091013301a404cc7e10133030404cc0e501332bbc04cc05901331cdc04cc95301330b5c04cc09901cf112c073cafd01cf240c073c01101cf0014073caef01cf1f84073c2a101cf0ae4073c87d0d21026624880998a0a026642780998252026604c8af481cb01a413e40c192322c02048cb0701231a24048c011012301a4048c19706f901a600880698fc201a6576806982fe01a6577806986fa01a6232806980d202463cd8091809e02462a1809181b6024604087d080d30044034c7e100d32bb4034c17f00d32bbc034c37d00d31194034cb0700d31a24034c7c100d30a1c284405980b201a6048806995d201a648c8b0080b3004402cc05900d30244034c0a100d30304034caed00d301ac034cb0700d307a4034cae700d301a4072c2b901cb070c072c30f01b503061be80c180d6030607280c195fa030604880c18142030624d80c18572030605f80c190fa03060fd80c181820752072cafd01cb0244072cb0701cb247c57440e38402004206ec01101bb2bb406ec14901bb070c06ecae701bb1b4c06ecb0701bb246458040db800a036e28680db8426036e41580db83f61f0a060c005022d028600280a180b2028657680a195e2028604880a180d602860bf80a0816f001405bc04f016f2ba405bc913016f241412940a9843a0d6a048c06b01230164048caed01230df4048c46501230244054c1930153013c3e0409195da02465748091889e02462268091835a2c0202cc0b700b32bc402cc49b00b3001402cc06b00b30164048caf501230df4048c0a901231d34048c81d0123050c048c0910183))))) (q (q (q (ReplayFast.packedGroup 6 0x266305801081231874008408f8c520042043c61900210216308801080ff001428d407d800a18ea036c0050f850196002863e80b70fd400840538022014e02d805380a6019622680658922019614a806580ca01b6036807d95fe01f603e807f80fe02164a08b0080ff001403fc0e300ff1f0c03fc49700cd01f6002807d802201f657f807d81c601f602c807d82be01f63b3807d83fe01f61ea807d826601f61ae807d824e01f631f807d836a01f6059807d81ee01f60d082d480db1134036c49100db2ba4036c47b00db2c04036cafd00db245c036c57500db01b403ec14d00fb04f403ec76700fb030403ec13300fb2c2403ec48300fb0ec428a406d889a01b62a1819280cb2bc424d4053800a014e03e805380a60196262806586fa0196032806d80fe01b60a7806d893601b60368af080ff004403fc05300ff019403fcb7300ff2ba403fcafd00ff01fc042c15f010b052c23f407f800a01fe029807f80ca01fe02c807f80fa01fe262807f95fa01fe03f80858f9602160428087809e1e6a042c011010b0014042c93b010b2dcc042cae9010b09cc042c2df010b2bcc042c271010b098c042caf5010b00cc042c35d010b0c34043407f95d201fe2bf816c80cb0014032c07d00cb014c032c0e30f85014e029806595e2126a029c00500a70044029caff00a701f4029c05300cb2ba4032c05b00cb0164032c7cb00cb09cc032c37d00cb126c032c07f00cb0ec4032c51500cb2c04032c93900cb24fc032c065010b0214047cae7011f070c047c45d011f05b428d4085802202161d880858a2a021624b8085893602161be808580fa021602d8085810602160e98085872e021657a80858dd602160428af2810f021c047c0b1011f14ec30140878162021e10883b2810b0014042cae9010b0ddc042c2b9010b1f44042c1d3010b21f4042c66d010b04e4042c51b010b02440b6407f893601fe1be807f817e01f6008807d80a601f6574807d80b601f602c807d8f9601f624d807d95e201f63ed807d8fca01f657a807d873201f6131807d961201f6579807d86fa01f624b807d80ce01f615e807d82be01f6242807d8efe01f61d8807d8eae0b4a029c05300fb2bc424d406d857201b6187816c80a70044029cae900a7016c029c05900a71f2c029c27300a72c04029c02d00a71134029c8c100a72e6c029caff00a72bf4029c06d00a71f6c029c7e500a72bd4029c41100a70e64029c26300a72b9c029cb0900a72bcc029c07d00a70e4c029c3bb00a71f04029c05300ff180403fca4900ff117403fc8b500ff06fc03fc08500ff24fc03fc76700ff03b403fc80b00ff002403fc3c900ff023c2a6407d800a01f6574807d80b201f63e5807d84c601f6579807d873201f6584807d889a01f602d807d84e601f616b807d92f201f6485807d91fe01f6268807d892e01f60f0807d872e01f6113807d91be072a036cb0100db2e6c036c8c700db2ba4036c05900db1f2c036c06d00fb01f403fc26300ff2bcc03fc07f010f23fc043c37d010f126c04c407f802201fe002807f95d201fe584807f960201fe02c807f8f9601fe139807f877601fe300807f938601fe524807f8bca01fe042807f927e01fe3e1807f8c7a01fe43e807f82ba01fe076898480fb2c0403ecb9b00fb230403ecafd00fb2bd403ec2b900fb001403ec01100fb2ba403ec05900fb1f2c03ec15f00fb21f403ec30f00fb1f0c03ec51b00fb0ec403ec93f00fb25e403ec51500fb195c03ec60300fb0c341f5406d80b201b63e5806d873201b6138806d95ea01b6579806d8ea60a82033c01100cf1f6c033c7e512e101960088065861a01965788065960201960af80658ece0196277806589f20196584806595ea019656a80658fb6019629380658db612da02dc43b00b7016402dc7cb00b70df402dc49b00b72bc402dc05b00cb2b9c032c06d00cb2bd4032c39900cb098c032c06700cb2c24032caf300cb01f4032c12f00cb04c4032c12d00cb1244032cae900cb01fc032c77300cb150c032c39300cb2bf4032c1bf00cb1dfc032cb0100cb0b4c032c065010f2b54043c3b9010f2bfc043c239010f2534177407f95d201fe1b08b0080fb004403ec05900fb016c03ecae700fb126c03ecaf100fb01b403ecaf500fb019c03ec7cb00fb098c03ecaf300fb01f403fc39900ff2c2403fc43b00ff045403fc10b00ff09cc03fcae900ff22d403fc50d00ff1f0403fc0d500ff179403fc5e100ff0b5c03fc4d100ff01fc043c087015f0204057c593015f167c057cb01015f242c057c361015f09e4057c20d015f17f40574087800a021e0af808780b2021e3e5808784e6021e31f80878aae021e0fe80ee80ff004403fc00500ff2b9c03fc1c300ff066c03fc63f00ff19d403fc23d00ff07f403fc5bd00ff0f4c043407d802201f6002807d8fca1ef2036c01100db126c036caf100db016c036cae700db0df4036c7db00db1194036c01100db126c036caf100db1f6c036c11100db042c036c06d00fb05dc03ecaf300fb1d4c150406d893601b621d806d8712066a02dc49b00b72bc402dc43b00b7044402dc10b00b7052c02dc05b00db2bd4036c06d00fb2bcc03ec17700fb12e403ec19f00fb013403ecae900fb2bf403ec4e501f501b6008806d8fb601b63a982a080b7001402dc01100b7126c02dcaf100b7) (ReplayFast.packedGroup 6 0x50c03bc74500ef0d2c03bce1500ef029403bc36300ef11cc03bc891000d0136584804d9ef2013638a804d8cda01366a3804d83e601366cd804d90aa013670a804d858a0136448804d8dd20136003804d95b60292004cafd00130a9c004c33100131294004c40f00130124004c6cd001300bc004c3a10013030c004c009009b064406540498e8a269a020c7c706f900fe040803f81fa00fe0d38afe804b2bf4012cae9004b02d4012cae7004b2464012c181004b1144012c04d004b1f2c012c025007f09cc01fc699007f08b401fc167007f180401fcafd007f013401fc451007f054401fc5dd007f065401fc1a5007f03bc01fcaff007f058401fc331007f0a9c01fc16b007f020401fc51d007f032c01fc39b018500f6574803d960200f648c835080771d4c01dc37d0f0d00be364802f936e069a007c00f005f2c24017c02f0077295c01dcae90077006c01dc37d0077126c01dc3db160100be00d802f960e126a00dc17306f9003e007801b81ea22ca007c37d001f05cc007c00f0037126c583400f86fa003e0b9800f8936003e574800f81ea003e70a800f8272003e39c800f82ee003e013800f8216003e683800f8ba2003e63c800f8112003e0de800f9a7e003e1a4800f870e003e6d6800f8306003e68b800f8142003e6d4800f8e32003e6d9800f8e12003e1b3800f8e46003e576800f86fa003e0b9800f8202003e6ed800f8e56003e239800f8192003e011800f9b36003e6d1800f8dfa003e394800f9122003e10a800f9d1e003e326800f86d2003e393800f9cc2003e39a800f8002003e024800f807e003e01e800f8076003e252800f801e006e0a4801b82a2006e09f801b95de006e573801b825a006e06b801b8762006e0b6801b80ee006e027801b82d2117a007cf79001f3da4007cae9001f03d4007caed001f0df4007cd17001f1744007cc79001f042c007ce15001f0124007c03f001f00f4007c03b001f0104007c01b001f113c007c451001f2bf4007ce67001f247c007c793001f1dcc007c3e1001f2b9c007c00f005f010c017c307005f00bc083c169020f3934083c1b9020f395c083c119020f39bc083c34b020f3a2c083c353020f2c04083cf09020f0dd4083c789020f2b6c083c107014904062508af68037066c00dc01b032503d603580f583e603d607a810195fa0406580810195d204062ba8101922e04065768101830a040608081c182fe070657381c189fe1f420bec4f30719042e67f810b99fa042e2e6810b82fa2bb207ac1ff01eb2bfc07ac20101eb03a407acae901eb01a407ac1f301eb003458040e9960e03a607a80e981d2042e225850481d32ba4074c06901d30634074c06b01d30df4074c81301d3042c074c1f301d30b5c074c7c101d32c04074c0e701d32b64074c0e903832c240e0cae70383125c0e0c1c103872bd40e1c4f3038707c40e1c28903c507060f981c180b207060e181c180d607063da81c1904e070635b81e881eb2c1c07acae901eb135407acb0701eb01a407ac1c301eb057c07ac37d01eb125c07ac0f503832c240e0cad9160103d658380f5831a03d60ea80f580d603d64c080f5896603d657980f5838203d657a80f5880a03d607a862484073bf4101cefb04070f2c101cb01040724845844201831a2bc20ffc20103ff11ec0ffcb0703ff07fc101c1f304070034580420183fe08065708b0083ff01a457441fd8106097a0c6c49b031b2c1c0c6c2ab031b01a45744123889e048e0c689fa8137026c09141fb92ae2bca050c6f9014107e63ae819483ef2bc40fbc67d0f7d07ce58081f383ee07ce56f81f3960e07ce03581f395de07ce57081f383e607e60e88aec83ef01a457441f382fe2bba0d8c6f315d103de57a80f7836203de27c80f683e3050c0f8caef03e301ac05f41a9836206a60d481f1909207c624881f18a0a07c6094832683c718c40f1cb0903c707e415041e180d22ba20edc06915d107560bf81d581ca2bb20e8c22f03a304240e8c51915f9061e68a818795da061e37e81878576061a0e7c2170c01072e0ef81cb83ba072e52f81cb92520892047c08f054904c62778130802b2c0400acae9002b246400ac0fb1491004600a801184de00420e4c2930021070e10c8010837f0d6400841bd802a0dc2002c00506dd05960b2801081af001406b40b9800a02e20dac2210021063e0c78010835b0ad400841a5800a08da0d1c0050481067e471801081d300140744197800a082a02ec05d002104860908010832b00140fb410d8022043600a810c8313081c0084187802a088a067c0cf0021060e00a896482f7005416e4177802a10aa0b9c6eb002105ae0b98010821300140844033800a00ca07bc0f7002103d607a801082c300143e14159800a1f0a0abc1ff0021055632c8010829f1c2c00840e1800a03820a6c0050f9905160028428828300140da413d800a18ba09cc61b002104d6309801082670cdc008413191e60042097c8e9002104b600288c2823f0c84008411b91e2004208cc0150685045e18e8010822b195c00840df81be0042089c4b70021042e00284c4820b130c0084103928a004207fc0050c7903f62d9801081f70eec00840ef927e0042076c9390021039e4a0801081cb0c7400840e38b56004206ac5a90021034e18c801081832dc400840b18fb60042057c7e50021)) (q (ReplayFast.packedGroup 6 0x47c03ecae700fb056c03ec07f00fb09cc03ec07d01270ec4049c0e7012703bc049c0d101271454049caff01270454049c2510127020c049c7c901271b7c0e9407d801a01f602a807d823e01f6573807d80fe01f6139807d80fa024e08d809393121ba203ec15b00fb054c03ec07d01271574049c6fb012710f4049c1ed0127091c3e7405580aa024e0c68af680ab030c02ac15300ab01fc02ac0550127113c049c00d012723f4049c0c301270df4049c0930a110156006805591fa015602a80d782122bfa02ac1df00ab25ec02ac49100ab2bf402ac48900ab015406bc13301af053c06bcb0901af14a428a40c382a6030e58080c3801a030e09f80c395ee030e06180d780fe035e13980d782b2035e0b480d7823e035e0eb80d795d2035e09680d781ae04661d8811986fa046624d8119823204c60f38131870204c6227813181a204c628a813195e604c609885da8233075c08cc2730233003408cc11902d703440e54169960205a6006816995ce05a6061816982b605a60a681698dd20566580815992322ba20a6c9cd029b272c0a6c29d029b29345764147817e051e122814781de16d2061c0c3028f0df407240c395da030e09f80c395ee030e02980c39602030e03f80c382a6030e061814784e6051e138814786fa051e5788147801a051e1ad8147817e051e0da814781de07e209fcb01027f003409fc06915d104de5768137809e04de1948137832604de09b813f88a204fe18a83028217054c085411f82a6047e06a814c82330df408cc49b102d042e07e80328203244c1c140f580b203d613887ca819f09c4067c0590f95021e04380cf819e03d657b80f580d22ba2071c0b10289033e58080cf8216033e07680cf820e0402043c10b010f2c04043c0ed010f021c067caf7019f041c067c0e315e9021e04380cf95de033e58080cf801a033e58380cf81da033e24d80cf80d6033e1be80f4810f2c04043c0cf010f021c08cc0ed0181033e08f80cf95ee033e0a180cf8232033e58380cf819e2c0208fcaf5023f016408fc2630f95014613d805180a22bf208ccaf50233041c08cc10b023302bc08ccaf702332c0408cc0ed023307cc08cc49b02330df405f409f9d1e027e399809f9d16027e4bb809f8eca027e787809f9d0a027e04f81199176046604b811986d604660f586f68217042c08cc1f302332bdc08cc119023f2bd408fc2630f95030607f80c18182019208cc10b02332bbc08cc15302332c0408cc1d90233079408cc1dd0329042e578810b82160466580811995d204665838119801a04660c6811995ee046648c81198f9604661388119961203ea085caf1093502e605c8ae6820f0164083c2630f95040657a80e383b2038e0ee80e38162051206ec06b01bb02c406ecaf701bb2bd406ec26301b90126040804981c6012207acaef01eb056407ac87d0f7d032e24d8b0681872bcc061c17306f902d64c88afc80ff1f2c03fc15300ff063403fc07f016b0df43df407f8f9601fe0c6807f95e201fe0a9807f828601fe0f9807f81ba01fe413807f8e2a01fe0a9807f80fe02d63da80128127014c049caed0127054c049c1d11601016602c81f280ef09741834073850e0f82026c0b100e501263d68ae680831cd4020c8510083286472f403f8b2a2ba201ecaf1007b1efc01ec5f1007b03fc01eca43007b066445f403b961200ee134817c806300c401dcb0100772ba401dc9190077273401dc9d500772bf401dc9d70077113c2444031960200c607380318c922bfa017c4f3005f024c20740278d8a1f02012cad903b5002e2e681fa80132c04004cae900132464004c7c100132ba4004cb0100132464004c00900172c24005cad10dd10026004800b95d2002e580800b8212002e57f800b807a002e57e800b816a002e573800b8d0a002e48c800b8c02002e2ee800b832a002e077800b82c2002e040800b84fe002e1cd800b832e002e018800b8af2002e012800b894a002e0058027881e009e0208027804e00be1af802f823e00be56d88ae80170024005cae900172c04005c03d001702d4005c68500172464005c60100171774005c195001703bc005c1610015009e57e8027854e009e1988027894a009e48c8027881e009e02080278092009e2258027805e009e06580c280172c04005c10900172bfc005cafd00172b9c005c081001709fc005c39b00170a9c005c331001700c4005c9190017051c005c03f0017030c005c0cb0017112c005c7c706f90026574800996020026084800995fe002601e800995fa002605a800995ce002634280099232002630080098bba00260ca800981de00260b080098102002613f8009873600261578009854e002619880098062002663c80098ba200261a6800982ee0026013800982720026044800982f600260de80099a7e00261a48009870e00266d680098c9a00262e680098306002601280099a2a002605080099b52002638c800986d2002673480098666002652e800994ae00263d380098f46002658480099b660026384800986ce00260058009801200ee0a3803b803200ee01f803b8ca600ee08c803b818600ee6d2803b858e00ee065803b8dfa00ee426803b86ca00ee164803b807601362258f6880772c2401dcd1500772c0401dc91900773c2401dcf790077013401dc03b00ef1b3403bcd9b00ef) (q (ReplayFast.packedGroup 6 0x172012c1f3004b2c04012c02500972c1c025cadf009702dc574402596020096576802583e60096035802588ca0096012804b9612012e24d804b889a012e0bf804b8096015e09e8af280970084025cae9009707cc025c0b7009701ac025caed0097064c025c04f0097150c025c2d70097036c025c5050097225c025c49700970204025cb090097012c02bc1cd00af2b5c1ea404d86ce1c8a01ec0e715fd00d6077879e80532424014c0ef005328fc045402189360086010802995de00a6580802986fa0142010cb010043015c010cad100430784010caf70043014c010caed00430084014c3b10053039c014c0ed00532bfc014c37d0053135c014c49b0053125c014caf100531454014c30d00531924014c0350053020c014cae700531a4c014c675005302c4014c04d00532bd4014c1a1005313e4014c03d00532454014c96b0053258c014cafd005309ac014c75700532694014c559005100f6580803d95a200f60f0803d95ee00f6029803d95da00f6324803d86fa00f654c803d94ae018201acb01006b015c01acad1006b078401acaf7006b014c01acaed006b008401ac49b006b2bc401ac035007b039c01ecaff007b00f4039c34700c32bcc030c49b00c32bc4030c49900c3135c030c37d00c30134030c97d00c30ef4030c1a100c30414030c0f915e900f648c8ae8806b015c01acb01006b2b4401ac1e1006b2bdc01ac053006b008401ac4dd006b126c01ac035007b2bb401ec0e7007b2bfc01ec37d007b295c01ec9c5007b0cc457e403595da00d65788035960200d61d8803581ce00d657f803586fa00d6076803595a200d628e8035891200d64e68035806a00f6579803d94ae00f6039803d938a00f64b1803d95fa00f63ab803d8dba00f6370877e806b2bb401acb01006b00d401ecae7007b0a9c01ec57515f900d6576803595e200d63498035816200d60838af480432c04010c05700432b44010c1e100432bdc010c05300432bb4010c07d0043008401acaf1093500861be802196020086010803592322ba2010cae7004300f4010cb010043015c010cad100430784010caf70043014c010caed004300d4010caf30043202c010c95d00430084030c10715e900863dd802187720086405802195ce008657f802181060086580802180420186058806182820186030808581fe0216238808582ba0216042809381262bf201ec035007b2bcc01ec087007b2c0401ec057007b2b4401ec1e1007b2bdc01ec053007b2bb401ec86f007b120c01ec963007b00f404ac199012b037407f403d812a00f6040803d81fa00f6024803c812b0374036403d81ca00f60b1877e806b2c0401ac035007b24645744035806a00f6580803d80ae00f6568803d83c200f657b803d80a600f6580803d80fa2bb201acb01006b015c01acad1006b078401acaf7006b1eec01ac86f006b2bfc01ac095006b03ec01ac3b9006b295c01ac053006b2bb401acae7006b020c01ac099006b00f401ac9cd006b00d4524403d960200f6568803d8f7600f61dc803d80c200f61a3803d815e00f204cc37d0133056c04cca990133113c04cc14d09110256578849a812705d4049caf301270204049cae7012716dc049c52101272ba4049c74f012716e4049c39b01270eac049c56d01270b6c049c0cd01270254049c5f30c01015e02b809395e2126a02bc49b00af028c02bcb0900af024c02bc3b100af0df402bc51500af13cc02bcaf500af02c402b40938146024e04d809395de024e5808093801a024e0f0809395ee024e029809395da024e58480938156024e036809381fe024e0ae80938186024e08d809380ae024e04c80938ea6024e40580938f76024e53780938126033e06780d7838a035e0ba81ae8187026c061caef01872c04061c00d01870784061cb0901870e6457a40ab813602ae57780ab960202ae00680ab83c202ae58480ab816202ae4118af48147026c051caef01472c04051c00d01470784051caf701472c24051caf3014709c43e5404d8efe0136026878681372c2404dc09b01470ec4051c0a30157126c055ca4501571454055c4f30157015457a40a389362bc204dc49b01372bc404dc0af01372c0404dcae90137246404dc0c10137058404dc60101370144049ca7f0127290c047407d95d201f648c810e80a32bc4028c0af00a307dc028c0e500a31efc028cae700a3057c028c79b00a31b54028c0510f8101ee0218af480e72b3c5114059810e2bca021caf1008702c4021405782de2bc202ac02100ab07cc02acaf700ab05cc02ac0f515e5010e48281008043006c580401d80e61f0200dc1530037003400dc01d0037008400dc0590037010c00dcaed0037014c00dc01b00ab2bcc02ac08700ab22cc02acb0900ab051c1be401b803a006a021c15300870074021c9f506f9008657b802182860e1200ec01d0043063457b401d80aa0076006801d823e0076573801d82b60076061801d80fa0076209801d95fa007648a801d95da007603f801d80b2007614b801d80f60076139801d812600764d1801d88860076085801d95fe0076041801d83a60076051801d81ae00761dc801d891a00764d6801d8136007600e80218356008621e8021860e008602b80218086008601080ab81562c2a06bc00d0f75024e0ad809380fe024e0a9809280fb054c03ec05500fb) (ReplayFast.packedGroup 6 0x2bd400dc4f30a29005e0078017814e0df2009c00f00272bc4009c013002f03f400bcaff002f003c00bcaf1002f02bc00bc015002f004400bcaed002f009400bc051002f2c1c00bcae9002f2bdc00bc76d002f068400bc0d3002f015400bcaf5002f13cc00bc107002f101400bc501002f2bcc00bc3b1002f1a1400bc0ff002f2c0400bc091002f0b9c00bc19f002f246400bc035002f02a400bc601002f2b6c00bc795002f01e400bc7c7002f219457e4015802200560128015801e0056459801595e600560aa801587322bd2008c02500230144008c00f00232bc4008cb0700232ba4008caf700232c24008c011002b0df400ac7bf002b02c400acaf5002b041c00acaf3002b295c00ac3db16010046584801182be004600a801195e60046012801195ee0046576801180a20046007801180220df200acb09002b014400ac00f002b2bc400acb07002b005c00aca43002b2c0400acad10029005e584801780a2005e583801794ae005e574801787b62c02008cb0700232ba4008c08700230074008c10700f5003e580800f95da003e028800f960e003e012800f95ee003e007801195e6004604380118f960046213801191660046139801195ea0046584801195a2004600b801187620046077801186fa004625280118a2a00460688011894e00460118011844a00460ef801195d2004648c801180520046008801b87fa006e114801b80de006e0ce801b8652006e102801b93da048a008caed00230094008caf70023003c008caf300230144008cb070023109c008caf50023005c008c0ef002322cc008cb0900232b44008c7cb002309cc008c0870023039c008caff00230344008c2250023077c008c02900233854008cddb002336d4008cd17002305e4008c355002304e4008c739002305dc008cd070023347c008cd3f00230e1c008c21b0023369c008c70900231cac008c473002300fc008cc7900230224008c18300230284008cda300231bf4008c72900232244008c21500232ba4008c91900230d24008cdad00231c4c008c72d00231c8c008c0c90023129c008c3b100231454008ce9700233de4008c64d00231cbc008c72700230104008c92100233da4008c01b0023054c008c3330023047c008cd4700231974008c18b00232b9c008c60300231dc4008c4130023013c008c329002304dc008c011005b399c016c193005b0bfc016c487005b1c74016c0e1005b3c2404f4029829200a60a8802995de00a608f8ae6802f2bb400bc01700532bbc014c1490053071c014c08101e5005e1be8017801e005e5798017804a005e213801795ea005e0a98017802e00a6573802995da00a60128029801e00a6579802980a200a6583802982a200a6209802995fa00a648a8029916600a600e8b08802f0354036400f804a003e007801780a2005e1cc80178f96005e5848017960e005e568801795ee005e1cf801783620df2007caf5001f0144007cb07001f005c007c00f00532b9c014c685023d003e574800f80a2003e583800f802e003e576800f801e00a648c802982a200a6209802995fa00a6014802d81de00b60768a4880532bd4014cae90053054c014c91900531a14014c145005328fc014c8330069005e0288017960e005e57480179232005e007801795da005e57780178292005e0068017849a005e00b802995ce00a60f78029882600a657f802995fa00a60738029805a00a60248942802f2ba400bc919002f04bc00bc0f3002f00a400bc0ed1491003e57a800f95da003e028800f960e003e007801795d2005e48c80178ee6005e34280178f82005e57e8017823e005e228811c801f2bb4007c051001f2c1c007cae7001f0544007c413001f2bf4007c915001f003c00bcb09002f2c1c00bcad1002f0bd400bc2870f81003e57a800f95ce003e028800f960e003e576800f801e005e00d80179306005e175801795fe005e040801781ce03ca007c051001f2c1c007cae9001f31e4007caed001f2bd4007cae7001f0544007c413001f2bf4007c915001f2bbc007cd47001f054c007c00f002f014c00bc7c1002f2bb400bc151002f104c00bcafd002f005c02bc04f00ed014e57a80538666014e2e8805380a2014e5838053804a014e57b80538f96014e1398053855a014e0b380538216014e57f80539d2e014e573805380a2014e583805395da014e0a880538826014e57e8053922a014e784805380a6015e4e5805795b6015e1be850880a70094029ce1500a7376c029caf700a72bd4029c2ad00a736cc029cd1700a704e4029c73900a705dc029c51100a70224029c17b00a706f4029cd3f00a70e1c029cd3900a72294029cda900a71c24029c72b00a711cc029ccff00a7060c029c85b00a70d04029cda500a71bf4029c72900a72244029c21500a73974029c34900a736b4029c71300a71cb4029c72300a70324029c64d00a71cbc029c72700a70104029c7cb00a709dc029c27500a73de4029c05100a73da4029cb0700a7015c029c35300a7014c02ec53900bb295c02ecad100bb124402ec37d0595015e68b80578112015e0c1805790b6015e1a080578696086a029c0a500a71c74029c8d300a707d4029cefb00a724b4029c53500a70cd4246405186fa01465768051804a014657b805180a6014657780519602014624d8050804b00941be404b83be)))) (q (q (ReplayFast.packedGroup 6 0x160028009801201ca044cb01011322e404940539232014e0068088808705cc021c0590085000600080538196014e001805395da014e08b837c802b0df400ac005002b021400ac3b7002900ee35a803b8eee014a00ac03b0029022e08380148013002400a4017802e031a009c013073101fe19f801480e301c400a407b8312005200ec01d014901de00b889080e7004c1df40698842005202ec01302ad015e139801480a7007437b405184d2005201fc2670029009e13880148043004c3e5401186fa045a000c01100030004010cb010043009c1be401180020046001801180622bb2000c01d00030054000c0170003000c000caed00032c04000c0e700033c24000c01100032bcc000c5cd000336cc000cd1500030034000cad100032b6c000cd4700032c24000cf7900030294000c2690003086c000c05700032bc4000c4a700031294000c07f00032ba4000cc7900033774000c5d100030004010c9d50043271c010c08b00430434010cefb00433bf4010c20300430f34010c0210181000600a800196020006568800196120006134800180fe000602b800195e20006252800186fa00065ce8001810a0006000803f876e00fe19f80ea80030074000c0150003005c000c00300032bb4000c011000336cc000c21b00033454000caf300031734000c355000331e4000cae900031744000c0510003341c000cd1f000334fc000c26d0003369c000c70900033774000c02d00032c04000c00d0003351c000cd3900032294000cda300031bf4000c72900032244000ce5d0003145c000c64d000336ac000c7130003014c000c03f00030104000c0c90003000402ecad100bb2c2402ec26900bb015c02ecaf100bb129402ec4a700bb0df402ec4f300bb3de402ecadb00bb029402ecb9d00bb039c02ecf0900bb021402ec3b700bb0c0402ec0d900bb02b402ec0df0181015e011805680430054010cb09004313cc010c269004301c409040118026109a002c37d000b0214002cba50dd1000e00980038042000e001800580e600161cc800596120016002801181220046008805d8912017616b805d87720176241805d87621452002c013000b0084002c7cb000b092c002c0050121015e0078057822e0df2002c003000b003c002caef000b0044002c5d3000b0b5c002c14b000b043c5734003800a000e0098003802a000e580800395d2000e485800391fe000e00180578042015e065805795e2015e02b805d876e01763e5805d87320176139805d9612017656a805d812a01760f2805d8462017650f82d2800b0054002c003000b0084002c069000b2bf4002c077000b2ba4002c37d000b032c002caf1000b01ec002c7c1000b1804002c543000b0e4c002c00500bb02bc02ec1bf00bb09a402ecb0900bb0174047caff011f1044047cae7011f043c00740058bd2001609d800595e20016580800582c2001607f80058f7e00162a8800582e2001635e8005861600164fb80058b0e00165778005857e0016002808f8cfe023e15b808f8f3e023e047809987a602665cd881080f7005403dc01300f72bcc03dc2630f95000e1d880038a2a000e00a80039602000e076800395d2000e0108003861a000e279800389f6000e584800395aa000e04c80038c0e000e02b800392d6000e1be800380de000e0658003800601ee25e807b95e201ee145807b837e01ee03d809b8cc62bca04cc01501332c0404cc0ed013303bc04cca490133041c5794069960201a6034809981de02660768099802a0266009809995d2026648b809994920266579809984c61f2a034c01300d32c04034c8c100d32ba4034c91700d3120c034c3991611004600a8011802600460108011820e0046579801181960046578801180da004603980118a0a004657780118912004603480118922004613c80118fee0046094801182be00463b38011839200460088099824e02661848156812b005404ac2730659024e580809395aa024e089809385a6024e07686068123003c023c37d008f032c08b40278112009e48c8ae88043003c010c01300430054010cb0100430244010c0470043009c010c02101270e7c3e540919602024648c8ae8808f004c023cad1008d022e1c7808b83662bba010c021104902260108508810b00843e3408180420fda03dc4bb160d01e62578b0680ef115c5834073889a2c1a037c499160d01b624b8b0680d72d5c583406983522c1a032c165160101860fe8aee80bb0ed45804057923203c202ac01700ab1cbc3934053802e014e38d872680a30d340bb404f853205da026c73902ed00fe00b804c806b005c4d9402d802e229a014c3c515d10096007802593aa02d200ecf69003b00847b5401b82be006e33a801b8cda24ba00bc0131c29005657b8013802600560c6801595e20056580801595be00565708015960e00560128015845e00561d2801595fa00564bd801581d22bfa009c06915d1004657a801195de00460888011890a004638780118762004616a80118166004604080118342004607b8064801f0094007c00f00232bc4008c01100270054009c15f0027004c00bc8b3002f2bcc00bc017003702c400dc39915e9005e577801786fa04f2009c01500270044009c0510027003c009caf100272c1c009c0af0027004c00bc06d002f0ec400bc01700371db400dc0550037) (q (ReplayFast.packedGroup 5 0x6003800196020006006800195de00060008011804a2bfa007c007001f0014007caf5001f000c007caed001f29c40184007801e001e6cd8007803e001e58080079232001e78480078012001e002800795ea001e00180079a2a001e6ee80078022001e006800795a2001e57780079a8e001e58480079ef2001e000800780a2001e2798007880a001e00e800795fe001e1be8007802a001e0598007894a001e1cd8007810a001e0388007818a001e1db80078a02001e03f80078722001e03480078c62001e0318007811a001e01c800781d6001e23b800788f2001e017800799fa001e04e8007806e001e1aa80079b56001e69e800780aa001e27e80079b4e001e38c8007806a001e02080078036001e57380078032001e02780079a0e001e68f80079a72001e45280079b46001e3888007805a001e63c80078602001e0c3800795fa001e394800780ee001e003802180be008605d802180ea0086022802a8037001400dcaf50037000c00dc07d15d9004658080119232004600486e8801f2c04007c919001f0024007c005001f2bd4007c003001f2bb4007c9cd001f2b6c3744009800a002657a800980060026576800980220026577800986fa0026004800f95fa003e580800f9232003e029800f801a003e227800f939a003e324800f8912003e57f800f81ce275a004c00500132bd4004c00300132bb4004c91f062d001600780058012001657780048013006c004c0cb0011006e1be801b95e2006e0b9801b8712006e08b801b8162006e579801b95ce006e409801b8f7e006e043801b82be006e34d801b90fa006e57f801b817e006e019801b8206006e1bf801b8d76006e00d8021808600860e780848037008400dc01b004f009c01ecaf300e5006e577801b9612006e01e801b8042006e02b801b86fa006e065801b8096006e578801b8162006e047801b95fa006e024801b8112006e57f801b801e006e578801b80361efa047c021011f015c047caef011f00f4047c073011f2bcc047c087011f012c047ca09001d00f61be803d807a023e065808f8762023e578808f8282023e058808f90fa023e3be80fe80932c04024c895009325ec024c48900932bfc024c3b90093039c024c48300930504024c90b009323fc024c049011f038c578407386fa01ce065817280970df4025c0cb009705cc025caf100972bcc025c0b10097022c025403d861a1452004c37d00132c04004c91900130034004c05300131e4c004c9cd00131924004c03d134500161be8005800a002608b800e800b054c002c0cb000b0014004c0250013068c57f400581960016580800592320016007800582a6) (ReplayFast.packedGroup 4 0x1bc005c21b00172254005c48900170cf4005cf0900173d2c005cd49001706cc005ce6900173454005cddd00170e5c005c0670017114c005c15f00170174005cae7001706b4005c2d5001704d4005c18f001715c4005c10f0017002c008c1a100230664008c26100230494008c04d00230bec008c3550023341c008c07b0023181c008c0bd002300fc008cb090023025c008c1b7002334f4008cd1f002336cc008c0170075003e578800f8002032a006c007001b2bf4006c001001b0014006caf5001b000c006caed001b2c04006c00d001f15c4007c10f001f23fc007c00f00230024008caf10195002657680098cea0022007c89512f50036006800f800a003e57a800f800e003e000800f95ce003e57e800f854e003e44a800f8662003e24a800f80c2003e09582f2801b2c04006c005001b2bd4006c007001b2bf4006c001001b000c006caed001b0b5c006c06b001b1f04006c10f001b00a4006cae7001b020c006c2a7001b0034007cb09001f0cc4007c05b001f2bf4007c2a7001f2114007c495001f0bbc007c12b00c100360098af480130b54004c2e9001301640dd40079602001e002800795ea001e001800795da001e48b80078afe1f02000c0090003008c000cb0100032464000c00f00030004003c08106f90006002800195ea))) (q (ReplayFast.packedGroup 3 0x1fa004c00900172b9c005c00100170014005caf5001701b4005c39708a500260038009801e0026002800995ea0026001800995da00262b88009821e002647f8008800f0034003caff000f0014003caf5000f001c005cafd00170004005c9a700172254005cb0100170ce4005c06d00170044005c3970017002c009c4530171004657f801196020046073801180020046003801195fa004644a8011800a004657a80118252004603f801186c2120a005c00d00172bfc005c0010017001c005cafd00172c04005c0e700170014005caf50017000c005caed0017003c005c37d0017032c005c0bf00173de4005c06d0017) (q (ReplayFast.packedGroup 1 0xc004c04715d9001e5808007800e00260078009801a00260008009800a002657a80098006002657680098012002e045800b80ca002e584800b80f2) (ReplayFast.packedGroup 0 0x57480018006000657780008007001c000c00100070014001caf50007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000010010000120221001000000001101000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000010010000120221001000000001101000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000010010000120221001000000001101000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 48, 56, 60, 96, 108, 113, 117, 125, 128, 148, 160, 184, 252] 0x1000000000000000010000010010000120221001000000001101000001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

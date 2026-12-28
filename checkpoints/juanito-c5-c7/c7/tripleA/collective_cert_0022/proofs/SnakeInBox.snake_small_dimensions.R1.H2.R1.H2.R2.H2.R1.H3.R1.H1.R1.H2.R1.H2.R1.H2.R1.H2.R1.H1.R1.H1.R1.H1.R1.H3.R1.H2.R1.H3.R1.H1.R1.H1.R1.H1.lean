import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12589a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13f8ce)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x107607262)) (leaf 0x1de3446788f)) (.fork (leaf 0x19226444887) (leaf 0x1fa3ec3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf05d93b0)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x165ec4298)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11ee36270)) (leaf 0x1fa3746685d)) (.fork (leaf 0x1762744d893) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x128820)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14c69128a)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1358ba)) (leaf 0x1be35c69897)) (.fork (leaf 0x13a25449885) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x104131) (leaf 0xfadee25c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x15587a)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13c8c8)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xdedb636a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1428d4)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10c611420)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a2744888d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf5de4258)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x173ee02a0)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x125643274)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744681d) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xea5cd252)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x10716d) (leaf 0x1576a7290)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x117e2826c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13225c4a889) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x2bb)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1306594b0)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a29451885) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 26 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 47 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xdcdb224a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13ae6e280)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10a60d264)) (leaf 0x1e234466851)) (.fork (leaf 0x13623c4688b) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf35df258)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x16ced229c)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12263d272)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xe75c738c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14785e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x114e2226a)) (leaf 0x1c236464899)) (.fork (leaf 0x13225c49817) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfcdf225c)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x1578fe)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12de54278)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1822844c821) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x12781e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x146685286)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1348b8)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1a224447889) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x153876)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x128e4a276)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xed5d3254)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15e6b5294)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x131832)) (leaf 0x1b633c6584b)) (.fork (leaf 0x11621441803) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x13365f4bc)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xdbdb024a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13866927e)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x108e0a412)) (leaf 0x1e2384688cf)) (.fork (leaf 0x19226448889) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1696cb29a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x139842)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe5dc4386)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x105169) (leaf 0x1468dc)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x113e2026a)) (leaf 0x1f23646b899)) (.fork (leaf 0x13225442815) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfbdf025c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x104a07) (leaf 0x15687c)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12ce52278)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744c821) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 12 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 52 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 15 3 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x143856)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10d613424)) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf75e725a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x152874)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x13b846)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10116f) (leaf 0x15aeae55a)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1378be)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1b22644b889) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1025fd260)) (leaf 0x1d633c668cb)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13165b4b4)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ca2a452885) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 48 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x12681c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x133836)) (leaf 0x1e238468891)) (.fork (leaf 0x1962ac4788b) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf45e13c0)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1706d929e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a8c4)) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1298a2)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1546a128e)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13683c)) (leaf 0x1f236464859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x105133) (leaf 0xfe5f525e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x2b3)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12f65727a)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xe2dbe24e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14968b288)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a626c4b893) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf95eb3d4)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x154878)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x129e4c276)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12b826)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x161ebc296)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x11d633270)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x105603404)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x14e23c44887) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 43 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdb5af24a)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13766727e)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x108609264)) (leaf 0x1e2344678cd)) (.fork (leaf 0x19226444885) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14d8ea)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11fe38270)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1762744d88b) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe55c3250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14d69328a)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x11361f26a)) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfb5ef25c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x102a03) (leaf 0x184f022aa)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x12c651278)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1822844e899) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 12 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xdfdb824c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14267d284)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ce12422)) (leaf 0x1aa34c49853)) (.fork (leaf 0x19a27446885) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12d8aa)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x176ee62a2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x126645274)) (leaf 0x1ea394718c5)) (.fork (leaf 0x13a2544681d) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x157ea8290)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x118e2a26c)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1422644b889) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1015fb260)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x2bf)) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x130e5a4b2)) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 47 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdd5b324a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13be70280)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10ae0e264)) (leaf 0x1e234464891)) (.fork (leaf 0x19623c4688b) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xf3de03be)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14f8ee)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12363f272)) (leaf 0x1c236468861)) (.fork (leaf 0x1422744d88d) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe7dc838e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15369f28e)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11562326a)) (leaf 0x1f23846c859)) (.fork (leaf 0x16e2644b887) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12f8ae)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x158880)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13d84a)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xe1dbc24e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1448d8)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10fe18268)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a625c4a893) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf8dea25a)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x17def42a6)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x12964b276)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e27c4d88f) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xee5d5254)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14b866)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11c63126e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3105209411822042804) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x133e604be)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 14 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 58 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 34 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x1408d0)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x109e0c264)) (leaf 0x1e2384688cd)) (.fork (leaf 0x15226444809) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf25dd3b8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14e8ec)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12163b272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe6dc6250)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x15069928c)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x11462126a)) (leaf 0x1b235464899)) (.fork (leaf 0x13225c49887) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfc5f125c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x188f0a612)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12d653278)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1822844e821) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe0dba24c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x145683286)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10de14426)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x17a6ed2a4)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x128649276)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xecdd2254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22844c889) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1035ff260)) (leaf 0x1d63346588b)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13e8cc)) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a29442825) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xde5b524c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10be10266)) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x19a2b44688b) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf4de23c2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x150870)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x124e42274)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ba2744d88d) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe95cb252)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x10216d) (leaf 0x1488e0)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x116e2626c)) (leaf 0x1f23644c859)) (.fork (leaf 0x1ae2644b817) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xff5f725e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x2b7)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12fe584ae)) (leaf 0x1da394668ad)) (.fork (leaf 0x1c62cc558a3) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 13 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 26 2 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe3dc024e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14585a)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x12e8ac)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1816fb2a8)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a64d498)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e899) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xefdd8256)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14c8e8)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11de34466)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x106605262)) (leaf 0x1a233c6588f)) (.fork (leaf 0x18e25c47887) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x134e624c2)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x16e2a453827) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xdadae24a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x136e6627e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1328b4)) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444885) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf0dda256)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14d86a)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11f637270)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13a26c4981b) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1288a0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14ce9228a)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x112e1e26a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13a2644a885) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x106131) (leaf 0xfadee3da)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1558fa)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x12be50278)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744c891) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 12 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 2 (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdf5b724c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x141e7c284)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ce12266)) (leaf 0x1b635469853)) (.fork (leaf 0x15a27446885) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12d82a)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x151872)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x125e44274)) (leaf 0x1d638c51863)) (.fork (leaf 0x1ba2744a88d) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xeadce252)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1576a754c)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11862926c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1b22644b895) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1308b0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x2bd)) (leaf 0xf21d41c835))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x130e5a27a)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2a452885) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 47 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(start h 6 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0xdcdb2362)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13b66f280)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x10a60d418)) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x105177) (leaf 0x14f86e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122e3e272)) (leaf 0x1c237468861)) (.fork (leaf 0x1422744d895) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe7dc8250)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1478de)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x114e22442)) (leaf 0x1f23846c899)) (.fork (leaf 0x16e27c4c897) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x12f82e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x18c7112ae)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12de544a6)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1c629c528a3) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12789e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x144858)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10f617268)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x340580a012223044010) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf85e93d0)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1538f6)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x128e4a492)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xeddd4254)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15eeb6294)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x11be3026e)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1318b2)) (leaf 0x1da3446688d)) (.fork (leaf 0x14a23444885) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x133e6027c)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x15229c51827) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 49 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xdbdb035e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x140850)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x10960b264)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1922a44c889) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf1ddc3b6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14e86c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120e3a272)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1762744d81b) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe65c5250)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14fe9828c)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x113e2043e)) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a885) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfbdf03de)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x10817b) (leaf 0x188f0a2ac)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12ce524a2)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c23045089d) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 45 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1438d6)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10de14266)) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1528f4)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0xec5d1254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15b6af55c)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x119e2c26e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x102dfe260)) (leaf 0x19e3346584b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13e84c)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b452885) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 48 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12689c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1338b6)) (leaf 0x1e238468851)) (.fork (leaf 0x15a2744688b) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xf4de2258)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1706d95b0)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x124641274)) (leaf 0x1d639471863)) (.fork (leaf 0x1ba2744d895) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe8dca252)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x1546a1540)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11662526c)) (leaf 0x1b23244c859)) (.fork (leaf 0x16e2644b817) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x108133) (leaf 0xfedf625e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x2b5)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12fe5827a)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62cc538a3) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 54 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 46 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe35bf24e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x149e8c288)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x11161b268)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12e82c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1548f8)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x129e4c496)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12b8a6)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1626bd296)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11de34270)) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2744d893) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x14e25c47887) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x134e6227c)) (leaf 0x1101ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 50 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdb5af35c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x137e6827e)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x108e0a264)) (leaf 0x1e2344678c9)) (.fork (leaf 0x15226448889) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x168eca29a)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11fe3846e)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b62744d88b) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe5dc4250)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x14685c)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11361f43c)) (leaf 0x1b235c64899)) (.fork (leaf 0x13a2644a815) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfb5ef3dc)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x10317b) (leaf 0x1857032aa)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12c6514a0)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e899) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 12 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 52 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdfdb836e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xd219431845) (leaf 0x142e7e284)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10d613266)) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b446885) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf6de625a)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1776e72a2)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x126e46274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ba2744681d) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x12a824)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x157ea854e)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22844c897) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x63e)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13165b27a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2a452825) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 47 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(finish h)⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdd5b3364)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13be704de)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10ae0e41a)) (leaf 0x1e234464851)) (.fork (leaf 0x15626c4788b) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xf45e1258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x10c177) (leaf 0x16fed829e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13a844)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ba2844e89b) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x129822)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x153ea028e)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x115623444)) (leaf 0x1f236464899)) (.fork (leaf 0x1ae2644b887) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x101133) (leaf 0xfddf425e)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x18ff182b0)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13d8ca)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 54 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 46 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xe25bd24e)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x148e8a288)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x110619268)) (leaf 0x1ea35469895)) (.fork (leaf 0x1a626c4a893) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf8dea3d2)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x17e6f52a6)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12964b494)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4b88f) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xeedd63aa)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x1388c0)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x3605009912c25044018) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x12e23c44887) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13466127c)) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 58 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xdc5b1360)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13a66d280)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x109e0c416)) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12c828)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x16c6d129c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121e3c272)) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d81b) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe75c7250)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x150e9a28c)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x114621440)) (leaf 0x1f23646a899)) (.fork (leaf 0x16e2644b893) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfc5f13e0)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x15787e)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12d6534a4)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c230450899) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x145e84286)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10e615428)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x17aeee2a4)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x128649490)) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14a8e4)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x103e00260)) (leaf 0x19a32c4584b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xc21742884d))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x13365f27c)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 57 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xdedb624c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x142854)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10c611266)) (leaf 0x1101d1)) (.fork (leaf 0x13a24446885) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xf55e3258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1736df2a0)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x124e42482)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2844e88d) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe9dcc252)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x10316d) (leaf 0x156ea6290)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11762726c)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1422644b895) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xffdf825e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x2b9)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13065927a)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(start h 4 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe45c124e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1458da)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x13583a)) (leaf 0x1b235c69897)) (.fork (leaf 0x13a2644a893) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x102131) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x181efc2a8)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c848)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f899) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xf05d9256)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1656c3298)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e635270)) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4988b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x106e06262)) (leaf 0x1a233c6388f)) (.fork (leaf 0x15226444887) (leaf 0xf21d434865))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13f84e)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1ce2a453827) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1462fcc5f0d260d1c3484c5f80a21a3c1a4869098bb1f9c3f887f89897312c62287ba9897312c57687aa9897311c625879a988f316c623878898b71e043c18c5798ae1a4c196869498af00cc34783290d2931566288c5510c9314642b8c2510b1315662a8c53189e214c42187f118a21fec3f487eb0fb61f343e2835f0d2131466248c55188e312c5768c4f188a214c3f88855107a3164414881118a21e243cd8c570f561eec3e74c599086210440c86dd1035315e6238c4b15da311442188411022204c3ff88010ff21f9c62887890f361eac3dd87cb0f861f1403683930d25314640087ff108621043c0878300de0e543494c559892315441f4c49906230744194c5598aa313c629882d105e206440d8c490f9a1fac5758811189b1ffc36d880095d71fc43fd4c49903620643e186d90f89314e6278c530fa5313e6278c450f79313e6278aed0f59313e6258c4f0f3931566238c549897311c625878a988f311c60c8776988f311c60b8c430ec21d8c3ac875b0e961cdc39886bf0e65315662a8c4b189e314c6228aed102e1fc43fd881510021ffc3c5879d0f5a1ef43e987eb0f9a1f3c3e187c50f761eac3cd87890f021e0c03883990d25314e6298c450f7d314e6298aed0f5d314e6278c530f3d313e6258c4f0f1d312e6258c190ef1312e6238c4b0ecd311e60b8c470e99305e3a28c170e8d315662a87f10ff9315662a8c4f18a631145768c19188e1fb43f787d90fb631243bc878f0f3e1ebc3df87d10fa61f143de87ad0f3a1e2c3bb8aeb0e9a1d843ad83610d212bae3a28aeb0e8d31266258c470eca1d9c3ad874d16f21d1a62acc55188a2bb46298c4f1832312c6238c430faa1f5c3e187bf0f5e1e7c3c6878f0f021de43b287670eb21d3c00887310e6d313e60c8c4f0ef530663b78c190ee131566228c550f8131163d98c230f6931565768c550f612bb63d18c1b0f4931566298c550f41314e6298c4f0f221e4c3c0877b0ede2bb43b84c5598aa314c3ca4c5598aa31143bf4c5598aa31243b64c5598aa31343ab4c5598aa31443a14c5595ca2b8c3974c53988a313c3be4c45989231143b54c49989a31243aa4c4d98a231343a04c5195c62b843964c4f988a312c3b44c45989231143a94c49989a312439f4c4d95c22b7c3954c4b988a311c3a84c459892311439e4c4995be2b743944c47988a310c39d4c4595ba2b6c3934c4395b62b643924c3f987e2a9a620caa5187f1a9c5514c339866265261ecc33132530ee6198990987330cc4c74c379866263261ac98b18671a7c4c44c3180121bf40054c2f80121bec0054c2d80121be40054c2b800a1bdc0034c29800a1bd40034c27800a1bcc0034c2580121b7c0054c23800a1b5c0034c2180021b4c0014c1f80021b440014c1d80021b3c0014c1b80021b340014c1980021b240014c1780021b1c0014c158d521a8435c4c138d4e1a7c35b4c118d421aa435a4c0f8d3e1a9c3594c0d8b82002a605c5bf001530262de800a980f16ec0054c058b72002a601c5b7001530062d9800a97ff16c40054bfd8b5e002a5fdc5ad00152fe62d4800a97ef169c0054bf58b4a002a5f9c00b0b4600225f8c00b0b4200225f7c00b0b3e00225f6c00b0b3a00225f5c00b0b3600225f4c00b0b3200225f3c565000d2f962b1800697c715840034be18abe001a5efc543000d2f762a0800697b714fc0034bd98a7a001a5ebc53b000d2f5629b800697a714d40034bd18a66001a5e7c531000d2f362978006979714b40034bc9800e14ac0024bc7800e14a40024bc5800e149c0024bc3800e14940024bc1800e148c0024bbf800e14840024bbd8a06000a5ddc50100052ee627f8002976f13f40014bb5887e000a5d9c43d00052ec621d8002975f10e40014bad886e000a5d5c43500052ea61ee800a974f0f6c0054ba587b2002a5d1c3d700152e861ea800a973f0f4c0054b9d8772000a5cdc3b700052e661da8002972f0cf40034b958676001a5c9c339000d2e4619b8006971f0cd40034b8d8662000a5c5c32f00052e2618c8002970f0c5c0014b85862a000a5c1c31300052e06188800296ff0bf40014b7d85f6000a5bdc2f900052de617b800296ef094c0044b7584a200225b9c24f00112dc6126800896df092c0044b6d848200225b5c23f00112da611e800896cf08ec0044b65847200225b1c23700112d8611a800896bf08cc0044b5d845e00225adc22d00112d66115800896af08a40044b55844e00225a9c22500112d461118008969f0024110800a969b002410f800a969707640024b4983ae00125a3c1d500092d160e98004968707440024b41839e001259fc1cd00092cf60e58004967706d40024b398366001259bc1b100092cd60d78004966706b40024b3183520012597c1a700092cb60d28004965700140d18006965300140d08006964f00140cf8006964b00140ce8006964706540004b218172000258fc0b700012c7605a80009637028c0044b198142002258bc09f00112c5604e80089627026c0044b1181320022587c08900012c360438000961702140004b0980920012583c04700092c1602280049607010c0024b018082001257fc03f00092bf601e800495f700ec0024af98072000257bc03700012bd601a800095e700b40004af180560002577c02900012bb6013800095d7008c0004ae98042) (ReplayFast.packedGroup 6 0x1a6a725cb07181d39261b986909c8f05d43574da9833236a2722c0c9181d390e025807d160e03aa720c7d906b61f6a71fc055035538f643c83fd10f538ee1fc86b09c731b0403d4e37821a1aaa71ac1e103d6303a719c6b107f20bfc2054e3185ea1a3a717c1c50d55333e0bf86bd199d38b660c8c5a9c57033c0754e298d161ab2713c1c50425389618182f49c47265c26689989c431a4c6f78c0f009601f270fce0b03be07a46fb8c0f1c3b06e410a4e0b842e084c0df8df69c1f383c7054e1b8d36033c02d81249c33012c0298df69c2f0d3c1ac8c109c2b00c40278d8e9c2706e40df8dee9c231a343564e0f8d4a1c2427d4e0d8d5a1a1c38b868c9c1713e43524e098d0e1ab2703cd8f1c0b013c3474de186e21a426f3cde71bc1380e62f804f0d223714700c3c50d2537fe139826d0ce137f6352818f0d86064a6fdc495093a1a6c06286989bf301540268df783fa08046074df588d61a626f9c0f10d2d37c618584029907320c0f9807c9bdf016c02e8c0e9bdb1a6c08f8b07024537ae34b80c501e137a627484ed0d61379e09a84970d3537961e281f31b1d378e09981370d3a378624f86989bbf134c26c8d869bbb151c2a68c109bb71a7404781549bb3174c3354dd783ba07f410d4d3b80c234ec6074dd583221b940c74dbb9b7618ac34c4dd399b217f26e8c693006201e26e7c5c718293736286851b1b97062c3524dc9815a304a6e3c3b30d253716348830b0aae0dba6e1c64705821ab26e0c6ab19e618f26dfc27f1b7b18f43554dbb99e60a243554db98d1e2bf458280169b6f02043494db586f21a426d9cbe7182136c635585591b2136be31a86aa9b5b080466d4dab9b1235ec6724da98a221a926d3c0ff0d31369615586ff0551368e15486aa95f71a6457f8afb01fd3686090869a9b3f1a940b4818a9b3b315c0188d790d49366e18184029b331a940cb8d9782c2062a6cac6ad025e09fc66d4d938d260ebc38283ac9b2318d43554d8f80ee1a4a6c6c17d0d45362e34983af0e1a0eca6c4c5e90bc230526c3c37d070a1ac26c2c12b02b533e61f88cf89b070c6c19086b09b031a541958d7f8bbe10a26bec12b02b135ee2f785e7182935e634a85d7085135de07e869898eb31d43554d7587ea10226b9c68f0d8635c600c868e9adf15fc6884d639ac628b26b0cd6114f135b66b18a2e9ad7358c5184d699ac229ea6b3c6930ad635961c483ac9ac728a46148a2a9ac329d46178a769abf1a6409780fc9a17105c6854d1f9a3e29026aecd1f1485356e68f8a449ab329441028a529aaf1aac6a986349aab07a40d54d538c1a354607486969a9f1a4c1d483ad17aa2e446084d4d9852303a6a5c50b0ba217f26a4c4870d35351e08186989a8b1a542148431180a342a6a1c69704da03a26a0c51b0a2634fe0c186a29a7b0a5406c4d3b8716018c34d4d398d3a0f1425b4d378c6a18dc3048bfb182934d6614828d040206da699c69d079612da698c1810d4534be34a8429086230142ee8c149a5b123c25e4d2b8d3a34a624e84bc990f1a6c34c8445190d349e1fe80ab0d3134961e284b69a4715a42b98c109a431a5c08480c51909347e51e8c2b147d34761e784b69a3709cc34b4d19848a08c268bc12f02b92dce1728b7305d1345631d86aa9a2715dc688c5df0cd5343e2b7857b18212f765ef835917ba1a640978d0d8d121ab2685c411182934265b48c129a0f0c9427a4d0583e207b43354d03833617342fe4d0181220f243494cff84321bbc10a4cfd97ba304267dc585182133e61fd8c1499ef190c3444cf5824e04d46404cf38c4a187434c828f0d5933c628985fc99df084c676c1f303da1a4c19586a499d709b4139867299d30f941ef8c1499cf0adc32a86ac99cb0bac3564ce3985e304a670c1c10376303a66fc5e90c093376077869699b70ba43564cd98bb21a5266bc69d190612da66ac08f0126334e25b869c99a318ec3554ccf830a1a8a666c2790d2d332e56b8ae6984330845044cc99842281a663cc21140933166108a0295d72bac4704cc395d6237a660caeb11b932fe57588da997b2bac46c4cbb95d6235a62acc5510ed31466288862997331444304cb798a2217a65acc5110b932ce628885a9893312441e4cb1989220ea657cc49107132b662488369957312441a4c5398a620aa654cc531051313e627880e994f313c4064c4b98961f92652cc4b0fc5318663087c8994731843e34c45988a1ee2650cc450f6d2bb657687a8993f2bb43d34c47988e1e6262dcc5b0f0d327662d8784983330643ba4c9b98321dca60bcc170e95326660b87489887310c39c4c9798861cda64acad90e45324e354865699231aa43094c8f8d521122646c6a70585322e353829099131a7c0b64c878d4e0352642c0f30d2d320e1e88690990312f434e4c7f803e1a3a63ec1010d3131ee5d986050b9a17141f783f7182931e662f804f06de0c143474c778d5631d630d863698e7056434e4b3384262ccc10b4c718d4a07740c3819298df1a8434786a502d6133a636c3f307fe3052635c6a302c2065c0be4c69821a1a4435585530c69319e2bc866a98cb14342eb85fc98c718340774c5d8c8a19ba610c9ff18422802575c8d3183e2352629cc4f1026314c5754c4f9896313c62e4c53989e314c3f54c4b98c2312c3e54c4f9896313c3e74c618f86)) (q (ReplayFast.packedGroup 6 0x1d7464d4c999932325439a4e719b8639c27cfc1c71d733ae43514d379a6e1aaa763c3eb1d8d37961e88de49907320c3494e3f8c6a1aaa613cc271c7d381e1958e069f3b174c34a4f9b86161a4268ccc2d1a3134b6696869c9a3b347434e4d55984e35526eacdd50d4936966d286aa9f3335f434e4d739ae631fa5b9cb730d593e5e61581da9f2b049434d4f93823e1a6a7c8c2e50d593e3e245869a9f1b12ec34e4f8b885e1a527c4c42d0d293e1e21586949f0b12e434e4c1d983a0eea7c1c4830d353e06242869a9eff0a9c3554f7d875e1a4a7bdc01b0d1d3de623286989eef18dc3554f7589121a6a7b9c46d0d313dc623586989edf119c34c4f6d87561a4a645ccf319153dae61585669ed313dc3524f679862170a7b2cc2f0b693d8e27286a29ec30b9c3564f5f85da1ab27aec4e70d453d6e61685aa9eb303b434b4f5781d61a5a7aac15b0d393d4e15686aa9ea318d43554f4f8c721aaa7a6c1550d393d2e0ac869c9e9310c434a4f47875a1a4a7a2c3a90d253d0e1d886929e8301ec3494f3f86de1a4279ec3770d213cee03e86929e7301fc3494f37831e1a9279acc2703553cce0c986a49e6306443524f2f80f21a4a796c3750d213cae00e868e9e5300543474c1b98360cca793c4e30d453c9627086a29d43302c7504f2387960eba790c1990bf93c7e06584450d313c765ab8c129e372ebc2f586b099cf370c673869a9e33309c29c4f17824e04bc78ac69b0c8a1ab259ecb3d168637f2789c5f10be61ac2788c5130bf936ee355827f1d793a865ff8ea099e733cc6dd4ea98752371c5e58be31d51307e60f80ba982f305c3af4f0f91c62392786c8e311cd3c2e47188e89e1324c449a4f07926224da782c93112653c0e4ac895c9e0325644af4eff92b2256a73dce7b12d93bf673d896e9df739ec4b54e799cf2288a73bce77149539d673a8a709df329f453f4e739ce62a1a72bce57155939467288ab49a37346c5624ef791c623aa77ac8e311d93bce49889389de324c449d4eef926224f2776c95912c13bae4ac89629dd325644b24ee79cf625c2772ce7b12e53b8e73c8a249dc339e45134edf9cee293276ece77149d3b6e73a8a729db329f45404ed79ce62a2276ac8e311dd3b4e73d89749da3346c5634c5198a221d2767ce57155d3b367288ab698ab31544464ecb8836104c60a4cf3850233cc3554ec984c609946094ec7898e173c2d54cd998ae336421486949d8b333413686349d871a5c0748d43199a18d2760c5d30bf93afe34b805319b93af615586aa9d7710145cf84029d73156c3484eb78ba617f2745c61b1b793ac634886951d621a4c74582d10aa6157404782130ba6066c2fe4e998d2a39fc2158ba11d31381e3498c57064e381a75acd890c093abe62f8eae9d6715c470b4ea586061a3a751c30705fe1ac2729c691080a11541bc4bcd8c361ab2758ceb1038e3a2c16782cd0e020b4434a85d31d122f3433b8bcb0afe15c435281970426086c729808f168a1a442a4855718220cfc7518696979b0b441678eb10d2a3a242e981c71d160b343338bcd0c1218b434b86910bfa18142a485571b52084c10d8e53011e2d1475183ad18be0d0c1b583631d1a1a3c201869b01520ad475286ac9d633a2c2a986909d5f02a40744ead97fe3052755c283055d3aa65cb8c109d4f041c093815a9d4b03a4075810701a21a6423385e119f13a8e1d48dc70afe15c43528c11192e308c181830d0d1e058471f8183166a303a750cba518293a7e2e886a49d171aac745810d0d2d3a7669786a49d370e246a44e999816305274bc6ad056a1a6a74acb93172a3522749c69507c60c8c73f4e879d0e1a92748cd4316263372747c04b181d3a1e0c7817703193a361c0838918213a2e74585d30d293a2e35581c9059a0aac16782d11d161ab474686950bfa18146d485e90bc2389c674808f0d26360473f8c5706463a1a746c5950bf93a2e16c85fd0b2a36a410d4b8b8d221a4c1d783a917022e645c586b105fe0de45be84049d13315c191832b1d0f36643474e85826212cc34c4e8387ce3542740c2b305d139fe21486949cfb1a54208842e99531a441e3836f1bc2314e1a28e16992f1a441b783790a92153c5c98c1098870c0c3484c59818a034434c861b183333e42354c5b9bee1ab2624c7f10fed315662a8c5198a231246258c61188a2bb46238c5b1832305c3af875b0eb20c343484c499892313c3f887f6989331244288cb1109e31644124c17982e310c64a87210e3e325c39886bb0e6531266248c53194e20043ff8ca910321b6c40d4e7b9cf61a6c73e869d12d204b44b34e7b9cf61ab44b484ad12cd39f64b48de712cd39ee4b48de312cd39e650f8c27144139de73b8693149207d45234e779492160c5234e7594da30b45374e73950630c45424d1b95822b0c68d8e718c9e1a6a68dcac31b862b0272bcaa91cae1aac68d8aaa9caf2aa43068aaa9ca32ac45598e511b7736ec3564e519ca2395c3554e6f818a03ba736c1f303ea19ba735c69300f601dc36a8213042e2ccc5968e69968e303a733ccf30c36336a732c0a91be1398e4cb84c3133139864d489ab09be135c3584e5f96562ca45928e209cbb11a434c4e5b82ae1a7272ccc2b1821395e5588281156539565688ad29ca7025c1e6869c9ca32ac46798ab29c9f15fc3374e4d8246) (q (ReplayFast.packedGroup 6 0xc0c7f7868e9fbb1a547ee86ab0d2e0f1434981f307a20f8c1f283df07ce1a3c0278d8f18ae00c435285d71f9e1a6c6848ce91ff633347628dbd06da30042024ffb9ff21a647df8cf906da10127fcc6971aa21b847ab4ff78d2e0f8c1f3868f009e3d5a7facbf71b113fce1f083eb1b113ad61f283df1d693fc65d18b9f1ee13f467e8860499fb2e4c67e4fa19f4232327eec69507a20f3c1e2869303e6174c73f8c571fba39aa7f7c3c50d2636740278de49fdb381c6bc4feb96c634fa7f4cda90bf92e9e5d38f789fcf186c72e4fe599f21012721c6971c861a4a7f1ce170c463972684c6950b96105c7c34d2d9a5a1a6258bcb171a113f861098217168a33827efcdaf1eee182c3118c109fbb36a42fe4fdb94a23f245294d7f864e35fa7eccc151b123f626c8c6ab0aae36427ecc6171c513f5e6f886a29f9316347e44fd58606100a7e9ca950bea2a4a7e8c71d0bfd3f3e15a86ad1b1218127e6c2190dd2085a641c54f182138e61e2869303e60f4471c8c829f433e8409d4fcb882e30527e4c58b18213f1e5a28c0e9f8b2cb46074fc3869a3042630c9bb136e31844e689c913c6277c77e8c459dce284c5088c451dea298476a4fc1891e127474b4fbf8c0a2fec7bb4fbd99e63af27ddc54918213ee61438ebc9f6f37dc67082189f6b07242aa86aa988f1a441858de09d9f0fa46cd4e519386277265ac9c313b139ce4ce89ac986b26744d94d5d9aba30d277dcefb18693c1e4838f069e0b241c7824ed99db223da787cf0f11ed3b5e76b88a89ac3224c4544edd9dae22ba6b1c893115d327e436887e996721b44424cab995632ca769ced3193e358c6aecd5d1dbf3b7c76e8d611db33b647398ed79dae395e72b8cb51ca23b3a641c3c5190539466248e509d4f3a9c34e4c17982e311a652cc171949312e60b8c4a95db305c5764ed3982e3b4a64fcc17193d358e60b8d629abb305c6ae4edf982e3b7a76ecc171db9358660b8d609db3305c76c4e73982e39ca76bcc171dad395e60b8e56996b305c65a4ecf982e3b3a728cc171ca1312660b8c489c5b305c7164fb38b1e13427d8c65b0cb13ebe32d844a9f5b196c20f4fab827e0a5a7d4c26b02dd3e9e13582609f4b0a541494fa3852a09227d0c2c9058d3256164806899370b2412f4c9d858a09a2627c2c501ad312e6258c4e95db312c4044e2d989638b2652cca515d9311e62388049c5b38b44054aed988e202a624cc4718913b467688acc99433b445654c3f953630fa771ca99187d3b6e76d8a909dab3b545484ee19dc23b8a77fceff1dc531167708a5899473bfc52c4c2193d2308273dc9e91cf531864f38e7a997726f44e84ee9937a274a619cc33134d30de61b89a69ddf3bbc7744d6d9dde35b2656c901122932c6480891695d722e45754c5598aa2282653cca71961313e6278cac9c5b38b43fa4c47988e1fd2786cacf15a532663988c989e171ccc64c4ecd8e623b3277bc7331d9939d673a8a8e9dc73b8c52d4ef59dc6295a73cce7914a9311e62387de9897311c6254e2d988e38b2768cabf1da1346e55e8d1a987f2a8461f4c41953e310276dca671db53b565328eda9dc3285c7704eff942a3b82610c9fd184139ee4fd8c20999327e46644efd93ee3322663c9f5198d3b9e4f98cc6998b27c46624ee593de3312769ced3135d327e64f899e9da7327c4cd4c33930e30ca61bc985186530f64c18c3c9877260461d4c3992fe30e26b1cd63186d30d64bd8c36993f327c61a4d63993e25f2774c9571dd135b64aa8ee89dd7254c7754d6b92a23baa776c94f1dd9347e4a68eec9e03252c7804f0392923c026aecd5d1e053bee4a28f02993f327c77d4d5d993e251a777c92f1ddd3bc64968ef09ab724ac7784ef392523bca73bc9271de53c1e4928f069e13248c7834edf9dbe3c22782c91f1e11327e64f8f049dbf248464fcc9f12093b764848c9f993e23d26b0cc9f11f12bae4688aea9987233c6614d69919a330a660c8cb19813be64648cc0997f231c65f4cbd918a32fa76cced919793c3e4608cbc993f327c7874ed99186327e64f88a69ce722ac64fcc9f11213b5e44a8c9f993e21f272bc881193f327c4354cb5993e21ba65cc84d197132de4258cb69d9f3b3c65a4cb3908e32d264fcc9f19653b3e64f88489963209c6584cad904a32c2657c823195d39467288cac9957207c6564c9f993e32aa728c821193f327c4014c49993e201a625cc4b189132966528c48993f1fcc64f87dc9c5b327c3f04c17982e38b2665cad51995326638f8c989d9b1c8464c4c3f987e3b32620cc411ca130fe61f8ece9883310472b4edb9db63b5a73ace751ce53b6e76d8ed89ceb39d477c4edb9db635a273ace751ac13b6e5358eda9ceb29a473a4ee19dc23b72771cee31dbd39e673c8e769dc33b846ad4ee39dc6357273cce791a3d3b867708a3a9dc73b8c51c4e799cf228da770cee11ad53b8e7718d6c9cf339e46b14ee1943a3b82771ca1b1dc539e650c8e78986b25e461a4ee99dd23b4a775ceeb1dc93bb67768ee69e033c0477e4f039e0639ea77dcefb12863bfa782c91d1e092bae5758ed49987330c77a4cc199823bda65fccbf1e1532f665e8f0c9e1f3c3c45f8cba996721146594cab903a32aa623cc4718c1327e64f8ca2988f311c6224c9f993e3282623cc4715d9327e64f8797193a) (ReplayFast.packedGroup 6 0x1a3c7328c851aa618fc5ef845b18221a642b880c50ce2193434d5129820e04348948698a1ab343c7a3503b8d2e1a446e2855720761a6408390d51be140ee3488dc50616155c6f0903b21aa0434894c405205b117c7bb503b9be21a4286ad08521a9359e6b38693207640b42ba8f44997309dc6aa4f8d9bc604bc7c64aeb8a2e144c1094ed38d5a18642c690ef8c8a3432622c5d31b12182482a50f583fa0862879d0f321ea3112630d0f321ea3182878d0f121de3b4a76fd0f121de3b7a72bd0f121de395a62acc5515d5305e8778c16994b43bc6524c49a1de3122716d0ef1c593b7687790f11db932ce8788cb29897312c65c4aeda1de2bb277fd0f51dfd3b8687a8ee09db743cc76d4c9fa1e2327a76ad0f31da939d68798e74994743d46514ef5a1ea3bd273cd0f51cf13b5e87790f11dad357687790f11ab93b6687790f11db1449e8788870a24b43c44394c5198a2222a74fc1ef1d3e447a869d0d30d2d448e58c8c12a0c3144c8305121804a100a702ce050d2d447e0fa81f30cd5418628b850b20c2084a88ecb9317c6304288dc1c91d71446678f80c51bf61a6488bc61b1c2e397288ac60d04e61aaa889cde30d5a127424a869919ea1a6a83ec5d320f9444662f804f1efa0f1c348510f8d263a347be510d8d5615243118cd09f433e8409c510b882a103c3585109806207ec6c7510799e6186c67251059e3e3522881c45b1bc1440615982d6a1ff1a5c136810d1be543f6348834321f93e0e34d8f810e2a3e0a87ec3031e7d43ee5828f2aa187430c34b50f99dca331465ad091196943de2b88ca78c9a19ba626c1071bd53c7e0688f1f0d353156628888f18a9312e8778c4b103620646268ca6a12327ac84889eca1eb28cc7cf8a34a1e72a342ea8a8a98a33144878c867210a21a2877c6910eb60c343ac4ca795da329a846cba31f05406e80d908d0d452f865f08c10a07340e434d508198ae4202876c30b1e7d43ae18183e3080543a624a84bea1cf18647bb504399f2410a872c6eb1ea5438e0638c129c373b2c70d50e1a18e1a8a86fc7d920061f6a702c3e31c0a3a0a86ec99702ce266286dc409080a4094842868f0062433a86cc0b10d35326624784be9d9b3b341788c98a1af358478750d598be3b0a869c04f1aa143462e98694a19f0c2c3518303219d38b63f88e2ca19f1a3c02790cd861a0c0c34781611e51432e6368408a193041c34c50c7832e07bc10950c586161a8a7eccfd90d59430e78f8c84a1831a6c6858f74a17f032c66e50bd87c61a3a742cde31d0942ee67c84411ee142e60b186a2a16f02940638f58a16b1aac3108f76a1671a547c58f8707ce315c79450b1819a42be0528c8497233d145c88f46a15b3b2467250ab8c5e3dc2832c1e720c942662bf90990d4942a630d86090c7d429e5c38f12a14b26ac37389a8a147265c0b58998a1431a7484fc12f1e9542760938f4aa13720041c587fea03f3c0c4568f09203e242a84cc1972125425e1048207181d42566a890850805424e8318579042542464eb86ed13a9423e1228c12a11b265c2648998a11738245fd8d0ca11341fc6a4508798ae418c840500d84e240325a0c69520a239fc6c08db71682381a842c3e70d29420e8288e7f21030e9c6c74ce399c63b2a83fcd8f0db6020a725cdb70d963cea5a0cb411c9541f66c48604a0f7033c66e50799e221a8a83bc1e503f2303a83ac64b0c8240aa839c12b0d5941c678b906f826240c2836c50b20c141ae6128ec8a0d311fc7c350679b1a2d8c609506583ba303a831c5830b021a4c830c1ef0d49417e322864118b21a6a82ec61b1b79416e2e886a4a0b331b46188ffc988b30d44e589e51dfa39cc4e389e118893b1e6168ec6a0af18846de50558c8a19ca829cb711e61414662b8e7ea09f1024826cea11f15412e6748408a0933c5c33950479e8e10947c150399a1640e460a50459d1a3e02821c6ab1b7a10243108ce89a7734ec6d050418b92176c60a503f99f218847b84e859d0a1ab281ec9d70312275281dc3410696304281cc69b1d1a30442238f8ea06f2cdc6d34cfd8c86190467c8f711ef22e545ed8c1097cb2f9467e503594a2294c0ff8203181d40ce06580c51f0540c606580c51a9140be54a8ec9152540b63498c111d1a0d046e3502b8d5a04ac34d50299d1a1a6c60880c507063682813c38d07063042812c4090e061012811cc2d1d9140862e285cd19f140661bd9018a03f32f447d501d9dc63282647c69b0d2e0344647501b932e058c4cc501986fe1ac280bc5190bf940566f18f4aa0271a645f38641182233e45c98f6e9c770fd471d501187ea0fe46c3500f8d32385c60884431ee540360af8f34999f333c3514ff588063aec7fa500b8d260c8c1a18f44a0130c3479f50078d5a378c7c84c1f914a3b2c4514fef93ae27547f784eb0d612d9e54a8d7b15253a5e24984a31d2d391e7238b67183d391e0b88e4699f7161c67d50059e5a400e02c8057181d40066d485fc9fff0f8c7ea4ffd9a4e3722666cf451d5e39fa7e5cf8b1cfa3f2a7fdcf7718021022696cc5f009e3a9479f4e399002017c3ff4fef93ae13bc4ea4fdd9b4e2dac6a34d979b2e1a927e7c6971f9e3f7420183031fde1a3a7eec6950d2e3f7413683c50d263fdc1f1868f1c72013c08d8d431ff21a6c0868d2c9f9f1a5434b83e70806)))) (q (q (ReplayFast.packedGroup 6 0x3d046158c5722323fdc73f515b8d26415432286970c1239b48ad86a51c2a3ffc347515b9a16456a8b4c6ad0c2e3dda79cc6731a2a4154738861b0d321a4c34d8def19ea368406286969e6b174c35183cf168a0f141e88f34a2cf33247708a111a573b9c663909113b53cd60e2855d1b5e06e437481c50aba1a4c306860b0c123cd434d8d2b03de39b471a86a51ff60f8c347864d1846304434b804b0c9602a4674861f22cd34ae37481b90c1a3cd434d86970c12182c0e2855d0d2634ac7ff8e0b0d1e308c3498ffb01523ce462b80311f0e1a9468591691822187c7bb4f399e722c146dc817918fd3fee7fd8fca9a5738647e64f358d26444c71a8e0aa2271a5c349804b2225459e2ef91690c963fe434c848f22cd444e8898692974b02a42044b45879e0f443518b45174a084a5a2c6a3174a0f1434983cf168a1a942ef8e6d03d60f443518f350d2e34ac88a860922d63ffc347804f077e3f446038c1517fe17ac5fd916f1bee08528b7d16f1e3e44f40678699226637d2889c0cf00b636dc62b9112a27b3fe406480a922de100c73f8bab063a3a8a8b6cf1f1b412e960cd8ec0a2d72d1435285df173e45ac34783e11afd2e7e5cf8ba51f1545ae1e283cf07a21a8c5a286a51e6a1a5c695916b0d360f7c88a83c50d26013c8b780cf1e3e45b435285df07a23fb46ce8e6d1b6e39c4087913d06ca100a8b7cf57015210228b6c0c51fee10228b5c5df07be39f2704cec905dd45a62b68ca6a27b07ac6fb8699227a456466d4d2b8bbe1a4c88f821303363b028adce071f0d3cd634b8b450d4a177c3518f35033617f279acf3507a20f3c10a4f35968a1a9435183c507a23cd42ef8693223e1ab4703915b009e1a3c1f18e7ea2b719ac8ad86730c82337c67451139fee39fa79ac6ad0bbe0f1434983d1222a3cd488984b5093a12546fd86991fee34ac7368e071cfd34ae1e28693222a3fdc30485df07a239c46d08e4d1a5604247c584031d960db47fd4d2b8d2644546318ebf00e634aa79ac6930d5a182430585df19023cd432086430c8a1a6c88c916918c6382402783270d1d45a608386990c36459e67c908b9c2e3de2704d11518c637cc027868f07da39fa79ac6930d5a182430591150bbe39b47038f351c12422c74c4f358d263f240298f3502ca43ac3474b458d460f3c1e2869307a2431a686cd0d1f93080c7e44fe79fce1a627e4c1ff1f92308c6074e218d3619147ba4e159c2a1a4a695c693190234ac88984951bf61a6c81b8e211bde2d146d05037967240da8b2d041182a190433951638d260f148054d078d4a130468351619602303a8afcbf7173e30528aecea322712da62bc866e96d72dac5b48ce4a2ab1a4c1e59154a2b71a4c8438e7ea2b333cc07d8f6ea2af15e434951558af23d128a9c2710382079c8a8c169184d435e7818f0112823c1476a90d6a29f297c73a8a96a24f1a3c785800d1ded32de65b912697371a4c0478b9aa29b05ac3474ed5914a10644514ee194263b8477a8ed4a2970d146085149880a33e486486969803300467451479d121a8a80dc5570d212e4e0ee81fd042d2cf63528b3d1725428e851901b0d1d45160268c0e9dab298476a5143914a228c8a0c41901661a6a89fc69b0c4618847468d0b1f0544f634c8f730e2e3dba691ce851e2e049c5ee869b18ba3a54691513b88be378289cc6911bc21c447244de987ea0fe46f48cf8a26f26ac26d89a897572eac7c5511ba2361a441e283cf1a0241b272cc3511cb141b63498da90a1641b43528e6b0d2a315c01885d30d1e0f8c73f512d8376080410a4b9b83de39aa6a5d10b1f0d44ae6fc821aa25333b47034b8f87020e246ee511ba2361a5a6ffd11504da19aa88dc4bf0d220c2c88d8dff171e1aac2ab8de1225242142014b8fa23637fc348830b021a100c842cc5f210a3542898c48f092a44c272cc35d1cb2400a6ffc691222a37fc138911b171e0c2c895810d1b52352c28986a5173644b42014b9b9bf61ab45cd80c9019e1a64899c48f0d352e6e6708df71727077410b4dff8d56155c6d7512b9b521a4488d8b8f222a043413690610d2609c418590930cd6144c10a84050806408489686991bf6032462d512f8b26084a88dcb8f0d220c2c6e28f3f0d56446c83086911b8a1aac1858f3f223636d45c78693225e44ac3528199212637fc5c98f7ca25f1a446e286ab021a0c2c79f911b0806421472986991b761ab46fd8df2971f1a441858151171e1aac34b912f2236023c2a685470d261a5425f8b9b0a0e44cc34c8dbb0d5a12846fd84a3226a36d481d8d8316fa101289acc5f19b944ce24c849b2266317c84a51338d261a446da903b06aa360a898c6ad1b761a625cdd12f0e361a5434884bf171e1a5c355911b011e151c2a6830b04da4454138912b0d4a066434986910a0e37640f8857104363044611833f1bee36d4356903b17360d342508d82a25709b488a86930afe19ac6ff84f31e8e2e448954d21891e125434c827f0d5944be348830b1e7e317c6f08697171e1aac0a884bf011e1a4c34a912f0ba63482897ce83080534861a28c5f04da44546758dd9074615c473f8f871c2e421423986991a421a6a896cc5f210a321281dd03b1e892e4e5c9912b97ce377281dd11d1b8d2e3e3488dc50616155c6f08b8f18be054481d808f0d261a5c25f90fd068a) (q (ReplayFast.packedGroup 6 0x297c73aca9d1ce9407e6088e17203d2c161c78c1ca03f18a472e4c7f98fe407a731ce631609437686e8cb6a1af31fc86b51e79cc6479c87950f198fe437473190f09caf437472b4edda1ba3b72655d0dd195539ce7318e729dff479c77f4c359cc630d2651d1e719453b5e86e8ed69abb31fc86e8d5c986f398c61b4ed9a1ba31fc76c4f0f98fe3c3a62acc5518fe32b2658cc7f18aa32c2913cc7f11f5489673189a0a447479c5074c5198a222d2625cc4b1111488662888b6a43f31fc47e521d98fe23fa90dce631345486673189a4a42f479c5084edfa3ce284a766cc4b110d407654e901ca42b279490a50e5a1ca3af28fdc8011c7247ea730cb45217d475659d8cce98c326ec7748ee1a3ce26ec4db89cf13c63bf46108ee118c228448cf91d49d7f3afc66e4c339bce3e126e7c5cf1b9d35b662a8c4b18a2398c86e8c7f116a35a447f891115da32bc65b8889113622c477c88fd121a3bc46b58c3d134a220c44b88ad197a23ec4858ef31a3e30ec4d190a5195a35b46198cbb0d1e305c6558c9f1ac23c3c7838f03187226844db89c913ca30848b389c5136230d47308efb1d9a3b7a90ac9c522cf479c8b35213879612fa908c1c51f3e3c9a897cda920c644ba87cce5121f1307e60f8694a2cf27848b3520d8d36033c906520f8d2a3f2c3258ce8a41b1a6c02d8da0a4171a4c1958f6ca413387471a8e0a9c3b080470e50df9c82437c34c52078ba62da26a2c6951a8a1c3c7c54c1998321a62711c60517423622851cd0b09ba442a62acc5111763152628cc4b111e314263fcc7f0d2d398e73186a32146388c35252059bee3f32901c6ab0c1236f2900ce591aed311e34886ab0aae3ddc22d8c469897312c86ec8431a022102711ce2321ba1a3a8ffcd7b1f2145ee34d84a922f547f62e48ef78c9619ba785cf0b001e3bda8fdc3910d3542964dd89cd139e26fc85289b4a29f3bd473c8a61229d47e613e8cdaa3ef301c33751f58bc63d9a815c64d0c8640aa8f9c34f1bb947c662f8d50a3df142c8f6c5d10bf947ae78b86451ce242b685686aca29b13248a651e987d639fa8dec6930afe46f25d0ce7f17423e1a8f3ca0d1b52282a7e2cafb1f893d965dc8f64a3cb058479851e399e63dda8f0cf771aae115c7238408a3bf17242ed8cf9080930062018c01080947768b8826d0cd5476e12a8c12a117029460950ef8d5a12a48774bbf8d32188c5e28bbf2115414e8298dcaa3b33e1c73f8bf71a15391e7238694a3971a4c7a291cb1b152f467a28bd120752bae2858aeb03da1a928ebc30f0d2147564d88ee71396277a84ed09d0d39407e34d893f1daa407a8b0c69b1a16458486051c78aa63e7c2ab86a303da471a8e9cce7056a35228e8c5490d212f36093812b179a1a628e7c5531b5d2c065808da0a39b30347c751cb8af63a327fec69918fa3ff42044c059cfe30147a4516197ce3e3a59cd0570d552d1e5a38b3922c147266de84570811471e0cb82129bc704d46f1869909661ab28e2c699200a369a688d06303de07cc68886a4a387391c6424e9d97d22fb434a8ced03da3a728b7c6910aa645ba8e0c6231eed456e8ad86a29e2b09fc0628f14a37f03246fb51bd86563d128ddc3c5097d3a3e2e98672a03b1ab47868fd320393afe75f8e8ea3730714351830b0d213e9616f8b0f191604e47d2813ca36f1a542e984bf1f1611cc33751b5819a03d28d9cb371f8d46c674a8c10a35f15c488751ad86b61a628d5c6911c2e3cb28d4c35506a6360a8d2cc57234935e634a832b1af1469e06780f4970f2e1c6e351a58b0601d47a251a38b06468667681f31e892dde7ca8b771b41467e4e090a5137d348e70b8d230d31467634d8bef0c9643028cdcd01096a46667428f4a9e3710548858f1b0a0e180a74dc69b0c9a3a6a7dcc6ab03763ee28cbc69d021a3d328cace711b41464e10a8b371c69451602a9144a2531a548948e7e9a0334043485191a19a1a928c7c107213d46365a48f36a317433435151898a1a17f2892c6930b06443a61fc6910a920d64796506d8a2641b2841d063210539d673a8c3e98a3314444f4c4b98964492723c3ed0d1e02a434b4d0187a2340434e4fed9fda1a525b6cb6d1c8d3f2e7e586949d533aa43494d7d9afa1a7285fc4b70d39445688a90bea213442434950b7a16e1a5a858d0b10d2d40360e1900ca00317548004d7f9afe1a525eece8517b9313662686969c97392c34951879eee117c2034e318d1e0d0c718518585720b5a8c1c61b0c7d460634d812b056a3932718c3030d1e0c947184b1196222d94609517f9ce219d28bec5d10cd545ee3228d48960b27144e38b05138145ae24a916a9a0f17442858d06a2f317443374bd997b236f28bbce7119c945d615e8c129cc7428c73186a4a2e745c41668e710ce545c688a8696a27b33cc89e513387be410289ece710cf645aa8b7c3cf1e7d41ae8358d7aa2d71ab46f18cda98ff23c478f88f29a2b33cc14e8d149b7318346f94b45968a0f3c1e283d120da3b02582c9bf214a39ca896d12d1c6a084c10b81fd19c1446634c8e171edd456e7b187191e4d45a662b8e7ea22733e42024f3988b63dda79ac5df0ada19ba5d3c6990c362e9c7f34b4587a20f143518b450aba07140dc81bf1e6a1ab42e98f39222645a48ad51138d261a6c6f7860d0c161a5c8898e35181e) (ReplayFast.packedGroup 6 0x43466e8f1f18e6421c90c80f90cd61bac8558fbd1cb947768ee8ceb0b22478623f8c1ca4331a5c34e810d19ba3c7c63990871d0a03e433590ab1ea633cc90c8e5d0c22385a855c60919f242aa85ed0eb0d2940966c486411c5131d67648f609c971a5c7258c750d32041c68e869098eb31d434851779b8245dc33a4c619ce639428fbd1f7209531d663a8e4b0d2e0f3c8688c610d56154c7bb91890d4a436c22b84be98c31a5c0868c6098eb392c34b869d0d36043435586910aa631d4356812b1eee409485e808f1cb540963488c5f009e1a3c181902508be453a85ece4b0d3a053434b869121a21a6c634810d0d5618242a990b518ea1ab40958f770d2a42f48258bf323c2370c86e51e199e636ac3024cc3a15a181291bc6ab0d2e48dc2a98cc323c212fa725c69118c2392c6f1808f02b9392e7258de3246e379c25f4e4b9bb6378e34d86971bc61a640628e4b009e1a3c3488fdd0d56366c8e78e471b713f7634b8e4b0d22013c347830300a6317c34d8de30d3203147ee83cf22de33dc6198da7050e37bc5bb8fb51f293f7634d8de30d321a74047909c9f6b1a4434c8f3f19ee3ed42a88fdd1a8e1a8c58a8c13048a09bc7bf51cfa39e1aaa725c6970d36378c34c80c519ba45c46428e471c961a542e9924902a63ab2619c1271865392e34d8de30d321a74047909c9bc7378c34a86970d22013c875868e9bc71a446f186ab0aa636bc7bb869522e23a0c20484571c960f3c25f4e4b9bc61aac34d855318ee1ab468e808f1af9378e3488c611bc60f3c34b8f9d1c960c1c2fe850d0a121a9486d8401097e39fc7c5849b170638ea725c6971c9635448b88de302a63e7420186951843376463383e320c615dc610868e9c97391c2014ead98ce3ab26f1c69d1bc6023c6394de38d36378c6a89171190a1a740a3810f1f3a17f428686a518ce392a6f1cde321a2391c7888b570d36366c34790b10d46090c60985fd0a1a1a9401881611b5207bc8294de38d3a378c0478c729bc71a6c34e81271f3a378c6d485fc9bc7391c34b869b0256378c0a386ad08060c0c185868f20ee48f48ea8c63230541de3518025002646e46c6523d8d2a174c34b923d1b6e020c6338d8122e21a9466e80cf20ed48f634b805d021e37bc1388ebea17b19942bb86a50af2418c70a90bd2479412e67c904a996b12c42578ea29dcb3b9465a8cc499f71aac3048dae98c71ab434c861b0c16318c67d924aa12f425c7b04eb99d4636d27dacfb51d7144ee89d86909ad3115c86d8690998734b4348513b860644ec8124f859bce05147c252238516304a76dd0831c2a42f277fceff1db5328e6518eda998b33149115221a442330a628cc511ad13b7e9108d689897312c44e4cb39896226a766cecd113532ae6558cb29993332476f4cc7998e485a661ccc3243935a66b4921c9983330490f4ef99df2487a7fdcffb0d2948f62bc923ca167494485951d5a3aa1aaa75fcebf0d2d47668ec86949f4b2cdc7d2525ba4b61a72931c5530d2147068e086aaa13f427c34e519d97d64672804cd01201133667238cd8a4c3175412d525f9b52147292ec5d504b1453e8a78690a01b07e480650e5a1ca1aaa648d171192145f62bf917ca4b7123c64052559216225c92a52598a8a152c6084cf7a29e3cfc2a58e58a44f17442fe51838aa6460a852c9cd214a270265fccbf244d37a63528de9204933ee356834f1c2e33ec67b52199e3e03e460c4bbf977e403a77ecefd1dbd30f661e9218a29f39243898db4a01b014c80650f9968a3932695cd2b21f2453a915c35d182138e645d869518fe435c71c922aa4531f643ed922906a23042726c49d097d424691c8d60984338543524ecb8d2a3e2c7e58ecaa48f491c90c4fb39f66185273dce7b184242444f14c798aae31e2765cecb1c99495e63286a49a5334a434e5255915a32f2929cd890c09453e90b9223229d494634a8f870e0e3e2a7e1c3571f8530968178c2516cd493e34a83e11cf9383632085e11c1949361f283df20f9480670b9200a4973c7c7f350e78d56152487352498d2a174c6ec8cd71cfe42068319080a48f35ac61e5103a2063dda922c6410cdd490e13a8d50a4831a542e98eb50c0a39f462250dd9f3a19ba707cf1f1edd37a66f48e0e9d5b48f43354c038bfa17fc75d840518061734756523f8d2e191462e8ceb210e48fc7fc4caf995e437291fce471cfd3b862e88ee0993f1a6c3228609218148ae9158c9e994f15a4653523da0c645a46c7523b8162304a87ac1e121e935166a286949dcf3b9c90b52399956327a91bcd01079e3d32730ce610d3947e635682b523f143a61e790e8a46b17d417752339dda30ea918cdf704353186630869c9a8b342c6a24b47968e369a8eac6a3037a47546d14b199f262c646d0522fa3a63652916c651218148566078df70372086a8b3cc351396398c4f291669e173c2c3474fe38d323f8c60851679842459a80fd01f0d313b967729222a437347c61dcc3b243531861e78cd2a44b1a745a28cd2987330ec61c921b244a31828f3d1e7186a467c4e592149dc315dc3354cbd997a489a781cd1f1e0630ec61c921b1dc148ae60b8caaa4531f641ae87da995b30e49124c1b8612306a770d2251dc147ee8fd87fea1e71a64321901e996f30d44e58e6313be34ac4ed92171dca3bd49118a611cf2))) (q (ReplayFast.packedGroup 6 0x174c2fe90eb1b5e3ddc302904b1b521a3c3058c0721b61a948f786a32412308c79a8fdea1b71a447ea869703de436c70a80310426020c22f913f1c26431489c50bb8d32186c7ea869d011e1a5c171920905b64834254860519be178485d4b4588be44e273ac36908152eb666a8baca36339446638ef514c246c473a5227832e489c3524bad98ca3f5434b8bad0096013c348868f0d2a2d149128c790d321a8c730920921f21ab2730c3031cc148960839224975b1a543488b4518ca3f5434b8bad1672391c6f886a3244a041c0868145097e102434c91c9093a123c1fd86091f3a1ab47c58e1b24112ce65d686950d222d146328fd50d2e4894083810d028a12fc34c849d091e311c356869b0d464824067920d1eae45c48b98b39226647225d6c6951b523b0262ccda91d81434e7ea81eb037e084a913cda9244d39866d48c02a2ff48243514e5f8d36397c906906322fd319663286951c0a1a44730869d0d2e023c6398e850ba6366c302868f0806013c66e8f1f21a61ab492085e10d36316476886991fce0da485450d38d2a1a5c730869d011e174c302869118ca38142048bff1b361a3c0278d7d0d36420c7e586090cd5398666a86910d2a2d146328fd50d2e174c73090d31c8e414473f8bad009e31e434786a31afe0c8c352819717352eb634b869118ca1a545a290d30ba6391c7c58e7f170612fc5d68cdd210646dc34d80c50d32126c20185fd0c0a2eec75150d3a1a63ffc3474e878aae1a8a632cc651a02023c85f4c6598ca174c34a4c6598ca0a848b885fd225e19aa62dc69704e245c47ea911f19d608643228c5aa2d3391c2014c65a2e236bc7cf86950ba633542fe912f0cd53a7e7ea86971c323a7c7e64f119162488283cc883189544ee72383e5218630626dbcd8120a236da748c64d0cd940fe34c8bef207d3b862e585dd19f134761858403161b0f9467c84049fab1a5c7ea86ab161a1a440868d1c961b1a5c34a8b0d009e1a3c8758690961b1a5458686971dc23f54355826d1aa23a445ab913b0baa495c1219078a4af495c609513b8d2e3b847ea86ab04da1a5489d90e51e221a8a89dc69522761a5c7708fd50d5609b416b8b0d1aa22d5c7488e0516c2304c5ba8c651e22174c35191691d0d3c462e98f10a4af095492b513b9dc21a540fd8c650d492c3634b8ee11faa1aac13686951c0a3dfc3488e63038a1a8a731c30b0805461612a9184975336247508ba91be934b63048d8f1a16315c7c34e4b9d5603241428c0f03860aba755c1bd1d5539be34b81071cdd3b4634e81072139463e8c7869ca1771a6485d8c149a37346c7684fd59faa1a740478fd50d3a1a4434b8ee10aa6392c0f98d2d1cc61a9486d8f9d1e2217f43518da9161a04340838f770d32117c89d8de11e5a1a3c2009109074a39fa586c6a50d3a1a5c7628c731d8633747238b131b36100c34780250062058483f80831e563cc4586810f160e2bbc5a5806500d634f48388c869fab1a447ea91890d4a2bc40a88d1ca31317448c44af19faa1a4434b8ee10aa6392c6968af10d1e4424699810d020e3ddc34c8d69097d2bc687586949fab1a4434b8ee10aa63b1472581f31a5a3b0c66e8e4716263f542018df108121a5434782ff060e1a8c63285d3014e448435285fd0c0a00c40b08da90a122ecc79590531e62304c5788e971c2a37445858d1d011a052c0a992230d36031408c869916da48dc6a082a31a61488e34a84bf1f16124c8854e978d2a12fc73f8de71bf6360c24d8e9724461a62725c6971dc2340434883c71c961a3c02791091cc61a92725c69121d61a52731c50d1f3a17f28d8ca5f1dca39e25eecbdd2361488e3569223215930d661a8e629ff7131c60a50a3a14613546854ee19dc234743484ee18d223b8435585531ff60f3c34b8e4b0d2a326434c81070ba6376a7fdc69d011e1a4434a8e4b0ba63b8435586970aa643ac8e7868f22e218240278ffb1c8e3fe434c90b523b2421c6534ddb8d2a1aac8e791710c1238147fd4ca78cd6182434a91fd1a1633a47c54ee19dc234743484ee18d2e3b846538ddb1c961a6408490e90d5a023c68b50e9a1d21a42770cee11a3a1a42691d0e519e21a8a770cddb194e1a542e98ee11c961a5c34c81090292054c7028e7f1cfa348c843804f0d1e43ac3484d238ba619ac3378c5d1a4639c4356860904fe36ac3024ee1994e376c8b88e4b0d2a174c82a8c6722e63b8468e86909dc31a64356827f22e21a546ec90630ba63b84352869704e204240a481531b2a308476d905101c62d1c7a04ca79f3a329a595c6971656032475f4ca7994e1a42691cc5d0d5a09fc788923fa1ca1a8a653c69d1bb61a640478e4b194e1a5c34e810918e6428478b86ad0cde48fc2b98c5f009e348c7524ddb9c96376c24784bf079e1a426edc6970d3a04346ed8f9d1c661a743488697021a344c86990bd0d1d3a96752914e9a27392c34a869722e2344c3528ceb0c96433c1f28cf921b5433e34a91711a261a9482890cf08053b6e8318edb0d2938ce3488e470d2e1a740868e4b0d2a329c8288e7f1f162e0c2078417217a1a3c02780a5014e3c4420186a30bfa31943029017004a14243528e33201a05841e08353094e3cac8ee8cdd161248640a3909720c615e42c88b051e5d425e3378c5d1ce211fc3568c1d1d92425a90cc6970d3a) (q (ReplayFast.packedGroup 6 0x3f5404786950ba6344435181c5042636a42fe4d119a221a5c5d686ab04da3e2434e810d011e1a542e9917118e641848dc8cd50d32100c1ef83e522ca1012830d0610d21447e34a85d322e2447a830cd111f121a7404786950ba641847cd8e631d76181c1f28d889a231a5434b8d11009e1a44875868e9a231a5c7c4869d011e1ab434a85d31a2244ec7238e7f1c0e1a942018bad0d563e2434e8fd5011e46e47cd90e0a2771a5c7c4869d011e2eb4355810d21421a546398e851afa1a6c861919d22761a5c7c4869d1faa023c5d686ab021a1a4434a8c731d0a35f434d90c3233a321413890f50432084c6018fb705be1a8c5848da302ee05ec8758d709a2345c46888694a27746e489d840298071a5c7c4869d011e2eb4355810d214235f434d869518e63a147cd8e632277300489d4cd5a0921a7266bc40508060f9482c4f899f12023c66b4f89975a1aac7c4869719aa1a44027868f0606300c0258fd51cda3f82601cda9180539b67c48e711cd9335666a8b2a9cdb07bc35285d11cd943467bf8b611d792cae5958f89175a1aac7ea86971ce21a448688e051eae391c73186a3038a431c3528e6d1fd9381634b8bad0d5638140868d290d32496c3488d250d3643447c48e71023639b479d4e059c0a2cae7c48bad0d561a5c8b8826d1ce23a3c34a4d299f122eb4355869702123f546948fb9165638d47f08da91d821a52694c697175a1aac7c4917104da39c47478694a3273f548c98212990304240868699091e32028b2c3fb22c93e2666a8f89175a1aac7ea86970d2a3814084810d0d323204694920d0d5a44b46d48ec09c0b3f5434a85d3175a1aac34b8e051cfe3e2c2fe8605170636a45dd8baf0d2243ac201868f23723a8c0278ebd042644bc6778215077e337459b8e35236e332a7f9cff30d293e2666a86970d2a3e2434d9081009e1a44875868ea1031a5c5d686ab04da174c8b88dd90dc63f548408e7f2386493406786ad0bfa36a48964f898d2e2eb4355826d0d2a174c8b88e8f1bb21b8c3258f890d32123c74f90811cfe33a489d8bfb0c093a7e34b8bad0d5609b42e9917120aa1ab4025804f1d3e386462d868f0d460a649278ec70c0a35ec7af4f898d2e2eb4355826d0ba645c482a86ad1bb21b8c1388f891c3237dc84080c9190a391c73f4f898d5a09fc6ca916b19012ea65d48ff11f113ff68e18ffc975b335434a8fd5175a420c7cf81f318b2084a841c6950d2e420c02786910d1e0f8c6cd5083a1062eb46328ce71cd61a74047869503e61a5c2e98d8f1c8e38141f28ff9021a1a6463b86ad056a1a6c85a8f771b5e342c311860b1a5a3a347c14d8f8d2e2eb434a90830ba631946738e6b0d3a023c0f98e7f18ae363c041907f07420e9483786990812474c6398cdd1d0a045488251d3821a3cb463b844d08aa474c356506f8d3a023c34b810718e641bc66e5083975a3b1434b4c658d2a1a5c632804f0d1e43ac3484c65975a07cc63282d70baa1a54841869920021ab48549176a003420c34c8e6b0d3a2eb40f9869718ca0b5c80085d50c0a1a5434892051c0a0f941ef8ff7021a35ec69b8f1f216a3ddc88390751d0a04ac86052058d2a43ac2ea8e6b0d3a023c9028e6321a61a8a841cbad03e61a5c63282d70baa39ac34e808f0d2a463c76881070d5a1a6c7028c7319ba337c32290831d0a3c7c64f8676a40b1a3c34b8bad1faa39ac34e808f03e637c43519205224244a473f86a518ae058487d808298cb2eb476286969cd71a5c5d686951cd6174c2fe8da90c0a3f540f98cd5042631943568eb5080646e46d78f770cbe186c33f86991902310c083868f009e367488a8e6f211131967ea8bad03e61a5c34a8e6b0ba617f46d48cd51666085c70c8c65056a1a6c3488fff1f9e1a3c64c90bf0d32041c7fc8b2b1cca45fa632c6971faa2eb434a85d30bfa36a40f98cd5042e3864599869118ca4824351906d223634e2632ce6b175a07cc34b82d719aa319434c920d097e46ec6f28cd91c85319634b8bad1ff22cac66c81071bca42fa735cbad1d8a1a5a906cde7091e48327f9c5fd0c0a36a47f98e7f18ae0c8c7354ccb819e1a6a844c1f32111407680e8cca9cab39546654f0d9e1a332a5d6c695175a1a7434b8c650d2233ec2ab8f9f021a041c72f86ad0d32186c6de86091faa1a7404786a3218e1a942ef91778c0a337c2f0904a9cbf1a547ea8bad0d3a023c3488cfb0aae1a8c7cf90c70d4a177c2a4854f217648241098c231822397c8158e6ca17736a42fe4e5f8d2a3f545d6869d011e1a5c3488cfb0aae1a8c7cf90c70d4a177c2a4854f230e48241098c2320c6304472f86092175397e2ef8d6f1d22397a85dc69718ca2eb434e869119f6153c2a485570d463f5404786951f3e431c35285df230e48246118c11042a084c83181070d32043485d917722e218b47248bef07f63f9420483691c1e3fda724c5df2096192473651778c0a45dc2f39042a30f36a42fe4cfb8d2a319434b8bad0d3a041c34c8691021a33ec62f804f01ce03843478ff70606461c7244cfb8d2e31945d6869d021a041c34c8cfb18ee1ab2788c9031d9a3c444888d5b116222ec77c890d1cee3bac61e8c551dde30dc6528fd514ba32bc4418897115a32f44858f091dda38e461c4cfb8d2e31945d6869d020e1a6408690b50d2a33ec7ea8691011e) (ReplayFast.packedGroup 6 0xf1464c869b019e382c83186ab097e3f048c8911322063e7c2a48215182237dc32481e90cdd46461f283df1e3e10041b091591b5618128d2c6930d22394c8d291bd2321468e83185d30d260f1425f849b09321aac201840908ae0fec7bb836b23462e0430491f70c0d42fe3488bad0d260f148b88695217e0544083869920ae12fc6348daf1b7a47247cf845707be10146e7836b2176084c83191a31bb142fe3488bad0d260f1485f50d9a1b2338a86ad0d50d252ef65d686931a721a428d7cbc1235d2e1e6c18b870d612fe688d903aa1ab3a3486a4f1b8d463c6c8858d0b0a0e2fe43018bbd1eb9469e6fc91a71bed32463488bad0d260f1425f4c818d222eb434983c51902334a7d9cfb319213206640869522c61a3c63d83e507be35e43488bad0d260f14703810d1d0637cc25f8de71bf61ab46fc85d30c0a35ec7c88f6104fa0afc8a24c818d361a548b1868f18f6381c6408eaf18b21a543488bad0d260f1487685d3097e34846f38c810d5a458c3478c7b07ca0f7c6bc8e07232e44c43028dab1af639c47c88e8f1bf2354a62cc69519021a445d68693078a43b435691630d1e31ec6bc8e0723e23a0c6fc8c58a1db125425f4c59975a1a4434983c518b2468c8cb821b0af243b425f82cf22d5444e1f2911298f71a445d68693078a31ec66951f983d2077c3568df723f2303a5c3cb87086531ee63d86949f5b18145dd85fca447418c2bc821b1e622cd49114c7b8d2235e4703810d175a1a4c8f8840306161a8c181868f05fe0c1c8dc83c5237a1a9486f819702c2090c1228ec10812174c25f8c7b0c0a2eec5c590630af2497c28f8fad19d5488e5a1914499d71a445d68693078a33ac7c58b9f2446315c18d8c0b083a414c86c8c129e27042413f8f52a283151c1ac91389af31a547238691175a1a4c1e291630d1e02940538d7908061024185830705fe1a8c1218c13097e45042518ceb0ba60c6c7898604a2832eb43498691078a12fc5d88c310d5a174c76091471f162e7c3028bbb063645047648bff244617e420e8fad0bf535e65d686931c8e35e4352912d0d22437c2014afb821a3dfa8b1c691175a1a4c1e2916306460d0c18190fd1b8e36d45e58bdb22393e963628cdc9e431a5473f832b1e421a92675c6950ba639fa683c6a50afe341a6ffd1bd0d4945e62bf9178983714541908c1aa2cb1a8c7b18f5d060245928e2d1ab23893c467238c5f1909470e1f191c3009a1a3a88dc6930afa0d147a24d658d2615c46b24d2597ce3d1a703cbad0d26381c1e286909c0f381c25f4d3b9a761a6a734cde71bee1ab424e8dfb092a40de81b8e691b41381e7038d2522361a8c0e2917104da3c443528bad0d26381c6ff85791a4a33ac7cd911b0d46065c8b9821b0c0a379c138826f0dc619f460386ad1f4a37dc34c80c904fe339457d82631ffa1a5288dd11b0bf9381e2e98694a2772f6c81d4d259a4a1a428f4d1e90d292f1e1858eba97871a4c5e18bc7067e443a759c57d1d6545962838d8699ab0c8c1a18dc6a0c336a43004ce3a282338a688c6950bbe0cac7c34ddd87020e6c6ee8f3c9e232eb48be86929a4b2eb46928692a1b3106486c50a5937642927d2c6970d5a2eb434986912376123c34d8fa506061a3c18586a3093612641e282ff2372433478886a5032e454c30285fd0d2a2eec6c18d1120c641842bc9230a0c31a3c02680cf2386451a688cdff19993c465d68693078a15fc6ff8695237a0cac8429146a19b174c34a4b8186161a8c3498f451efa46945c090cd1d4614143524fa588062d0434a4eab84863aaa5a0c3e51fc92d868b88f9aa28f174c73f50ed8d221a4c1e38f4521da451a5ebc495079612fa5f2ce8d17ca2f5c7964b13860600943474d5582ca3552713c1971c4d437e181830b0d1e1a8c0128c6a9fdf22b491c8898a477450491d4fc19ce23f0433751b5814a46d2712ce250d1d43b6348855121d942467848f0712363c3c71e9090a12b05946134db7840a3daa8cbcf9f23723cfa8c9c6490ced338681586769ff710047b74bfd9ce236aa908cda90bf93e267c48690a49f0ad416b5057a0ae1aaa7f9cc571cfd44b68dc84029f133cb43858db4a23f0f2c2cb516b9a4245aa7eac45b1e5931ce67382d69f773eec71f4f9ba0c60b5433551b39d7a46cc10c4bad975a1aac7cd81c50d461a5c639804f0d1e3f5488f86950ba63e2434e808f225a3fcc356512d9f362eb4355869718e6012c7ea8f890d3a023c8968da9021a35f434d8691009e1a3c18286950ba649449278417038a3e7c30192111e4a2ff47fd4f9ba23e1a547c4869d1faa023c7cd8212a23f1a5434b8c730096447c5d686ab1f121a74047810d03c2338475e91931f3736a475b4c739faa3e2434e808f175a1aac34a8c730ba63e6c35181c5230e084a639c6950d2e2eb43558f890d3a043488f8d5119ba391c0478c7303de1a942ef91970d36043c6db5197975a1aac34b8f890d3a023c8cb810d223e354466e8e4703c207ac0f786a503e642547bf869518e63af407b869908061a446ba82ff060e3a1478f8cf31cba0d4c7f787f121be38f45ab8b1316c2304c8a1888f1232177c56489eb163e25dc55d81131b022d047d2881b04fa2944788901ca12b1a542ef81bb16813e6e34b8bad0d563e2434e810d223e3e6c84a511fa23e2eb43558f890d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x4343558bad0d2631a40838699205a1a8c2e986ad21761a4463b85531f3e18243058d0106da084c10a90991d7610148a483fb1c1a49140f48fc8a1cf1a5c08686ab175a1a4c63481070d3240b435185d30d5a42ec3488c770aa63e7c873861b21d61a3c304860b17aa45c48de86a502c2412c8b68c2704363f247068cf922922e941b48e0f1ead45b6349906303da44947be866f204e39c48b69012a09731a43488bd5175a46f43528697021a1aac34981070d32174c35690bb18ee154c7cf90e70c12182c070904b0436418c0f691251efa19bc8139194a09743ac34780550ba6041c34c86ad1f92383466f904a9c1b38343564fdf8d2e04343558bad0d2631a408386990d2a1a442e986090c162f547ef85530af20f1c85a91ab20963fc432490909fbf04ac34b810d0d562eb43498c69020e1a6434a902d0d2243ac34785d30c122f5485d8fdf0c0a17f45dd904d209e0f7c75a8d7b1d3234447c386a518ae0c6c1908dd71d9e10141fa8e3b23520ef46da4ecf8d460584589918b1a7e45146fc8ece9d331a542e9904f07be1aac34c842118163a8474c8d371fca18842a4836d06d23aa47b7504d9c8e41345d24fdf82561a5c08686ab175a1a4c63481070d3240b435185d30c12182c7cf81bf037242d47bb904b0c463f7c61190c9182242442b88ff09fbf37dc60782bf1ccd46466d48214a3f747ec8c886929fe31714324866e98133a140958e9a97ab1a5c08686ab18d218245d68693067e041c34c8bd50d2a30247f88571229647447ef4c09975a1a4c19f86ab219215241b58c11080619248894ff18d2e043463481070d2a174c7f88c090d593fc63558bad1fe21812604c697021a1aac34a85d30cde2eb43498c69020e1a6481686a30c120cfc5ea8c5f22e24244316854906d60d8c7588c11080a100c8898ebb07f6391c7ab8f1f1cba3a143028d7b18123a647b083991b6d42463558bad0d2642d47bb904b19e644fc5f9812b056a36ac3024c6998d2043434b4be18ce619ac5e58be098d31a446348699020e1a5a634c69718d22eb434986ab1b221a8c6d78f9f21321524623909106d6452c72d91691f35396e72d90cd19c142463558dbd2122113c6348daf175a1a4c6c886a31f3e42642a4854f080a0db48668b96a1231aac6348daf1b7a2eb43498d910d463e7c84c90910d5a311c08391cf0a92153c8868e471f36396c742812b0d363a6c7468c11201e4734611902119f219ac6818e1e9f371aac84886ad18d22eb43498d910d4636bc7cf9099239e37040a08f9b0ba61a527cdc5490a9e3e7c3358677230e3ac41098e1f1f36308c6088b850c9a1a3c715869aa21b1a4c7cf90990a92153c201840905fe0db418383f520423df4887866b0cee2f9c34d8eb1238e304409591070d4a40642fb8fd098d3023c34b86930d2a174c0a18d010d563644351810718d21a646d78dbd21d63704886909120ae3e7c2a7868f21761ab460091bd0d4a34146eb8161043637e458c85711d6630446da8c23162648548598cb9184e19cc0728c0d1e5233a462b9146963346f43528d050d263df47a2910f0cd6409c7448eb104ae2c646614c0186d6452c600857123252e5e7be8677172e36ca779ce771de6246c4858e3d1fde32f282fd0a920bd4246355861b1b794956655925521213b3e59d8f90970b2e147678bf30b8a34ba5c2c3031d9e3f927a1cc271bed387670e8c0e968b2d14202502d8d220c2c2ab8405205a44e28bac6ad1d921ab47c88f6104f645d25d1cb3b1a7d3fc634c8ff50be21784349860b0c12186c6c48cf908123fc45d18683196a3dbc88c838706ca0d847a18b851ed538c634783e9099638c2715c697009a38aa73ac6991b1231dc1f88ff11cea2e9a5e8cbdf17a1416634e812f020e3d52748ceb31d22385a580cd01011e43f434951cda39a3522581cb031601491682092451829357677d8d5d21362502692cd250ced2ef67f386ac9c031a445d68e00980b186c304860b0c32185c8228cf30d2e18bc6238699018a33d463e860922e22eb43498c0506461a3c5de8ba5014e41625decc4d1779301634c86970c5e311c3049171180a31345de5045975a1a4c34d84951a1619148224c059c8e1a6467980c519ea31f460290ca99331a4c6c18f44a287450c34a51919002409c3ff4fc18c1615f43355103939627248cf89b0a383194c6a451ed8a1a47b26ffc1e305ad34be6d58604a3b7095c8ed5157975a455a740c1fd1d012fb66d486029a8b3c7c6f950af981e45148574d099a121a546748d4517da34ba857c0d3215d33f667e8698a1931aac85a8fdf0c92412a623cc470d5a1a445d68693078a2ef472690c8988f311c34a4fd59faa3dda79cc6910d56155c79c8f88a2970cfc8a550bf8bfa2eec302518b8616462a7c2c165037e309a8aec691063646a48ae4c478d222eb434983c5097e334c0838699188e1a8c7c290bf1bfe1a443558553216a2eb434983c5097e458c34791c122063ddc22d84571e5a2e942048c5f067e0d147ab8c110ad644cc7e091909bff1a445d68693078a334c083869902a23e1425f91630d1e42fc2e990bb1c3a37fc64c8e4701be2e9422b83fb1eee3e7c90190991f823b2a6ffcc5f228a2e4c6ff4c998d222eb434983c5097e326434d85d31eae033c7059063234a387c6ec91a30d222eb43498345067e) (q (ReplayFast.packedGroup 6 0x45cc6408696a2e71a54723814902a6053c8b98e951aa637646d892630d4536c60a98db115d63ada931c14f02a6052472391731d2a1a546a9926319ce0f8c3474ce78d2a37642e9867719ce1a6c5d686931c8e1a5c34891bb078a34947f48fcc9a4b1a542e986ab223634945c88fba9f9b2eb43498cef19da3a240df8fcd05a638ac7345263829e054c0a48e4722e63a5434a85d31aa619dc6ec8bad0d26484c1f1868f0d2e2eb434983cb19ce1a6c9318b251652033c69d8f111ef9498e67386ab24c6334489e820d1cd209dc02a8d549aa7053c0a981491c8e45cc74a869b0d2a174c3558bad22e2354c71f86971be6317c34c80cf0d223804648900b1c9a46f479c868f0d5a1a9435180551fd22e4c9318fd497272e4c70e4e958d361a542e986ab175a1a4c2be85711d2a355c62f8b2d1f3e1a447008f2d23561a6472c8e3f1a2a369c06286969c7f45c46264d579f3e355a8b9ce470292054c0a791731c7e3c8c7018d5722ae418c10b8b33175a1a4c2bf86a50d56391c5968c91233212543568b931bee3f1457f8d1522e237ca791d1730d2a174c3558e4702a6053c6ab8f231c06324462f8bad0d2612d424a91bd1e8a3df435686a5064611dc5c9868f0cde33b434b8b3322893c8e62f85d3175a1a4c909849309223c8c23b86770c161a4c1e58f3f1e5a2de464c850917ca447a71fd1731c8e054c0a786971c7e380c5d6869317ae1ab490986950ba63a546ab8bad0d26317c8aa8f23064611dc347866f1bf233b410e4e3f82a61aac34a85d31d2a45cc723814f1c0608541098b611c7e1a946c881ed03ce354c62e8df30d5a2bfc6fb4e3f8d561a542e98b61175a1a4c7238e3f1aa6182c6f98c5f165e2bfc8de920b1bee12d47698e8c9c071a542e98da90bf93a565d686931fd2424a8b9c6ab175a1a4c34a814902a6053c7cf869707c60f7c1f2868f24c645cc7418e951c06426435151738ba645c48b98b611b82084c6d58da90bfd3a5672386910d2615242a783c523e2443a847c5c50bfa18146d48c07211d4476603866ea11f424c3374eab9d56423a65bd04f0c092cfe4f58b3f13aa32da7fdcffb1b69349e43c8d2710f5440e4db9102a333123c8cc51bf8d3612a47104f1b88463c6a68ecd1d0d2937761cb8ddc9c97042472551fb978247ea8f1c5790cd5364683181ed0cd53c8e5d686930af23c8a649c6ad0bea099a6e1c69b1b86324a644c68f0d4613246444ba997523622816d02d0d5537765f18ddc9c97090c72550afa15e1a5a60dc3c318353c4e78986aa95f72bec3554e819d021ab28a3d1470d293a2e74586aaa30b078c8c2503f97d240fa7f9c5d51fe534567cf8d14a2ab2eb48aa51fb978a47ea8afcbff22bd423634a869b174239f4208839d211931de356812f16461a5c8b88c770afe15e42be857120c62eb47f486911b221a4435686a51822452c7468c231b8a371c3518c5702c2382c7988f431f3e082c0df92151692336c0e291e29e873d0c10d4d9198ee15e42bf86a518d21ab409786971fd2418c2a48d911e5a0d745ef8f7722a609fc8cb8da7237e086a6c8c5490d2a1ab434b865d22e215fc3528c5f07460e6c8ec91470c3e391c7bb8f5922a609fc06490311bee401c2f786049f1b454c6fb4c618d4626fc89b8c6096472c8c3488ea90d2e31a47c686a31b2244746408f549f1b2c8c6808ea90d2e31a47c68f55190236ba7c6cc771d0a15fc3528579032e1a442be857120c636bc31f81c504363fac34c81271e2e3e3434d8ed31822452c74a8f2c9fd73fac348511d98ee1a44680857d0ae218fc88e86ad025e1a647f5c623229646aa88ece850d2234042be85710c32186c608914b0d323e24093911c964731a47a6815d1d0a3242754cea90d46155c3484ea99f3e1a5c63b857f20c6406c7548b230d2a39fc5adcc570d4a065c744832316b61a3c0b080a520a6304c8908feb18d5447678b8e9496471a547548c771f3e406c34b8b231cfd2ef60958bbc964715fc352819718ae0c8c34781611e5200942014f299e5234fa754cc770afa15c47cf909923a23044348914b2036340434b8c69175a391c7548b231d660da488e8bf906a21a6462b90270d1e1a542108cf520c615fc352819702c2366434b8b591eaa320466b4cf59d0a33d47c74b598d2e15fc5a88b59199e488c6a84cd78d32370466b8d76a04f31dc348857122962eb45fc83230d292c8e63b85710d22452c84c8d011b6a0c0c7238c770ae215fc3528691229615e483181970436426404a808b1a021a5c634857d175a1a3c0b0802518d634fc5b18b231e52315c0178dc70d2a3a34813869b172a42c46a88d7322e62d4c5748c130d5e02bc0948f92972b37e475a86ac9e531a3c2bf8f289d53391c2b88691229615f46088f9f213234042bf86a5032e3aa45ca8c571b6a0bcc3478161004a34fc794d2231e5131de5d68692a04b0fc48128cf89ca7100c8428e5297ab3ac416b4c698d2e04343558c690c12182c0838699175a1a4c3488bd50d2a174c81686a318ee3f7c34d8e992176452485a8f77241e44fa8a4c693078e34047cf854906da426474691491dee33bc7b64e998d361aac34986990d2a174c304860b0d2230fc8878e8d0cba3e0c74c860498ef1a5c08686ab18d2182430581070d321a443568c770c363aec8738e8519fa39d47144ebb8d2e) (ReplayFast.packedGroup 6 0x43f62028ba52315449689e90bf1ed93f8e65b8db11fc536166c2869c9fb735647ed86ac9c9f17447274d4d83ce35348924d639ac643f25ebcd390d21447e6928df301f23dc25f2c6950ba63a4a7e8c5e91fa1470634d90bf2381326634c91a91cb92ec659d9144973344f46084b7b8d36100c2048b7b1732442c7ba51b5857646d46094b9997322ec43584f658bd63d943015199825e416a599c61b227e3e64356509da0b63a142e98f2318323dc484e919c9c071a5c6f98cdd0d8a3a4c3474f238d2e3334749868e9a2b2c943474b2d884211fc7b64ccda2e246b66928c499e3e3e928ddd1bb189246b2834d06923592eb65d68ccca11f423c8d64e959d2a46b25fecbfd23592e1e5d68b872359354e8dd8d52a28345048d64cd5975a33528bed17d235949568dd92549fd73fac8d64b45968a46b2794cf2923593ace75991aca11b42348d64d819b0246b25adcb5b235938c671891aca05b40b48d64bf9975a2fe2779d1bb1de5302660491aca3c7478c8d64e919d2246b2683cd072359452e8a591ac98a7314c8d64bc3975a2f0a88dcbad2235306e60d91aca2bb45748d65165a2ca46b2688cd11235945e68bc91ac9f833f048d650d5975a43526b2cbad1ac937766ee91ac9a7734ec8d65239a37648e2655d1bb195532be8dd8caea40f481c8d64b6996d246b287bd0f7235935be6b791aca37b2eb48de4d6da37635b28e5cbad239546a68d491aca24b2eb48924e9b9d3646b289cd139235940ee5d6903a9aaf2da48d6513fa27e46b26b3cbad1acd443e5d6910ea07340e48d65111a22246b27a2cbad1e89426e84d91aca08f2eb48235093a12646b284cd099235940a681491aca0172eb48055011a02246b280cd019235943c68dd90f09caf46ec72b4edda3763b7276bd1bb1dad3b668dd8ed898cf319c8d64e4f9c9e46b2749ce9323593a2674491ac995332a48d64e8d9d1a46b26efcddf2359364e5d68d929b172eb46c54d879b0e46b26c1cd83235938766c091ac9a9f2eb46a74fd5864246b279cc31f2359324618d91ac9efb2eb47be4d0f9a1e46b27b6cbad1ed9380619591ac9c7f15f48d64d558aea46b289ec571235933462bf91ac965315e48d64b25864646b2734c3c3235938ae1de91ac9ccf0e8c8d64db1868a46b263bc3c7235931361cf91ac980b0f148d64fbb8e2246b265bc33f235943361a191aca08b2eb40334b91871646b2895c37d235942be1ca91ac99cb0e648d64dc1871a46b2726c39d2359480e1cb91ac9e430e6c8d650bf871246b25c5c3812359371e5d68dc69e8f2eb47a34ec1975a3d128b1c5792359489e3488e171b6934966a28696a3e71a4418591f2a35f46b45d68bc5235d2e3e5c791ac9d5346b434a85d7065639fa5b0cb410805311e623869ca2af3c7c66e50fd997a32fc45e8ed51ac13f360648f589a7346b469c86971f9a32043554fcd8d2e32045d691ad1f9a45c487e85570d46455c1e286950ba635745b08ea905a63a246924de7819233727e6d1ad0d2e3f341e284bf1bce455c87e85570d46489c34a85d322c63b045c58605217e1a3c79086ad24063932790cbad235a155c3518eb10ba63e7c34b86851e423aa46928dc119da0cac7448cdb1d02339484a86a504aa08041328257215e304a5c5d1ad21fa155c35192270d2e3f341e284bf22ae174c6ae91631d82181485f86090d1e39343568f21975a2ed430485531f3e3c848278b8b1d06418c8954e4da35a174c87e854f0a920f147268cdf172241125e8cbad17a23cb287ed1ad078a334c34b8c810d5643f47238daf219a182465b50fda35a1a5c7e69157078a320487e86ab0d1e3eec86684bf1b5e3ddc6f3860b0d2a30143568c4d18ee35446f58db11bf2399c34c4c7797262f7c8f88f2c989b46b486685711fd61a646268c770d353eee34b8c8122e236ba5c8cc0b0d312f2e12b8c129a33058412b80a71a31455e8d691571a712f6e5d68db517b640ec5e58f44a2772eb489d4fcd821a311a8ddcbad103146b65d68692a007400c8d64d4b9a961a52673c12720b53cae0b08f2a95d7043434b526386aa3de2713c1ed1c4d3e8e12380bd1f46030a6d8ce71056a19ba915c3512455376633386ad24821a6a5eece8517b935e68a98fc898171a5c0838deb0d8a39ba66accd50d252e7e679827f1eed2e4e34d8bad23e2443a591c69d02563d52901c6ab0c12480c59186050cf219da705c1971c16079c5c94eab9d561a8a8f6cdeb1be63c7c7b84d53913238f491c521382164392896cdc5210a37c26c8cc810d5a04bc0838f4a97fb3e7c8dc91389cfb1a541ef8e7ca363356452e91b0a2fb45f472786050c122ff2834c39520d135762e98b230cd5312662492391ac23c3c7828d5ca3e73cfc8f98db4a28345043484b179aee2c5c6d3505ba0b605725eccbd91b5d320e3488c3f19053c868b88eaf06d6100a8b9cd011e7d416e8ab8f4aa343418c8d0509d9e963a14095909d0d5a409434c5157a2ae1a528c3d187032e416a8abd15722e6174c5d6869302a610247c58d811e421a946c88f9f225a1aac6d78609196d36462e982131b22484c7508604a427182434b8c810d55455e8b985d322ae100c5d68693242610245d88d53079641442fe91ed0c0a142435286911716317c7c58b9f23161a5c6058d791a6d354e2ca8eb69d2b0e8c2e98e7ea2e7))) (q (ReplayFast.packedGroup 6 0x1b143474d938ca61a5c6238695217e34e43528bc1178a443c6c98f47226a47c43478c57192240cc8188e47081e12ac2018df11d461a8c278819723c93c467888d011a721a948b886910d56471c7a84f1197822f14788913d221d3c46788869722e23e043568653217e40cc348869520e610846b24f118d2e311c788917120e61a427c0c69717ae1a747c080c51a6e340476e868f18161a5c6239171233e2f045e2913d1aca0b4c8878f111fad34de34e8c4719cd3e0634b86951f02105c2088bd717822f148c78d01227a35948878421084a1a44201836b1a6e181276ec695217e33543484eed98be1b147764d9597ae36b434e4f818c9a3e027ebc6951a721a9434881ed1d123f5a7c0d0bf0d2e311c34a90331f022f5c34e8bc1178a44f48cd910f1e22174c7c54c47820e04246234d0fa17e3db269ccd390d3a1a547008bc51792343c2ef8d950d3633d43484d959b2a1a5a866d0cd18161a3a69ccd390d21449e8b88e6e99eb42fc67a522197ae1a7408386ab04da3ee26d6c6ad025e36b26cacbd7018a3b440838d011b2a3b02625cf4b1a02369476050c38d2e09b46055255911e495286ac88f112d41ce201836b1ea133d67008bc51792343c5e08cf51f763db27a6c26d0d5548560cb9214a3a3474431f4f8f882e3e3a602cd01180a3d327c7ce85091a3e3c328907299a71a446698c0518d21a72669cc6919a53c565eb869d18d23c526a5ce470d2238046a590f318be36c465b90d5178a188c8aa8401218543ce61f91ca9e2b2f5c7aa50378c6642e28f0c69b082e192c7c14c6f9c0233447a34fb397ea3ecc6374d4b86b20d3c8e58db119e9422e8458c150bc617946b7508b8bd617b46b7c3552352361c6e34b7f86023c6a931c6631c9a3e0271dc6991c76498c3584bb9912e22ca812d0250d593d8e5f18dc69e4b3c947b18bb916fe442a748d0af1f0135761f883fb20813aae34b826d021647c46a190ff1b8a45140638eaaa33f319c34a4cbb97ce3df2824c30b20913ba67748cbb233e26e282ace8d1b8d319e34b90b9a172319c82a8d5d0d55478e1058cdaa0ab2f5c63390550d5a1a448f190590d31478e2e990b923c62f5c0868c6720aa1ab46c2869b0cd638fc74886730c96418c6b78bfd0bfa18146d48bbb225e086c6808205238a0bfc183908b18ae3e1c6a5847323c141562e9866b1ade2f5c63390550d363a9c34c86730c824714845924d18ae451a849c30b080941268f99141229547165a08402a1732f5c34e4eed9a2a371a633cc670d2d48a6914869098cf174c3398e710cd638fc89e906318ce297477686ab19021a740868abb1ade1a9456486910fe248a46528caf2172471465b90cd1cce3c844818fdb0d1e20048a98c1719564124849821b028e40dc71e8d531b2a3c7c78a89191b4a43cc3568c4b01a63e32879c5d30cd61a4471f867321e619f43024c4b990225dc6528caf182e32ac62588b32442244462a8d5b1dde30dc91c868f0d4a1ab472a8f8d1942449c0678edd0d3624fc6608ed51ad6243476b8c3d111e39dc65f8d1f1db2242c61d8f051e0e42944dd8f011dd232b473d89b723cd369662f8e831cfd479e3568c8112ee27b4137902f111e3b647828efb23ce2a747714f158d56320434e810d1e2a03140638da50d3647ac3024d959e2239fa81bc5d3206e39fa824c5d30cd64714733913d1dda1aac640869d0d22452c3398e71021a46e40e286a322821a64824820b1b2a415434d80c51e2239fa8e2ceed0d56174c3358691238a45cc82486991d662ff2824cc810d3a174c08690491e9545ce8dc8f9f22e547166b786a51dda1aac640869d0ba6319c85c866b20c61a443398e711c7e44f40869093238a086c680814707be0f8c1f2868f22a640dc8f992270d46422c86f907d18ae09143568f871b8e3e3423f90d91bd940de34c90370192470a85ccda90bf945368a690b8a38b3bb435585d30cd635bc828908b080540de34c85d31bee1ab482a869b018a40da845d0630d4a1a448dc83030616437c34786a32422090c0b08b13048a414c8454eed9ade3bb42e98c670cd619cc831913d0bfa18147f48c0717761a5c8e28bf116c22e3459a90431d1636bc6de8bd907ca1ab47cf8be1081235d48e482130436113c22f83f92032340434882051fc630745c34b3596c21a942e98fe9227a418c7e08c6923721a44849821b21be43ac1858d01053e1a3c351909502c22c4c69f8b351d2a46ac6418c231bee303c3568b43249a41447984e959d5e3a528e2c69917e3174c3398605180e3bb4738904917e233a420190511ade1a947f4866b227a418c7e08c690d22416c87591c51be234043478f9f0a920dac351902902c244846e38b5b1e512fc63028bf117d2337c5fd8dab1b7e1ab28e2d0eb0d1e3bb42e990490ce618146038e710cd644f47e08c691ade1a946d7863f22a633cc5fd867919b633a43568d9103fa3e3468080c91d2a471267ace0121a9358e48d80fb1231342634a8e011a113bb65eb869c9a3f347c77689411e12358c4854cff9bee33fa6e4c87b10f2349c6e44afb8d56071457d50278c9244f4336507b981e451483d50c3a1861c547b750c3977e041c861846ea317315c700918b0d4931ae229845b1d353b4e1818402a117422c79451558d2236c470b91552295482e34892270a9e3cfa8aac5492271) (q (ReplayFast.packedGroup 6 0x42a28dccc670d2e2f5c34e826d0ba62bac8f891351c8e3c7c6f88409080646e41b0860517fe42747428e9d0d3643345de4e9d8d46391c7548e7f1f963a745ad509d98ce1a5c5eb869d04da2bac8f88e471be2100c8dc8f98a15b39747f38cf30d5a0ad48564f998d46391c5eb85d31d5239fc80d8b5a99031a5c5eb869d15d609b47d290fea06f3e0434c4dd9a09e1812633cc671bb21a6c34b903719021a747cc91710c161a442e9909d1da243346808cbaa13b320434e8f990c12182c31785d322e21a5c81b810d213a18146808cbb210a413a65dc6911e5a46ac7598cbb0cdd37662e990f71bb2320434e8f990d22467c7e086090c5e490430286ad209e10048be8bbf0e2a44626ecc697206e44e43488c6719021a747cc8eb30c12182c70b84051aba33e4324866e9903320434b4f999f321a643488c6722e2302c875868e9f333e6434d86ad233e174c6ec8c5c9f333e64348829d03823e7c34c8bd70d3a042c7c0812f246a176c2e491b918ce44e4202860b18da480291ac69b17ae1a7434c812f1f320a7434b9235041649046c85235a33e182430292351ce219bc846925323fd34466688d111c3a19bc23f8b2d1f7631ba7ccc69b0ba6467c5f28fc11cfa18bc34786971f321ab43228c5d1a1e45e462290630d4a38448308d7904353e662e9869922fb2f5c34e812f04fe1a5c5f2868f233e18248b88e7d02164904302917d209e35ec3528e471f223e346fc8fcca3c31a6c32591e11c9a19ba78cce3f0c22131478c4fbf9f7e1a5a896c6971f7f3efc0e286a30d222f5c136869d15d6174c8dc912d1f32466480a86991c06398c5a08f1f233944b67df91b904da2f5c34e8aeb038a1a8c3488f9f1a02398c8428f3ea46b48d466d51e59f7e071435182a1054a479434d8bd71f32340489651e58d2e2f5c8f286991f7e0a9415081c50d46463c680912da25a1a428f2cbd70d3a3efc0e286a3054a1a448f28d0123363e648498e631a3a2f1c8dc8bfd07f611341f291cd1b9d47967df81c50d460a9415091849b1733546c58dc70d1e1a9462b91e4a39b47348b090af19ca325a7dfc69717ae1a743558f9f18d2174c7628daf0c0a3efc7bb86670c16182432f8681227e1a6484f8d15041e1a6c7fc8fcaa27f33cc34e913f166604ac15a91e2a203077c88051858d2237c48428dc4a0b72f3482d51e9964a173c8f44dcf9a16373c7c34d0f8c8a481a5e5ccf52296472a80dd0630ba633b46254d4d83ba35327fcc69717ae463c6808e471ff2317c80d91bd0d49406e0978697188e2f5c8c78d0120361a8c7238ff91bd61a6c6f980c9018e2f2c6879185169a317c5938ec11b8e382460792151852449a704c2b30cd218146fb8e08964f04bc34b8c4717ae463c680901b0d46391c7fc8deb0d3637cc06480c71796343c8c28c5f084e2c9c6078eb51d012c9e3518173164e1a8c0dc90051a69461662f9185181e30a46b3868f23961a940b092151e5a1a945eb85d31aaa315c2fe8dcd04ae495a6aacc4b1aaa40ea8e5ce012395359e6078c29164a359c8e592150d49343e02a868f1b361a425e5c6971c8e311c6f980c701923fe462f8bd7231e3404146828b230a2f2c6075185a30a343a5e5c0550d1e366c3485185856646145e582d6a037406c62f869717ae463c6808dc4a0371a5c80d8c471c8e3b0a893cd551d19339e6d48dfc9a1f46f43524f67982a342c7b34f639ec63b028ebd1d7004a1a8a833cd3f20a6419a861c5d30ced345634e8c0b1a2a39be34e86971da239bc6808c5f1d813e067c090c30d1d3e0634b8c470d2a2f5c34e8f81227a2c94687869b19ce34047608c5f224e42e2861cf810d2e2f5c34e869521861a6c60591712171430e34a85d32185343e85f913d1a1e3d1c7dd8690a1873e0487b4d938d2a3c442e98d929f0344f434b8f8121861a6c850826d1a721a940f691c10d214286861869b1f021a5c1368c4717ae30ac35690a11a023b743478e4b228a33747228697188e430c34d8f8117ae1ab48508d011dba1a3c69c91530d49392e89e8697188e430c34d8f8117ae1ab48508d011dba1a3c348826d178a2f0434a910f23e2029c75790bf1e22031c13f8c2b1be21a8c7258c1305623652861cf810d2e09b46238bd70d3a1a548618ce71cde1a3c6808c5f164a3bb45f18ec09ddb1a5c623869517ae1a747c0826d1bd639bc6738d011dd93dae8cf85d322e2380a7c0c6971f021a6c0628c470d2a3dac8cf913d0ba645c43378be71e213dae34b8c4717ae1a7434a8f810d363dac3568d37024e03146158b23056a460457b8da1163a37045798b0b0ba62cc47238f8b017a030464a904515fa2c0c737827524760a2c5b5810496631a5c6238bd70d3a3e0434d8127018a3dac35682b51b4230ac6428df316622bf4607828d1b593dae89e8697188e2f5c34e8f810d363dac093905b1a021a445eb869d0d2a190c80586770d1e45c46054b9da27a190c3374d9b87c6366a7b5c5d30d293e0634a8f810ba643da788c69719ba37cc62f86c51a2a3db27c0cd390d4a3e043568f1103da1a4489e91c09b271a5434b8cdd1be6391c7768c4d1cfd47063298697188e1a5485f8bc1178a47048878f471b2644d48f88c911ed640cc8188e470b122e742078ea30805470634b8c4717ae1a7434a8d0123363eec67391c120623db46928cdd164a) (ReplayFast.packedGroup 6 0x33c34c8ec9220e3ddc7cf855322a248c280dd01b19de1a6c169869516f21a948ed901d17ca1a3c7788696a0371a6c7c682b505a61a5c71b8d851afa406c8728f5315ee0bbc5a88fa2a03738dc6be820b1d79408e8118d7a9de303340528df296f31a5c5bc8e1c9ec33c1477d4b79a03a1a446cd868f16f209dc02a8e8296f3175c75a86ad056a3e341f283df1c8e1a446cd868f16f23d846bd8604981330247784bd797ae406a82dd05b1de146ee7788bd702a92f765ee8ef09cdf2f5c7374d1597ae3452634cc691de1312e5eb8c4a9a97352c7784bcd979a3bc26c2cbd71b092bee57d8ef097ab2f547784bb9977246ea753cbd71d4d41665eb90589817302c7784fe997ae3a9a580cb011de140766348ef0a31f2f5c8c74cad977232b2575caeb203947ae8f58ef0a05740ac7784d6d977235b28cdd19b1de135f65eb8d7c9d0b3a147785075a0ea3bc278bcf171de143c65dc90f099432bac6504efb97723bea758ceb11de1357e6af8ef09f1b04ac7784c3f829a3bc25ffc0951de141a60a38ef0976704bc7784f5597ae3d527a5cbd71e953e160f482771f0934ee778812b040234ec6fb4ee19c023b842008e7e9ed315243118f7697eb3efc6dd4b899e9a1a5a640c5490c463d3a7f3c61b1eed36f630d8f76a25f44bc75e4c6798ce36f27bbcc671eed36be6338dae9e9f319c7a74ba9850a1aaa677c27b0d5544be13e86aa9c4f06ec3554ed184fe1aaa657c2450d553ece778810b0d5538de71b8ef0a41707043554fa19ce23e8283dd07b0d2d373e6e78694a05b319c8165155a2aa482a5edcbdb1e7d37766ee8690a2a307dc8a84bd397a63eca8f4d1e90d2932367388c8c96232d5c5884c37817e02f268dcaeb1a353bbe5dc8eef186d32966528cae9c5b38b46574aed95da32ba775cbb91dd5491e5dc9246a4672ee4919521b9772486a589cb130d2147b606080bc9f1f11c472e522da45a3052781cbb91e054176633905ca487029c9214c85814a031c64251b98c16443a575cab918ce2aea8a8c27722a12de66fb8df9019e32128c6c1ed032e086a69dc0cf1a7548b6254922ca4273bc4355827f24252ee65eb89769de32f5c34e511d8b8a44743024c3d8c16467a5b4c64516d13bae7758c3c9dbf32cc76f89111ab63bc448d890d1c7a3be44418bb89f472d7c5908fa29d83109c7604dff8d4a37fc0f1918ca2171a6c6a48f7522564044885840d16f23dca604ce85025e30247f1505fa0be380a788cf1f08f23c42633c6950d22319c34b8bd70d3a09b457591b91f1e1ab42e991ed1d6a1a6c34b8bd70d3a466c73f90af0c8a44146c951eda3da3b446f886a29da33e3c3568c670d2e2f5c34e85d315d646e430285fd1b5247b46808ed120b6466c63b81c51c4e44bc6778ba91fce3c7c6408d9b0d1d2ea62f985f10d3239a4715836706aa18fc3588f8b17522e245fa8f68a3db319c8dc8d010d2e2f5c768869d15d6416c13685d31f1e1ab48cd8e471a4a47b47f383670c0a18fc2f0915e9f1f3e3c5eb869d0ba62bac8dc8d011afa1a6c7c5841717653e3e633869717ae1a7413685d315d646e46808d7d0d363d2c8cd8e471a4a2ecc5f58bef1f1e41a48604bb398ce1a5c5eb869d15d646e46808d7d0d36463c34c919b18ee09b42e98d1d1c061a8c78f8e27207e34243525197a42237f28dcd1b918ce1a5c5eb869d04da174c5759197176646847498e7d0d1e32045ff8699018e30fc7548e7f0d4a315c7c686051b123fa461691850d4644840b090669f1b46e48cb8c670d2e2f5c34e826d0ba63a4c3478bff0d3230fc75486a51902032457586ad025e09fc7c691851d023e647554c3f98ce1a5c5eb869d04da174c5758e471d6a3a0c3568df9025e09fc7408eab855e2dcc7554bff98ce2ecc34b8bd70d3a09b42e98e930d1e320473e91b92342465c5758bff07ca3ad47419185187e1ab457f86a323961a940b081971e86154c80b8f2d211618125ffc5d317fe3ae63028bbb0bf92ffe63386970ba646e45d98e930d1e320478f8bff1a323e2c2078e7f1faa324475486a51ade3ae491786311e593ae62538eb8a45f1ab47ea8f1f17ae1a7464c846f019240447c6922e9a333e2c2078e7f1faa181425485f10c3619146b78d49202211ba5ffc69718ce2ecc5eb869d04da174c749868f19023c7c8dc8c0b019a033c34c8bff1a323ad425485f10be6186c64c8e7e97671a6c633869704da2f5c34e8aeb176637ac87f8d4315fe2ffc2e991b9019a346434c85f30be230fc5c391a917f12e1e633869723721a6c1368bd70d3a2bac5d98deb1a4a43fc6a18aff17fe174c0668d191d6a1a6430d85f30be236d472e830705fe12c45c34d198d2e319c5eb869d15d609b4356812b230a1a8c8de8e930d4a1a3c68c8f8d22e92ffe2e9860497671a6c2e986051c8e100c34b8e472372465c6338bd70d3a09b42e98aeb06160c0c18382ff0d461a3c8908c811816029405386c5174a3c7c34c8bb317fe3e2c75091f91e5a42b431985fd1eb636a45dd81671a7e36345b1829b236a330c2588b86a3f3319c34b826d17ae1a74181868f18161a6464080cf06161a8c17f830723720da41a991f9212a42a43568df722e942a6633869704da2f5c34e8c0b21521a628fcd06323f2429c7be4bff86061a3c5d2869907e23c7c742812b179a1ab472e8d8906d2)))) (q (q (ReplayFast.packedGroup 6 0x3240638bd7230a1a8c7c290230d5a3ad42558e7f1b060bfc20150239f7e408c3428df72462401c2a98b9ea1ab2bb46e4888321a93aa66b78699188e0b4c754866319ca39348188d9299cb339480d86950baa35bc34c8c4705a63e1c73f84171c8e33a46f98c2f018e40c48ed9203237a1a92754c6950baa3a4c3478d6f0d32311c1698ea91cfe2eb41f28d01231e388c3564ea9a03617546b78699188e0b4c75486951d261a3c5f58bef0c963f2c7238d2518164302754c6951c021a9412b82551ade1a6462382d31d52391c6748df3185e438a754c5d50bfa18145dd86951c021a9412b8ce520363a4c3478d6f0d32311c1698f8b18163c4475491eb225611fc7ea8c9116f52df662390d11f3e10245be8f3ca3d7311c6c98d49018e47aa754c5d51d261a3c6b78699188e0b4c75490af1f4a37ca857c695203617547c5840f192217f43028bbb22563a8c8578e010d4a35bc34c8f81018e476c64b8ba89d53364c7be80f71a023d2a672d01b0d2a1754749868f1ade1a646238f8105a6317c6d28ce5226a452c9218c851c0240c435291db1d52197c8f591d117513aa667991eba3d618126b7c2d31ade38dc7548b4524593aa680d86951d521a942ea8cf91f16105c6b78e371d261a3c16984a91fe61ab45db91f0a45b0b4c80d8d6f1c6e33e42ea8f8b1e3e48b460c8e5d06c2100a78fcf1f08f2364a7f9d01b0d2a3aa435285d519f23e2c20b8ff31ade38dc749868f04ae0954169919b095211c43568d931efa2edc8728d1d0d45439671b868f02c243946778c1316363dec75991d71b692ede71b82d3014a34748ed86a319de439260ccea90d4a406c34a85d519f23e2c20b8d6f1c6e48b4749868f05a6306472e8bb7014a34748ed86a31c5e43425dbd01b0d2a3aa435285d519f23e2c6b78e371d261a3c1698d51009a01545db847f0cc619147be91110d5a34047df8cfe976f406c34a85d505a635bc71b8cf906b239fc7b88bb71d1a393430890c2976f3acc7be4f719a0242bc6a28f4a99f335bc71b922d20360b4c7238d25168a33e41fa84a51ee133e616986951ade38dc8428b4507ca48b480d85d51cfa33e45f784170c9647d46e74b4599e6439475e86a31f3e0c2c5a251f59c8e34948d491f50bc62edc30151a9a35232648cd8ffa99f31a546b78e3705a6391c692908507ca48b480d85d519d233e47b9915d1ede3d948d4515d97f618127b9c69507ca33e47238d251f0e41ac60c8f7319e60d541a990e51d7a1a8c7cf8c1b1e3541ae8cd84711b8d35be80d8695245a175475486a51cfa095c1698d6f07ca3ad435686051d7241ac8ae8c15180e3e1c6e784170c423de47bb83630a9e0d9c89d4c078d2a391c21091a91ef2301c7c18d45056a31a48838f4b1a4a47c46808ffa9ef30f946748cf90c423dbc38a8f78982b17b42f28c14a2bb3da434a912b1d1a153c7bb86211b9e30542f2915c9adf406c34a85d51d5239fc7c58c91081e35bc6418ce5217e44ac64b8eb91d45320e641901b0d2a3aa435285d51f16105c73f8fd51fe648b4749868f04ae3f8c8908c5f21fa47141b58361231602943028eb91eee113c22b90ad221544862ea901b1d5235bc16991211e3e334c6c94d6f8d2a3e2c2078e7f0d4a340471591c71d724572890c695203617547c5840f1cfe3f5475c91211ade36d2890d01b0d2a175475486a51d261a3c6e286a322420584169922d1f16320c7f18f15081e39fc7ea8c911fe6095c3788dd31d7236a46b78ea31e5a129c7cf91c71a92419c61f8ef09fc71204239866308f631a474d8f4b1fc634047be4c83a0363aa435282d319a6320c6c98d451e3e197c33186450d5a30246d78f7d1a02471a641c695203617547c5840f1cfe339485790bf22562e2c6418eb922b935166698e851b263c7c0898d48a45b406c34a85d51d521a94749868f05a6311c9168e7f1f16105c6a28ba50d8a029468e845919ba476c3518d9b1a323e048a58ce51902197c8184d199d521a9462382d320361a5491685d51d261a3c6a286c519ba03e47a58d01014a476c7c584171a3a1a8c6cd80c9174a11842288c0b0de2346479686ad1f3e45448aa4d459d521a9480d86950baa48b47c582d31d261a3c6058c471f021bc48f88d451be6354406480f9018e01547a591db1a0230bc8f98d0b0d46366c68c86ad22aa46ac796860f08c63d3a8aacf9f0aa6065c918522d988e3e0480d86950baa3aa43528e930d1e39f437882d31c8e0f948428e831a8a37cc605804d00aa03e40638f4b23b6340461791f31b9e305491686a30d5a366c8aa82ff233a117425284a71e5a360c7cf85530bc62fb49184ea9a0361a542ea82d31d52391c6a58cf51c02311c6d28df301f203ec7a58d0121e647cc91f4d4ba0361a5468483fb0baa38047c3840f082a352c35684a90bfa189c7bc850f0a0a0d4c71d4d4b85a61a5480d8ea91a123efc80e915987f6391c6a28df322b23af46a5919b207d456667991591bea0d648cd8bca9b372ea4872501b8d2a406c3568d9b07ca0f7c83e4d9b8d361a545bc86a51b361a5c71b82d31cc6100c35183030d1e3bc48ed8e2f21a1366e34a869b20361ab416985d51b363ad4302868f08121784605869920ba182467c501b8d360b4c2ea82b51f1a406c34a8b791b361a9434786f104ae40742fe86051b521a5c7018c0b1de2) (q (ReplayFast.packedGroup 6 0x38867108f1d0d3640746338daf20b63e7c2ab8d010d46463434a85570d4635bc74485d31d621ab475a91469d631a5c6b78f1d0d36155c3518bd504ee3ac42a7854922aa34ec6118b991e8d3c7634b86951e3a34943518c81203a461478e8d250d460c2c2ab8c811ade3dc471591389ee33dc46768c729c5738ac7dd85d30d46306c1858557224a475c7c38bd71e363c945e78fc29a4b1a5478e8c811ade34942e9901d23222f5e34a8e7f1f0e105c67483e51cfa1a5c6d28bd71e3e40fc20b8c4b165a2ecc7ec4d25a0c6199c5ea8dae9e3b3c7471b8696a32333b47444e279c4e3af459b91910bf93c7678e86971a4a3204835906303da077c3528d091c5e389c3518d071c621a3a684c6a50d2e34047a58c771d7a34245fa8bb305be1a6410a8da91cd238c68a286951d063602734c6a51cd238ac3478e311bd1342635686050bd23422835cd251a023d2c6b78c8105ae045c78e8c05163e466c63b906b1d6635bc6e58fbf0d29372e71786a32416389c16b86971e9617f46d4850b042e372c79b8dff1f8e2c3c5ba8fa1191a379c76982cb16ba3ea46444eb398ee34041098da90bf93c762e986949a4b349434a4f7f9efe434478e4bf59c4e44ba692cd2520c6320434b8cd10cd22fd4356906b1d661a647dc91f319aa393489a86a51ade372c6ff914d1b3e1a3c1f18e249b3f367c34b4cd59902349434b90631ade19a45fa86ad1d661a647dc8cd120d6335434791351bfe367e6cf8de6a26b36a42fe51f39cce3692759d063190235bc71f913d0cc612a475991f3226a3c8481886990952317c65b9157203d47ce8f991631e59349634b8bf50d5a349488d840f082232047888d6f0c8a402c3478bc31b623d147be91bd1faa3a2421290bf1b0d36c66b78c8105ae34942088c5f1b6247c489a8eaf2486029408e8c2f22a21a648bd84a9217e407a8a8cfb922a2379a617c2b91692304c61790411b02465a8a8d20b22a23874352511b99023c44805868f178633b40ef81e923423d1c88d8d65229611c46148de7203d2fd66408d6f17ea3efc34c8ebd21a244bc67986971a4a44048d9900b1e221a3c8a28d512486029460982b105ae33b48d08d651e8e314c7c751b39f7e418c16b8b290cd20b6410d8da90bf941ae83586949f8f084c10b920b1f8d458e5ea86a2a0d7315c640906b18be3a0c8eb506b98ae32046b7906b0d2e458c7a286691c7e3a3461491b307c60f94741868f228a440471186aca367315c8eb516398ae41ac2e98c571a4a1a5c20b91631902414474983e51d0633a434791b303da077c35291451f72389c8ac8698a367349434b8055009a39a4680912b190235bc16b91b31f3e38bc71386a3228a0c2c8518b4922b6339c793506b9a4a41ac6408d6f1b8e3db468090630cc63d2c16b86970cd2045c8828e02a2c7320434a916318be3a0c8ebc6950ba639fa6f3d1451bce303a584c68f1612398c20186a323ae3caa8b1cc7722c63d12640cc810d5a45c434b8f4d1d8a417434c4ec599021ab434a86971e9a3e0476292311a02471c3528fd11a11320634a91710d2e3d346408f81231e34046d792319ade155c2a4854f0d46452c82a91a11d1147967cf8c5f1e7d320634c91710d2a1a5c7a682771ade320471091e50ba60b546d785fd0aae153c6d486a3042648c47448d01184635946084e218aa636ba817c695152a2a4c612902f0bce0f942e780a5238a462c73f4ed38d2e03246f94d259a4a391c2e98f8a9a4b1a5c7a68d251da638846a892631e9634049108699237e1ab41598dfd228a1a3c805866924a137f63568e27225d488671082d124c63d2c68086971e9a47c48de8d511ade48842e992510d1e45145a492111bf9388634b8f4d24c63d2c8f88d011ade468416b4ed38d2e3d346b78b790d4a3b4c6f9811d03da0b5a769ce470ba63e2a931c6971e9a498c0898cdd1be61b147238ed30d1d498e7428d6f24c638847238f8b1e9219847484e219d0a1a5c7a68d511be6349457f8f751c4239c435682d7225a4404597912f181d498e74286971e9a35bc93191f11a4a3dd473891a105ad498e34b8f4d1c8e3e2c931866120163dd4624868ea4c7498c33484329b0f1a8c2fe85071b0e0c045c78b8b24a647a478c8c111f86377c6ee916517a619da6b7cd6f0d2d3ece7d98dba9adf35bc34c8c4720361a5416985d51d2639f43478ea91d0a466c5eb8e010d4a2ed46e48f8b1c8e0f948428e831be6015406391db1752366c8688f530d463e7c5b2830b1aee3cf480192531d01372645d901b0d2a3b54628909b15da35bc34c85d505a6311c7548bd71c021a9412a82571b9241e44588ef9122632c448d8d5b1dde3a4c5da90d5115a32f44878e771dd63ba454e89ed1d0a3d2c78a8af70d1e3e0423a893f2436429473d8bbb18be32dc6d8914b190a240c7ed9229111e476c63f8ba91b3632b47a986a3137e440c7d191370fe2279454989b1182e3bf44e2923913c235847738f0f1dea3c1477d8e7318c23b9473c8a6319463b8c16985d51a462fd452e8f0d1a56310468d4bbb8baa0b4c80d8d6f0d32311c7548bd70d2a10842078e010d4a2ed4648919b0c0a17f45dd8bf51c061ab406384ab23b6360c7518b7c97af1a547c38da520d52ed634a901b1d523a146b78699188e17548cd8e930d1e39f41698eb90c0a17f45da8e031b52) (ReplayFast.packedGroup 6 0x426c9238e41238a3be460b8e5721e23ba45dc890d24aa435c73b8cad2436440c61a90a513ca278473d8cc919222a4c5908c9323da0b745ff8f4aa287228c8a191229d131a545928e370ba6380c5f2868f175a3af472380a50d8a3dfc8a38d8120a230c474486a516121bbc0b08beba0ca3ee459d8699238a398c5898d3e994b1a545928e3715f6174c7018bad1d7a33cc65790d1194a2fce5f2868f235a1a542e98bf317d62fbc6188c131de2031c34d919d0d32105c3258dcf1f9612948fa4ca58d2a2c946b78e370ba6380c652869924260314356869b249a31748a390631d1132965928afb1ade2f943478e371aa21fc402a86950ba6380c57f9035175a3af46b18903117631444888d5b18aa3bbc8d68cf3195e43444478ac91c8238f48e280fb194a3b3418588831162270444b8ef9115a243465e8e7712163bac7848ee92466429473d8af918263bc4785869b127e31fc5dc909b195a30d4878910313c239444f28cc9198e3b9477a8e7914c63bfc5758c91152a2a4c7e98c250bee39541f28ca120f6481c8d84c919ade2b2418589c11ca2331c77a8ee51cf2298c77f86950ba62a747718ca10c0a3eb46488e5495f32eb45928e371d7a2f9434786950ba6380c6a88aff238a0c2c57c8b13186e2c7c7a58d01237a1a940cb81611a7e31c45d84af996261a546798bff15f22bd47a58e85223e3b843528d9702c22e8c8324c37969e2c9434a8afb238a2eb471b8ebd0ba6380c07d8d5115fe33cc6578c37189e321c7c6cb4f17ca1a3c6a88055235a1a542e986051f5a32443568f8d234e0af463a4c918d2a49342f99147192232d464c4dd7832e375a592c695164a35bc8758d0106da2eb48cf84050806423c2e9915f0c0943ae6b7919f164a153c2a490eb0d1e3adc3328ec106d6452c8ef90369d833b0488784090d36357460586989d6f2c946b78bad21d61a3c8c3862d0c12152475b8e4f0d4a05843528d6f203a181475c90eb0d1e1a5c2a785490aae154c6ec904f07be3ad460a8ea11faa497c28f8fb11f5e30445e48f8121ee323c34c91f1235130463568d6f229630446118f4320c6353488e8dc30cdd3a867c38ea1080a0dac18382ff1b8e3d8c80c8c109c9f33447278e0118de2f9c6a74b25a03a2c945808d111eed2c0634a8b010d5a35bc8cf86971cde2e747918e03018a3fac6808c3c9cdf35bc8cf86651cde3f9c34c4b019ade467c34b8d7d1a022c043478f7718162f4434c91f11b4a35745d24b258d2a380435281970d2e4074592868f235a2eb46b7919f0c162f146058699213232ec6808c77210a466c6be8f4b187a08540f386ad179a40ac6865099a03a37648f84cbb9ade467c30586950ba632ea5e2cd6f233e182430586950d2e4074592868f235a1a6c5e28e8d213247f48dc8d0123363d2c74d90391a923c5c81f51b98d3635bc3058e8d2372452c326904721ed426634a8e010d4a065c592868f02c21a5c62b8bad2132313473390091b8a37647944bc58d361a5470086a5032e2c9434781610d2e407462b8bad178a30a42e98ce920c62ca4626821b212a3cc47f58b431bcd33a634a8d6f23fa467c3048f770c3e342c6748f8a9a2335bc34a85d30d3634443528e7d1d2643dc8cf86090c161a5c8a38dcf1c8e2e4c30b861f1f821ab48a58e0b20a9355e6b78b291aae317423e84770d5a3ecc34c90111be92eb680e8697175a38ba83dd1471f16103c239847b19312e4e6b7919f0c161a6c59491fd18ee391c674861f17252eb65d6868f1bb235bc8cf86090d2a174c83d869b1a221a940b08fc117f61ab43228c5d19be418c84691d903721ba40df8d8918ae303c7b381891e612fee83d869b175a1a546ec8fc11ade174c8cf860917f647647e58b9f23c233a2705cd011c152e7e6b786950ba61a6c68886a5233e18247cf8699176649043028e7d241e2e7c6bd92071f22082c7054bfb8d2a174c7cf860517f63dda7e0cd6f0d2a174c87b8fc10d1e308c0268c111eb203247b486989bb335bc8cf86090d2a174c7238dd8975b1a5459283e3228d41ee83d8695164a0f8c8a3507b8d1e1a546058697235a3e7c0dc907b18562eb42ea8e2f187a34047f5c6991ade3f047f58f76975b06e45d6907b837e41ea5d6cc0b0d323e7c6158e2f175a2cf488b91ab1ed2452a88bcd6f0c16467a61ec6991ade35f47a586ad1d0a30f488b4b3d8d4a340463b819716792eb660586990d2e35bc2ef8cd10cde2eb4680919b1afa417c3564bad99a238042ef8bac9adf35bc78e869b1e9a1a8c710869516f21a940f68e89249e1ab42e9914717420f9483e4e219c422e22842cd0118ee084a7a6cf1d0d360c2c7108d6f0d2e3d3471b90851fd23d2c680869516f21a940f6924f0d5a398c5ed83df07ca109c9294fe99fd21a5c7108e371e9a3cfc78e869b1ade41a47318e471be6033c08882d703da077c0f486a5181e17447134fe98d2e42147108e371e9a3c7434d830b1ade3fa47aa8c050d3245046da91a1022233746f986c50d1e1a545928bf8a3430b5c8d08694a10b388471b8f4d061642142014f3f8616388434b8f4d1c6e3cfc84284029e7f154463b830b1e7d388678e869b1ade3884333869522e22de435281ed1a2a1a6492786ad0c3640b4351917117aa3dda710cf1d0d3638840f686a516f21a52710cf1d0d3638843528b790d29))) (q (ReplayFast.packedGroup 5 0x37dc5ab8b5516a23ccc5a48fc51f9a303a6fbc6ad0d322ecc71f8df7182639640638f3d18fa317c5888f589bef1ab434c8bb31b4e03246fb8b73162e3e42592cb2522e235bc8cf4b258d2e2c9471b8afb175a43446578ebd19e62f948dd8c5f0d2a35bc2e98e930d1e1b14753893f1176223c481869b21362bb476f92471daa32cc4588ef9121a2da43568fb3123239dc90d90a50fe21a647208c1724aa38f491c90d7195a440c4f28d611e1e3c1477d8c3513c233244db912f228a2b2472a8ca1009a01546fb8c5518a224447778ee9206a48447d68dd71652444480b8d569baf297410d8dd722ce2cfa5b4c9031daa223c84d8aed196622c477c890d1dbe315462889111dde491c774804d00aa40d43f885d3159231745b4921121ee418c6688e3f14ba086c35289ed245237e459b8c1715d6451465592551de640f47814ea78d2a174c749868f1d4e3bc46f9869918262fcc7c691c4a3772c9434a85d31d261a3c5f28bad1c6e3af467991bb0d363a9c7aa91ad1d063a146fa914717563eb464c51bb964a1a546b785d3175a38dc75e8cf32376340473e8b291a1e481c5e186ad0c9a3eb480b8fb324b241ec6ab86991952391c8c58f469cfb1fc434a8ed5164a2bec6b785d31cfa426c749868f17ca2a745d68e371d7a33cc65790d114ba35648cf8c5d20fa48448318cd11c7e2fa410d90950d4a47647e482e102c2315c87790530d3242dc6094d59920622ec4478aed196622c477c890d1dbe315462889111dde1a546b785d31d261a3c71b8ac90d5a39547d98d591b0a328434c8919127e390471e902f1cee491c60b88831dc6486c7748d532472429463f8d61195a3c3c4db8f6122cd46ee5928be51c6e46ea5f2cb25175a38dc75e869517ca174c3478e032286391c05286c51efe3a246c0905118622dc43528b09032e05845f58f30a2872c945d68e3721a22bec65786950ba6380c8a18be50d1e3af467991f11aa2329457f8055206a1fc45f98d6324262dbc34c5213964a2eb471b90d115f632bc34a8d6f0ba6380c8a191f1194a3af45f2868f1aa2015457f90350fe233cc5f98d6316e2484c06280f70d5a1a6c7a5924d18ba34048c3914720c639346c54b6f96de2dc45a78b251c6e2eb48688afb195e3af467991f117ca1a3c6a88bf30d2a471407d8b1306163e3457f8695164a2bec6578bad1c6e434475e8d6f0d36321c06d80dd1f4e3eac92e819702c234fc59d9145191641940fe90851f2e2e446c54d638d2a35bc2e98e031ac6240c45d914318a224446ad8c551dde2f9434791ad19e6223c60992611a4e3bc478580c704ba326c766869b127e38b434c8c9d1162) (q (ReplayFast.packedGroup 4 0x3a1e5928e869b7b36f434d86ad1f7249046b786909b7b1a447dc8dbd0aae2c943514dbd8d2a1ab46de8699188e03147b58d6f0d2136f66de8fb98d2235bc8cf8b251f7235bc32e9171161a38fc73186991f0238dc749868f18161a6c6688f4b17ba306c6a24cd19ade2c943518fb9161a45c471b860519a20c2c6808ff517e93ee634a8e630d3235bc71b85d31d261a3c592919f22e2302c7dc869b18ba1ab482c8bb31da23ecc7898f4b1896482c105820f04222bdc62b8e011bce3e4466d8b491baa3e8a586c665233d398e7318b250d45398e7318d6f164a26fc4818a9d06162c347208e3d1592223c71b8e47178e101481083fb07ea1fc48248bc9178230ac8fd8fdb204e45c45fb91f11aa22d146788e5316ce494c8d78f631f1247948128e5512820d4c8978c1f19424514771868f07c63ce445e8d6ca04f1014810902722261a52586c695164a1a8c71b8e63061634041ef83e5161a172483a869b1afa494c35650759a0238dc7a58d6f164a1a8c731830b161a41d41f1868f1c8e466c68e8f751e96044c6f99171233d3dd67ba8ccd233d347620b8d1c99e333c452e4c1b8d461a543488c1b1c9a44ac6ee8b8f1f0e2dfc73f4bf58d5a2fd489e9063164a1a8c18590490d323ecc7688f1317663e7c905821104162dcc66d8f9116be) (ReplayFast.packedGroup 2 0x34b901d1ade1a4280ed01d1f723a1c348501da03a36f47dc8c691afa467c3488b250d460c2c89c8f7719e62f7c7468f811c2e48ac34c8d5f1766369c6f884050d2a0f941ff91331a16483c8194f819f0231ac34c519f9f72182c8cf501d8d3640746becdbd0d222c943518fb91afa34048c29171233d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12002010000000000111102000000000100010002000000001000110001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12002010000000000111102000000000100010002000000001000110001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12002010000000000111102000000000100010002000000001000110001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 44, 60, 97, 112, 128, 169, 176, 180, 184, 188, 232, 241, 253, 256] 0x12002010000000000111102000000000100010002000000001000110001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)

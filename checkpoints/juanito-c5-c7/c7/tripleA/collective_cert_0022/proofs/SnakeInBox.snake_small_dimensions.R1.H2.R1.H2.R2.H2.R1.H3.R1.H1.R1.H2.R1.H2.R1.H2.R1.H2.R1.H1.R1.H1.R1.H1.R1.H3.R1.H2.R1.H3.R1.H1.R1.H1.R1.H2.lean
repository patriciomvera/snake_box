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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a626c4a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf6de625a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x124e42482)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ba2744d895) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10ce12422)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdfdb836e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x13de744e6)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc216428849)) (.fork (leaf 0x1422644b889) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x101dfc260)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x13065927a)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbcd722e2)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11862926c)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12a824)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x15226444885) (leaf 0x15069928c)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(prev h 40 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15e23c1780f)) (.fork (leaf 0x13225442815) (leaf 0x16fed85ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd0d9a244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13c848)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb7567236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x112e1e26a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xe5dc4250)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x144858)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b23244c889)) (.fork (leaf 0x1762744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108e0a264)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x134e624c2)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xc2d7e23c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11e635468)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf15db256)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x157ea854e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 2 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x9a11406805)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf8dea3d2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcd593242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x128649490)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10f617268)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14267d284)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce38c33863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x132e5e27c)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbfd7823a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11be3026e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x1546a128e)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2644b887) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfddf425e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x123816)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12d6534a4)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11c808)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x114e22442)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x129822)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14be9028a)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c2364688c9)) (.fork (leaf 0x17626c4581b) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10ae0e264)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x140850)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc6585308)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x121e3c272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x11718d) (leaf 0x15eeb6294)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 35 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 44 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(bitC h 5 1 5 (by decide)),(inc h 49 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xf7de83ce)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xcbd90240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126e46274)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11a804)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10de14426)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe0dba372)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x142854)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x103e00260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x124818)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13165b27a)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x11d88a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x119e2c26e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xecdd23a2)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x152e9e28e)) (leaf 0x1fe3dc7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 46 4 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfcdf225c)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd259d244)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12c6514a0)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb8d6a2d2)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x113e2043e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xe75c7250)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14968b288)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x109e0c264)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x136e6627e)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc458123c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe3846e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x12c828)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x14a864)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 31 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xba1340e80d)) (.fork (leaf 0x13a2644a885) (leaf 0x14f86e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfadee25c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcf597242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12964b494)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb65652c8)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11161b268)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x12621441803) (leaf 0x144e82286)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15229444885)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x106e06262)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x12589a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x133e604be)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e80c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11d633270)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf05d9256)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x156ea6290)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 1 6 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 42 4 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 31 2 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x820fc1c837)) (.fork (leaf 0x1ae2644b817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xffdf825e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd45a1340)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13d8ca)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbbd70238)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11662526c)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xe9dcc252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x13222443885) (leaf 0x14685c)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x119882)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10be10266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdedb636a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13ae6e280)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc8589310)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf55e3258)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1201c02803)) (.fork (leaf 0x1a626c4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf75e73cc)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x125e44274)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x10d613424)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe05b9370)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13ee764ea)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd65a5246)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x130e5a27a)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xbdd742e6)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13783e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xec5d1254)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14785e)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3a06c0a813)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfc5f125c)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd1d9c244)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12be50278)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xb8569236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11361f43c)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xe65c5250)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x148689288)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1422744c895)) (.fork (leaf 0x1762744d88b) (leaf 0x188709610))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10960b264)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdc5b124a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x104a07) (leaf 0x13f8ce)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc3d8023c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11f637270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xf1ddc3b6)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15aeae55a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 43 4 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11e21c07807)) (.fork (leaf 0x13225449885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xce595242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x128e4a492)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb55632c4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x110619268)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x143856)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf21d434865)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105e04262)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc0d7a2f2)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x138840)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x12b8a6)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x1488e0)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfedf625e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd3da0246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12de544a6)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbad6e238)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x115623444)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xe8dca252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x14ce9228a)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x133836)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x139e6c280)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc758730c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x122e3e272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf4de2258)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x11e22c4380f) (leaf 0x14b8e6)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 39 3 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf85e93d0)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x121892)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b8c6)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb3d60234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10e615428)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12789e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14167b284)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b634c2d853)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1318b2)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13e84c)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xbed7623a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xeddd4254)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x19226444809) (leaf 0x153ea028e)) (leaf 0x1fe3bc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 17 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc21741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f82e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xd2d9e244)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce524a2)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb9d6c2d6)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x114621440)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xe7dc8250)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14585a)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10a60d264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x137e6827e)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc4d82302)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120e3a272)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15deb4294)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 9 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 35 5 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12223c0880f)) (.fork (leaf 0x13a2644a815) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef25c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x122894)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x11b806)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x13583a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1288a0)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x14a23442883) (leaf 0x145e84286)) (leaf 0x1181fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x13a25446885)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1328b4)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1346614c0)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc1d7c23c)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x11de34466)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xf0dda256)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1576a754c)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 66 [65, 70, 82] (by decide)),(inc h 42 6 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xda19426845)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1308b0)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd4da2342)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12fe5827a)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbc571238)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11762726c)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xeadce252)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x19226444887) (leaf 0x14f69728c)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ba2844e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10c611420)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x13be70280)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120890)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x124641274)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d82a)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x14c8e8)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 36 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 45 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a62cc4a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xca58d240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x125643274)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb255d2b8)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xf21a42c849)) (.fork (leaf 0x1b22844c897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1025fd260)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1306594b0)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbd5732e4)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x118e2a26c)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12a8a4)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x19226444885) (leaf 0x150e9a28c)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x19e23c2780f)) (.fork (leaf 0x1aa2744a885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf03de)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd159b244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13c8c8)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc216428821) (leaf 0x11361f26a)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe5dc4386)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x14a23442805) (leaf 0x1448d8)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a26c4981b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x108e0a412)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb035e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x10317b) (leaf 0x13f84e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc357f2fc)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11ee36270)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf15db3b4)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x15a6ad558)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 15 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 66 [70, 82, 2] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 18 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 48 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x6a0940a805)) (.fork (leaf 0x13a2644a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf95eb3d4)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcdd94242)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x128e4a276)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4d622c2)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10fe18268)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x142e7e284)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d638c35863)) (.fork (leaf 0x3605009912c25044018) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x105603404)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc057923a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11c63126e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x12b826)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1ae2644b887) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfe5f525e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x123896)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x105177) (leaf 0x12de54278)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x11c888)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11562326a)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x1298a2)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x14c69128a)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x158880))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ae0e41a)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x1408d0)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc6d8630a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf45e13c0)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x12223c4580f) (leaf 0x14b866)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 7 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 71 [72, 69, 7] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x9211404805)) (.fork (leaf 0x1a626c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf85e925a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x121812)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13b846)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11a884)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12781e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1428d4)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x154878))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x131832)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd75a7248)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13165b4b4)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xbe57523a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11a62d26e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xed5d3254)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15369f28e)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225c49817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd259d338)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278)) (leaf 0x1e23bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb956b2d4)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11462126a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe75c738c)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x149e8c288)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x109e0c416)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13766727e)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc4581300)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf35df258)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14a8e4)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfadee3da)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x122814)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x129e4c276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb6d662ca)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x111e1c268)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x128820)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x145683286)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231444885)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x107607262)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xdadae24a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13466127c)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e88c)) (leaf 0x3483905a0ac14a28842024)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xf05d93b0)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1576a7290)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(inc h 42 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xa213424845)) (.fork (leaf 0x1422644b895) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1005f925e)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd4da2246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x12f65727a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xbbd702de)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x116e2626c)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xea5cd252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1468dc)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb0559232)) (.fork (leaf 0x1422744d88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10c611266)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13b66f280)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x120810)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13a8c4)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf5de4258)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 36 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2a04c02803)) (.fork (leaf 0x1a625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcb58f240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x126645274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb355f2bc)) (.fork (leaf 0x1ba2844e81d) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10de14266)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13f6774ec)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc21742884d)) (.fork (leaf 0x1b22644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd65a5348)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x130e5a4b2)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x11d80a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1378be)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xecdd2254)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15226448889) (leaf 0x1478de)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1a624c29813)) (.fork (leaf 0x13225c49887) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfc5f13e0)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd1d9c336)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12c651278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xb85692d0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x113e2026a)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xe6dc6250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x148e8a288)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1c236450899)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10960b414)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x10817b) (leaf 0x13666527e)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc3d802fe)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11fe38270)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xf25dd3b8)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x15b6af55c)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 15 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 38 3 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11e22c0780b)) (.fork (leaf 0x13a25449885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa5ed25c)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xced96242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x10c175) (leaf 0x12964b276)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x110e1a268)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1438d6)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x13e2744d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106605262)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x133e6027c)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc157b2f4)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1388c0)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xefdd8256)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1566a5290)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 47 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xf21d41c835)) (.fork (leaf 0x16e2644b817) (leaf 0x152874))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xff5f725e)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd45a1246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13d84a)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbb56f238)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13683c)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe95cb252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x14d69328a)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x119802)) (.fork (leaf 0x10d19b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1338b6)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc7d8830e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12363f272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf4de23c2)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x1616bb296)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 44 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x5a09406805)) (.fork (leaf 0x1a62cc49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xccd92242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x128649276)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1348b8)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x141e7c284)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ca38c32863)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x104e02262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13e8cc)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xbf57723a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11b62f26e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xee5d5254)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x153ea053e)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 37 1 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1422741081d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12f8ae)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd2d9e33a)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12d653278)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xba56d2d8)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x114e2226a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe7dc838e)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1458da)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a2334648c5)) (.fork (leaf 0x17626c4981b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10a60d418)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x13866927e)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc5d84306)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12163b272)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf3de03be)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x10e18d) (leaf 0x15e6b5294)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1aa2644a885) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd0599244)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12a64d498)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11b886)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1358ba)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xe55c3250)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x18a29442883) (leaf 0x146685286)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19a31446885)) (.fork (leaf 0x13a26c4988b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x108609264)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdb5af35c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x134e6227c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xc257d23c)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11e635270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf0dda3b2)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x157ea8290)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 15 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 66 [65, 82, 98] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19231c24847)) (.fork (leaf 0x1b22644b895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1015fb260)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd55a3344)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12fe584ae)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbc5712e0)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x117e2826c)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xeb5cf252)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x19224444885) (leaf 0x14fe9828c)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0xb155b2b4)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12266)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13be704de)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc958b240)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x108a0f) (leaf 0x124e42274)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12d8aa)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x164ec2298)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 36 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 51 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38944ce899b12d225ac4ab895912a224fc71b88e111e6240c48989231236247404084790fbd38de4ac8957133a266c46c88db010611ec3ef4e35991a38d44cc4c8d931637ec4c64e359c6a38bc7198987131225c44b98c8d124a250c71689691c63255c41589589c5b25244a94c8d92e625c448d8829123938ce7178e33125538be7178e25122938be7178c8f120938be7158e2f11e938d67138e349c57389c71588e29c4f389c71488ce9c4f389c69a8e23117222ec45888b31146223c444880d111538d671a8e2b1c5e38cc7128c8f12de25244a9896d12b2255c47188f5120a24544958943124a249c48d891d1226240c47988e111b2236c042847f0fbd38ce7198e25122d38ce7198c8f120d38ce7178e3311ed38be7158e2f11cd38ae7158e2911a138ae7138e2b117d389e69a8e27114934d644e8df5113d38d671a894912a938d671a8e2f1c6638946478e291c4e25144a38931126634d446888e711ee241c48b89291256247448a890511ea238c4678c8d114a22e4459843d0fb9323644e8c8d113d34d67158e27117a22fc45988a51a6a227a71ace351c4a323c7198e2f1c5238ac7138e23125a24bc48d8917120e23dc47288e711b2234445e88bf1162229c00a8889111d38be7148e2f11a538a64638df7119138d67128e35123138964858e01121938d66478e351211323e47d8df911f938d67198e3511f138ce7198e2f11d223ac46c88d3118e323c4644e359c6a38cc4764e359c6a389446b4e359c6a38a44624e359c6a38b44574e359c6a38c444d4e35990a320c4434e339c4a38bc46a4e259c5238944614e299c5a38a44564e2d9c6238b444c4e31990632044424e2f9c4a38ac4604e259c5238944554e299c5a38a444b4e2d990231fc4414e2b9c4a389c4544e259c52389444a4e2998fe31f44404e279c4a388c4494e2598fa31ec43f4e2398f631e443e4e1d9c3a30d2710ce1d1865387e6188e1d8fe230ba708ce1115ed386e7088af49c3338445794e179c222bc270ace1115dd384e5768e118fd22baa707c00910a6002a706c00910a2002a705c009109e002a704c005109a001a703c0051096001a702c0051092001a701c0091062002a700c005104e001a6ffc0011046000a6fec0011042000a6fdc001103e000a6fcc001103a000a6fbc001102e000a6fac001102a000a6f9c7f30fd6200a6f8c7f10fd220026f7c7eb0fe61ffa6f6c7e90fe21ff26f5c6f7001537a637a800a9bcf1bcc0054de58de2002a6f1c6ef00153786376800a9bbf1bac0054ddd8dce002a6edc6e500153766371800a9baf1b840054dd58dbe002a6e9c6dd0015374636c800a9b9f1b5c0054dcd8daa002a6e5c6d300153726368800a9b8f002c36780089b8b002c36680089b87002c36580089b83002c36480089b7f002c36380089b7b002c36280089b771a0c0034db98d02001a6dbc67f000d36d633e80069b6719ec0034db18cf2001a6d7c677000d36b632880069b57193c0034da98c9a001a6d3c64b000d369632480069b47191c0034da18c86001a6cfc641000d367631f80069b3718f40034d998c76001a6cbc639000d365600386370009364e00386350009364600386330009363e003863100093636003862f0009362e003862d0009362630780029b0f18340014d858c16000a6c1c6090005360629880029aff14bc0014d7d8a5a000a6bdc52b000535e6265800a9aef13240054d75898e002a6b9c4c5001535c6261800a9adf13040054d6d897e002a6b5c4bd001535a624f80029acf12740014d658936000a6b1c4990005358620780069abf10340034d5d8816001a6adc409000d356620380069aaf10140034d558806001a6a9c401000d35461ff80069a9f0fec0014d4d87f2000a6a5c3f70005352600183f50001351e00183f3000135161ea80029a870f4c0014d4187a2000a69fc3cf000534f61db80029a770ed40014d398766000a69bc3b1000534d61d780029a670eb40014d3185d20022697c2e7001134b617280089a570b8c0044d2985c20022693c2df0011349616e80089a470b6c0044d2185b2002268fc2d30011347616880089a370b3c0044d19859a002268bc2cb0011345616480089a270b1c0044d11858a0022687c2c10011343615f80089a170af40044d0985760022683c2b90011341615b80089a07002415a800a9a030024159800a99ff09c40024cfd84de001267dc26d000933e6135800499ef09a40024cf584ce0012679c265000933c6131800499df09840024ced849e0012675c24d000933a6125800499cf09240024ce5848e0012671c24500093386121800499bf09040024cdd847e001266dc23b0009336611c800499af08dc0024cd5846a0012669c0050466001a668c0050462001a667c005045e001a666c005045a001a665c0050456001a664c21b0001331e10c8000998b04340004cc382160002660c109000132fe05a8008997b02cc0044cbb8162002265cc0af001132de0568008996b02ac0044cb381520022658c099000132be04b8000995b01640024cab80ae0012654c0550009329e0298004994b01440024ca3809e0012650c04d0009327e0258004993b00040248002993700d40004c998066000264bc031000132560178000992700b40004c9180560002647c029000132360118000991700840004c89803e) (ReplayFast.packedGroup 6 0x8427e8cfd10eca1f8a7f6c61b0c4e3fae10687ee9e671f6c00d8f331972347c6f84ed78d2e3b5a7f4c0cf1be13f9e24a87de9fcb1f741e4866d08953c6618081cd1e313eae17a82f31f561cd27f1c78906be1fda7f0c7831fbf1bec3dc4fdd8fea3ba43bf4fdb839a074c3f68f490fdd3f6610787ee9f9f3f3c4058e689faf3f447eac31d1fa71dfc3fa4fd19dd20c9c3fa4fcf8fb6328465480189f9b024c3ef4fcb8fde3f0c13982111f4633d43f6862105553f2622a87dc9f8f36ec6f74fc5838e1fb27e1c62504461fb27e0cca11bd93efe3bb87f49f7b0a447644fbb9f163dfc7694fb785220aa47db8fb98c3e1fba7dbc22705513ed60a787e29f670d1c42a83449f630d143fa4c9f8fc6328c64f814e9f5f05f43f24fad8fde07441064fab8c361fba7d4c0bd01821f6c7d3c3c109f13e963fb87550b061f527d1c7ef04423e860e3820c9f3f1fbc107884704253e763fb818f063a3b227cdc7df092221742474f9981fa041465a8d271be13e5e3bb87f49f2b022c3ef4f93831e06140c887f70fca1e1c3ea4f918fee1e1c2bd87d49f1f07b43f64f8d8fbe124443184949f171c7438a8df29f131f943ef8465091e35042b44f8788b211943fd4f85831606fa777c4e31ddd3e0e1ed83e10ff53e060c581bc9eff1c8438d8df29efb05343f14e579cae1fd27bdc4e90a013c463508f109edb3db45cd4f799eda2e627b5cf6b17ed3dde7b58bf89eeb3db45ce4f739eda2e7a7b8cf6b17f53dbe234848e9edb2e547038b969ed72fcc7068bf49ed31f8c0c7814c9e0f14347834f5d8fc6063c7ae4f67851a09d41564f219e422eca7b2cf2117613d8e7908bb49ec33c845db4f5f978a0a645e34f5d863a05327adc7f51eae1dda7acc27d04793d5e3a38f5582721f827a9c7df0916123c6d08d531bdd3d467038dec9e9f382c1614f4d99fe37b27a5c57b0b613d2630c87070e693d1e2b687e49e8b054c3f14f439c0a0c0c11e4f418fc20c1409c4f3f83ea1fb279ec33502513cee235807b0fc93ce63f384ab0b553cde3bb87790e86374c6f94f358fce12c42d54f3383e61fb2798c1f10fd93cbe2c185b09ce71f943f185391ce53cb627880cb0fc53cae08887e71e5312ac2d54f2781b20bb407f4f258d0e1a446f74f238fc2055c0898e709e432eb47048bae9e3f0f0426785029e3b12e42d54f1b86161f82768c5151da13c6616b82c29e2f063c0e04d29870e34a41c54f158efa1fd2789c7370e6a374c6ef8df29e231c4c3d84f0f8d1a1a746f74f0d8e8a1a6c3224f0b9b5a10d46d487e3031e3c263e987f69e0f14246f94f058fee1f3c6d987d49e07346c6f84f0187ce180277fc6610cae37ba77ec2290e061cd277dc2a9054e33a46778dec9df30f6424a4ef7814212bc3ef4ef5855a211c1544ef39b5237ba778c6a71bdd3bbe2778df29ddb1e143e94eeb830a06647354ee98eba1d5c3f1832f0fed3b9e31087349dcb0a9c771c28705021f7c1f587ee9dc30c1418587b89dbf134c2668df29dbb0a0c1554edb86aa1e5c3fb4ed981a603646f84ed78fbe1a64349808f1dab01143f74ed3871a1fda768c51901aa37cc7068df09d9f09641298dec9d9b1c7439e4ecb827e1f82764c38b0fed39b63f38e6d0b553b1e04f80a31d8b16ac3f34ec38efa1fd2760c1f70fd93afe18887e09d7b31dc6434e3f9c7e2dba75dce3f16d93ae671f8b6a9d6f38fc5b44eb59c7e2d9a716ce2d14753ace7168a389d6338b451b4eaf9c5a28d2756ce2d14653aae7168a309c6b38d44e84e379c6e26f2754ce3713753a9e71b89b89d4b38dc4db4ea39c6e26d2646cc8d132d3a8664689949d3f32344c94e9d991a264274dcc8d131d38ce71989849d3338cc4c14e2f9c5e259a74bce2f12c938ae715893c9d2b38ac49d4e439c862482749ce43123d389671289109d2338944874c8f991e2402747cc8f11fd389e71388f09c7b38f446f4e8d9c7a2372714ce2911993a2e71488ca9a6b34d44514e899a6a2282711ce2311213a1e711888e9d0b31e443d4e838fe61e62740c7f30ecd39fe3f9874c9cfb1fac2f04e7b8fd6173273cc7f106c139de3f883309ceb1fa40ec4e738fe2049a738c1430fc139be3ed8017100a0062736c4bb0fb939ae2d887e69cd300743ed4e6782a21f8a732cd7f0e7a1c0c37d8e609cc706140a84e6189c213ac6f94e5f8fe21fd43a383149cbb1854391873e9cb7390402f844b07861f6a72cc7f51caf1d543bc4e55837a1f9a66ec2a719ba0aaa729c7e508d21e3c2b44e518fd61f6c3f781d70b95393e27384f51be539363f681c7044207b2725c15b0fba1fd433487769c931a5c3d84e478c361c3439a4e458f0e1ed271fcb631bfe2d92716ca2d1bfa28ba719ce2f12d638cc7164e2f9c5638bc71f4e339c5e38cc4a14e2b9c8638ac4914e2f9c5638bc4934e4392362474720ce410fbe10743ee4e4180c21f6c21087dc9c7f24fc4a489509c5738ac71289129c5738ac64789029c57389c71588f29c4f38f471388e09c7b236446d8e39808e1f7c1f480430fb538d671b8e35137d38de4d88e03136538d671a8e331c5e26b44ce89491c6e254c4a089431266249448e843b0fb938de6468e351c4e38ac6478e2f1c4a26b44a489af132e38ec4c189691c6e23844798e391206244c4934e3b933a266c4b8882f12e538e67138e2b191e)) (q (ReplayFast.packedGroup 6 0x122a878cdd71be5398e73187e2a1df0c841a650ed9abe37ba875c155030a06fa874c7e11c8210643ed80bd203a05b409d50e7827204ec0aa811f0fc6153c38a8eeea1cb02ec84e50e389163f9c350868f0fde37bc74c8e0107820f2c3ed81c720ce07d4870cce51bd9437e38387bca1bb06140c687f70fc61d543e950db9ae237ca86cc7070fdd412e3fa904b02b61f8286bc4691e8d435686887daa1a71fdc1a987e49aab35547a350cf9aae356c7a34e298fc614dc2148550a197432c3f74fd186f61fdc7e890bf0fa5432e10881e9041d42f623084691bdd32f605c80ff197a006a825c7f504be0da41a182d705aa0d1c1b6885706de412c38387030f5e1bec3f78221217a0a9c15886b706f21fdc7e887d70fa63e2c85f8e03037a37c42bd83590fc942f686887db0fde08843fa825f06860b5c16a809f014e1f7c3ee84190782122c71c8211041a33ec69681c31be2380c6f990bd055e1b0439b8dd709f542f63fa825f068e339c6f687e1024202dc809504b8fea097c1b7904b217a0a9c1148734a17b0db485e836906de1fd412f83470686432c3fb82d505ae215c7e8904b1c52365c04f80a70fbe1f74350868f0fde08841578cf719ce43448678da31bde38046f681c321a638e410650d38fbe1f743ed841907823f9c6ab8454a19f1fdc86787d2a1a31fbc0208fa2a19f1fbc3f08fa91e82404c6518ded0386085c6968df1023604543f2858f0fc5412e3608734a18f046c86350c5817a1f6a85ec7f504be0da41a1834706da215c1b787ab0f5a42f486587f7218a412c39a50cd817a1f82825c6b71b46366c3fa82d705aa097c6c28fb90bca412c1578673013e029c35686750fbe3d4c3ee8def0e6238e46a584130c561244314846107ce1f943ed83591be2034c05c80fea1970de439a86c11f720aba862c7f504be0d1c7e8837d0fae1f4c39187250e6a1fd412f83470d823ee482582af013e029c67b8ce70fbe1f748648419218a1f6a864c7dd0fbe12442458d3f1ace352c3fd83bb08aa34ec27d50c7816e404a862c7e1017a42d47a080651bd943061d487daa17b097c39a873d0d82361c7dc904b055e027c0538cf706f2339c3ee87f70e3a1c947e887151dbe42f486087d2a18738e41f283eb1f461f6a860c7df0a0213e469b84470922122c6b38f82a17f06442ce87e2a17b1f7c6cd8da30d5a37bc7a98e011c720f941f58ded1f5a1f6a85dc4d51ea942e60fc81ff0ff1331e66387f8a16f1f6c00b8807003542d605e805d1e8142ce22590012163106c8194e998fba112c22a865b0cca355c6f74e3380e637b2743c3c10fb9388e089811f0fc61d5471dceef0aa538a63de87b10f120dda71ed0170fed32364a4894e9c6b38d471bce37191a38ac7218e25191e389c71e8e291a6a22dc45988b107961f72646cc8d1c5e25244a74c8d991a26ac75089a91c7625fa69acd351c463a1443c88771d0e2224404888a991b32347198e9712b2255c74c8971105625ca857d0af0fca42c43f38ac7031a2b12857d0af0fee2b1c2cb8ac4a1632b1c8038ac4a15f2b1c8018ac4a15b2e247028b8aa15742ac3ef8bbb05122ee2855cbbb0d4a2ee2854cbe91c162faa853cc051c1e301a78dcc5718b23c6c852c7910fc93c6e62c8fe318ad428e61b90a30fea3c6c61c50a3986e1d1c61c507f9882310c83f90859fa21fda83fd07f210a1fd2850c113027d427e14382890f69427608d813aa1371f7c047808b104a0a9c1558cdd19aa426667c8deca12f3ba43aa8ec8a12b2be42dc8afaa1272c2c58685dd0baa1fea820ccd319a2333c8205091817a03fa847c7e7014e06ea846c5510fc5422e81987dca11306ec3f350879c1237ba842cc41063e310a841cc6d18dd378e6f18de91f721ce2840c0a709661f9a83fcc411dd2310a83ec6a10f6941ee0bf87e4a0f3113c3ee507783ca1fe27dcc2271f7141d61778df0a0e7016c0488cab027537d66fa87faa0e31f8c3b784430aa141be6c287faa0b341643fb506d926210dc499506b9c0237ba834c1051036040a833c065047941964e984f113a9418e27687faa03b4074081506182b61fd282fc7ef0c0a21bc301505d84ee09fc6f6505b874e1f6a82cc7552099415e3fb8fd12099415612d87f4a0a707bc4058ec0a0a338a471e504f823a04ea817c7df007a40ba826c7d50fed412e12d82a6a0931714786504787820e9a822caf90b922bea821cb0b161a07840f387f8a0831f7c8078ded00b6024281fd03b04ea09f480b8ded207b0944154503b85560a9c12b9016a05740ac813503999c63ed281bc7e5201e37b408e8178a06b016c0319016a06710a421a8deea06300fc817c05f1f2940b63eb87f6a0571fbc42f8606a0531fdc3e8886b0fad409e30287eea00311343ee5007a00e4002812ce4100be1f747f2902389561f7a810c30b060a1eda80fc7ef0422204410b501d901e040280dc57b0b061f9408987e2a033019402e9017851a0a446f650158aa61f8a809c1410fc140461e484f8a01f01ac0378deca01b1f940bd8cab02fd402e3f08113028140262f885f70ff5401e0cc857d0fc9401625582871f29400e0ca819b0fce40062c287e29fff01140454ffd8ba2175c7c34ffb8cb2198c6f74ff98cde19b41a24ff78fce027c0dc4ff58e121ec27f9c273051a0aba7f8c0771e7637b27f7c215107a) (ReplayFast.packedGroup 6 0x384a89cd139224544ee89d9134a27b44f489b5161a2c245728b1d163215d456e8ad8aa122bd459653c91649c5b38b48924eb39d664512758ceb1228d3abe757916a9d5b3ab48b6516fa2de285c7554ea3933e3a8a74dc9751d35389e7138e429d1f3a3c7494e279c4e3892747ce8f1d21389e7138c8e9d1f3a3c4778e8d116a3a2a744ce891d0a2232852cfe32149483612e90f5a1ea1fb2905cc7118ea3af279bcf370fe9401625d9004a0cf381483350b5a16a1f8286ec18b21b944563849114a1cb43943f04f199c163c62824ce05209148267c287e69e3b3c743f34f599c0a3d62903ce3907d93c367028f0c9fdf3fbc3f74fb39f661fd2902cf810fcd34a669487f6a40706043f2520182f61f928ffc14b0fc547f61c387f6a3f715c43f251f98b5e1f9a6fecdfd0a6547de2d687e69bf737ec25051f58ace1f928f9c5690fc947c62b587e4a3df084c3f751ed86861fd28f5c4910fbd47a600d87daa3cf00643ed51e58a9a1f8a8f1c7790fe947862b787e4a3bf15543f151dd8aa61f8a8edc54f0fc5476624687de9cef3ba473b4df79bee0f5a8ebce090d09475630187eea3a7383c37c51d19c0210428e7ce0d0dd147362f587eca3970e243fb51c982f21f928e3c38f0fed471630387eea38717b43f651c19c161b6a8dfc13d0fc146f609d87e09d033ba474051bb837e1f9a8dcc34b0fe946de1a487f4a36b1ddc3fa51b38ef61fd28d8c1b90fcd46be0de87e6a35b123c3ef51ab89161f7a8d4c4930fbd469e1d587daa34b023c3ef51a388961f728d0c4530fb9467e04887dea33b08443f7519b9c0a08f28ccc2170fdd465e10a87eea32b02343ef519388a21f728c8c0170fb537e66fc83fca31f17a43f6518d8bce1fb286dcde921b5462e3ef8697231312c42484ed181ba3b428c3c1190a721f8a8c2c7e51ae235cc2b75183817a03f28c0c10101fa0364069917f9a1237c28bec6010fdd3b6e7f18edb0fc934ce6998d3909fd45ee7028644a2f306140c791778fca1e1c3fb5175830a063c3f28e450fed45ce39187250ff545c63108734a10b1fd418e9108a1b7375c86d4ee99dd24212876c48b1fce365c6d890ec9a6b34d445b516f947a28fa8b6ca3d148145ae51e8a42a2d32a3c5495167951e2a528b2ca8f1521458e55b8abaa2c32adc55e515f956e2ae2857d0af159545768578acca2b742bc56450ada15a2e3a8acd0ad171942ae8558bbea2af42ac5de50a9a1522fb28aad0a917dd454e5fe8bfea2a32ff460050a7a14e30228a7d0a71815428e8518c3aa29b428c61e507fa0fe31128a5d07f188d3c6e78d8c5aa2933c6c62e5147947a29128a2ca3d148d450e5478a96a2832a3c54c513f951e2a6a89ecab7157d44ee55b8ac0a2732adc5615137a15e2b3a89ad0af15a144ce8568b90a26342b45c9512fa1562f02896d0ab178544ae8548bf0a2532ff46015127a14e3032892ca3d1491448e8578ad2a2433c6c62f4e379c6e273a88fd0a3187d447683f8c489c6b38d44f3511ba09a0a643ec4ee9863e3ba43fa511985ee0bec6f851178e161c1c76a80fea22b1c2c3838ed501f9444e02282f301f94446807817ca21f3afc1828776a21b1f8409c8f411d7e1dda885c7090e6944261a387f4a1fb13ec6b584f8a1eb19bc3ee50818e121cd2874c2290442436439a504ba09643a484087df06de097404f82a721ea088486c50e98cd21f7287ac09f054e08a439a50f78eaa3f4a840c7dd209642046cd87ab21ee43d412e836f0cb643a405390fca1d30da487187ad0f560dbc874809f054e08a439a50e38fc2390420c90c5027143a63f0836d06d20dbc24584911c72430c85e87e51f52404c0b680fea1031f8487b90f504ba412c1b6836910ae0dbc86f87ef04420a9c1579081013e1f74332865b0cda43a467b87e5217a1f743f7822121a21f6c20c83c11f36115487187af0d1e38e46f7820d1c0235646ad81c9038615a41d490171ada135c3fb91079f161cf2882c6b1205943a61a987f706de215c86f87ef04421f74153836d21d21c243de873d1d9a1a8438a90d11dbe1f6c7d387dca1d3420404f8fa921d1440e3479032a1d30db41b4836f0272404c720816d01fe38e42458fe70d421a3c8688e9922030f043ed501d878e0eec3fd50ff8fba13ec29f8454a1cf1d543fb50f7a1ea0974825836d06d2215c1b790f70e12430c87387bd1b2e1a8434787ef04420a9c1579081013e33dc3ee865b0cda37bc20990e30fc1439e1b7836d21ea43dc861870904ba412c1b487ad1b361d0c3b787e10fba1cd439e865b0cda3ee415382af2102027c67b90e3091e390420c8447087e42f43ed84f90fca031c1a990e70fed43de87a825d20960db41b4836f0fc2056c0aa87dd0fc6199432d90f70f561eb487f901d1f5203f280ec7dd0fc23ea471c86650cb640743ed84190fc61f8408191010fca42f42468497010e12ac09d908f0a72164483851019c721f840b681670276021c880501d8fc202f480e80fd1c7200f487d90bd0fca43a40b39101891612ac84750ff836243f615382290e6943ee71c803d091e219424650f786da215c1b78fd30eaa1d643fb835321ee1f6c86890df8d42437a87bc7e5217a1f741e090f71bde1a3c3de87030df643e67778df3099e13f287bc7dd07821f9429b8f470a8213ea87ad04b0cd21f72879ce39008a))) (q (q (ReplayFast.packedGroup 6 0x1cd293bcd7323c949d63f084ab0fbe0a1c25d902f24ae1f6a67bc7df008a088484d4cdd8fbe0a9c1558cdd213633dc6f6804504ae49ce91187eea4e31f6c860885f234d49be3aa908ca4db3bbc27d50738fc241cc3ef526ba4d61fba7a6d0330eb6423265bccb71e0548a671c9228a00b1f8425587df050e12ec80291a500b6018c7a6526b8fda0f0c2db918ca4d30a9c1558cf71d9d499e7df91e30e8a1d6c6f75265822a39c2931c1152025498611087eca4bf478c6ec918ea4bb1bf46f9525b978a490c5e352599be63e2c92c4f978fea19b47cb52598ea24132921c6af2485495e1e084f8a4ab306c3938c18a4a721cc39b5251855a2104155524f8cca37ba926c6190fdd492e0e68f4ea4933e2c39c4e919d22067a911c7ed0cda1fb42db83c32445491e7898fd2a48b1d648d952438d5a37ba920ccf71bd948fe66a8deca47b109c6f7523b967217d459b5233963a2c648b69232a473405c15652378ea23f4a91ac7510f0148ce5978b2b168a2d047bc8eab9eda2dec5bc8eab22be2f6c89b4ed59daa1f7a918cd9d1bdd434e2ba858321a548be39e8dd323c548b67c587f69dab3ee430c8ed5213548ae71c852301fd48a629180fca44f3ba488452259f164132911c619231948861929108a43f405c76782aca43b097c33587f4a4371f741e49000a4330f8c3fd4e2789ae3e9a75aceb516e9452e5928b3ea23f2c9459d4e1395fe2c3a70bcaff1629456e8ad8e16a15742ac7094ea5a2b6384a8b3ca6122cd45965309164a29f453c528516fa2de2942851d0a31405454e4f68a029ee3428c5044f2193da2822747c9c713b13a8e4e389de9d373a6c7514f739ee63a3c79090aba1563dde7bb8f7122a6453e8a79127a24e428e851914da29a3a9488f8c8d229543ae87587e69a6b34d47134e959a6a3a52715cd351c553a4e69a8e929ee734d47b94e8f9a6a3a3a790cd351e4142ae69a90aa9eef34d47bb4f719a6a3dc28a9cd3522a5453e69a914ea24f34d489350a39a6a428a8a6cd3522993a9669a8ea4a23f34d488f514b9a6a452a828cd3520a1323669a8c8ca42f169c3ce52158b4e1db2909c6b50bc5484635a85cea41f1cc43974e8583460c5a745c2ff01c13a3617f81da991f0cd41994e9186ca0d8a712c79b0b4538be3cd84769c5738ac7174e939c56258274ace951d254146828895c9c4f389c4ae4e939c4e258a646ce27191944868908c68a2bb45746344e43a2ba319a70ecc251c3944966118e1ca25744ac60b5137a26e305a898d131224944d689a91249d5744c45e84e3f969638fa891cb4b224545b65a49122a2d72c7c5995139963e2cd2708ce1116113d967b28b08a27f44fc89c4f63a27e3d8a897d12f1ec541fe52d8a709d43296c5394e2d942638b28a8ca1322a138d671a89fa9d2f3a5c7504e2f9c5e41fa828d0511299389e713894ca28f31ac6374e8991123a228a2c88b1d114476444911ca15f222c88e5155a2aa3052854d0a9182544ce89990aea24b44cc5e9515fa2662f32856d0ad179542be8568bcea2b345645e44e279c4e24da715ce271c5541467139050a2433154890515d98a644828a4cc5122913c6e6278f1a9c3b30b470e4e219856388270fcc291c3d44ae5f0912aa26f2f7c895513196fe44c289acb7d226138fe5b08e3ea2472d7c71f4ebb96ba3aea7bccb5b1d753ae65ac8eb89edb2d5c75c4eb796aa3ada7bacb531d6d3ad65a88eb49ee73dcc5884e8f9d1e2c027b9ce8f15f938465748e109ecb2b9c7084e1b95ca386a70ccae31c31385e5708e169c2b2b7c70b4f219e423852709cadb1c293a3e7478e129e433a3c56e5139956a44e27b1cab3227144ee558913a9ec32abc89d513d955a44f28abcaab227945865549160a2c72a9c8b050aba156458a8adcaa322c53a3e747915aa1573a3c552513f951a44fa897ca8b227d45065449140a25b2a1c8a05143950a450a7b5ca832285459e5409166a2d329fc8b34f779eee45a28b2ca7b22d13a3e74791649eef29f4747ce8f14bd3dc65318e8f9d1e293a8a9ce8f14a538b65148e2ca2a328ac7164eb3944e3aca894ca251d653ac65118eb0a14f28847584eaf943e3aba756ca1d1d5d453e8a78eaca2df28647564e8f9d1e45ba8a7ca1b1d1f3a3c5005127940a3a3e74789eaa14727bc747ce8f13ad45364ed8e8f9d1e2712752ce8f13913aa64d38ea89d4f2694753511fa23e3a92751c9a11d493a3e7478ea2a23f3a3c4d14ea193023a8283fc97f1d413a7e4be8e9e9d3b25ec74f514ba2963a7274dc9771d393a3e7478e9aa29725e4747ce8f12b53236747895e9c5738ac6464e959d2a3232747c94b1d1e24d2828ce8f127134d669a90509d7b31cc75e4e8990ee3a2288ec8791d11387670e911c9c4338848a54e1f9c3e41fa70ece1d223d3886710914c9c3f387c851512ba256449a8aad155229d42a685490a6a25744ac8945155a2aa4542854d0a922a544ae8958f70a2ab45547bb50a9a1523daa895cbe7225545565f29154a1532f8c8545131a26244b2899d133225d42b685690aaa2b345648ab5131a2623d82899d1331ec542b68568f20a2b345647b25131a2622eaa899d133175142b68568ba6a2b345645d25131a2623dca899d1331ee942b68568f6ca2b345647bc5131970e44c2899cb85226542b65c190aca2b32e048ac4e1395b2) (ReplayFast.packedGroup 6 0x4c0473353c5a01e48029e1c5750b654f0619f8fbea77f44741cb8e88a77b390488653bb80be3d529dcc045078243149d853b78e0e1fbc02292b109f63ea49d853b583fa46729d8c3c90fda0f049d853b3994a3ed29d8c7db00be4ebe1e583c1275b1f6c0e39190a4cb02dc93253ab9c9e14029d4cfd910764672981c7dd0e164c0a9cac1550fc54c0e38493030fb60f049ca53a784420a0c15353a58fc642fc8ef91e50a6a1d5495f53a3a50a1f8a938c3c90fd935e66bc9270a4b349643fb53a18e3a41329b6cd711aea35cc27291a726da47d29cfc95908de255a9ced1f11abe47826aecd5d1ac23d1a9cdd1871ce14e663f28f0723c14e5e68c8e66a72b445494884f8a7274a447aa539182323b2a9c7d0bf0df64d0a9c6c0b71ce142fe80190bea7173bbc29a91dca7130f148c6538783921fb29c2c28b1ffd4e0e27c8dcb25c94e063fa937f8eb2478a9bec2ed01b204029aac7db1c824d529bdc0d3016e04129bcc0bb1ce14dde8d58d5323594dd62678f8aa6e701048c15371a1b614029b7c0f31ea94db669f87faa6d7366c6d390bca6d34464769536789ae171c8e04cbd997a1f6a931c0b724c54d9616a83191f614ace3f2812325654d8e22e8956a6c31dc48ee5343a2f206149a1530d84f64c329a3c6a1268e1fba9afc7550e861e029aec0d920f54d6e1789294a6b32c3441f8b0aa6af2be40eb8afaa6ab02f47aa53538fce4d460c791aea69f06148d7534d92b211ac4ab534b93fe3b444fe534981fe3c9c0698df0998b0574662534784424cfa9a2cf55252213e29a1d31b230a3e4c9a0cddb1be54cfe9858697054d4a5616b8307017e4a5299ed18105da37c406980b902094cee59c8845166d4ce616b8df0a66f44741cc8e88a66b2be42e08afaa6672ce459b820503f61fe2998c9d51c9e274a997cb0d03c62c2a760c20704123b02996cf9510560252995cfcd1032467a994c4f9264f133c26b8f8b0e794c3e532930ea393403c8e453259f161cf2991c11d1d954c8698586930d2e3ffc3f7531f8f1a1e0c95f531da2f20644967531ba30a43c298cc61926114c5e71c91aaa62b2ce41018b36a62736ec95d5311838a37c2987d16922c54bfe23692fe9f1f3e3c68a8df0a61b09cc6f6530b8d4a1a8c3ef930985061fba711c7870f06388c3f253078eaa3f4a982c7070fdd4c0e01e9182a603393c7078fe89d57385c5968b471ef2384c5948b431d554bfe7f884631c0e37ba97ec7591fa54bee2de917aa5f300e401d87f8a5ef1e1c3dc52f5978a1aac5e352f39a4a465a978cedf0a014bbe8bc87b8a5db42f48f852eb8fea3f4c28087591dbd4ba638087111be54b9e777875923b942fe85f87f6a5cb3bbc95b52e39672080459b52e18b82463296fd2b1256d48562d292151d014b7620b84231bdd4b6e6738fb4a5b31fdc7a391f11aee496296bc7850f063bbc8ee91e51e7b356c779cda71bdd4b269648df29b6b36d47794e73978a2f1c14782931bd933166628cbb033a39cc79e81a0a5ab1e1c3db52d38ca6197485e52d18232044c8f952cf8232044c7a352cd87be37e2965d1730b264132964d1f11aee3d1a963cc1b22323062962c2ed1be14b0e347869f25831f7c6f790bd082e3f9a95fc7f703161f9295ec61b0e694ab63f28113255a402a95dd0bd0fca37bc08984631f5d4ae623684631bdd4ade280885909f54ad63f2811b2567034c83d52b18df61c0c77752a588ae4a92957d1251c854ab6071907aa557116c23387faa5532be40e48afaa54f27fc06d89fca54b117c3fd52a3838e4a860209190a53f400c8d7529d8fc636ec3c18def1dde355c8ed506389d2418a92fc4e909da3e1a6ecd1e31bb21fb492f886f23994a6e3ef900f233d4a663f190331bde14dc8ef52978af6406c3f281991ccd4a560e28f4e9917398c7da8c8b195e1fe2949c5190a2a37ca948c0c10fc1466e0e1919aa0a7414c3f6527f89f243f493f528f8fbe0f94946c41923554a2e1e591a2a51306dc7624f138fbe42f47c6521f96722cdc90f85f30ff548e660d8f7f183141de0ef90769de31aa47784de380d2019c6f64ebf9f721cd27f4cf2d1fd14a1e92b84cf09ae3e2a7d0c7ef00823e82802ce4100be44048d14f4392b201c44ab521f967217e459b4cdd9f6a34747a24fa19f421fba93ac4b9097612ac3ef828724ea1f841828cdd20e649a47dc902f0fb60f0427c84cf09ae487c3fb8f8b0e6d487e25c84bb09561f7c14392750fc20c1483992691f720d4490f8ecf1996018c7a19005250a082c3f187ef09f61cd49298ddf1ddd415e7c5905699bb3ea43f05275897612e425587df050e1f8481787db24ea03043fa84cf09ae33747dc92871d7e491a943c4b9095612ec3fa87e124ea030466e8fb90fbe0a1c81787db09ae133c9438f8b0e6d4a1e25584bb09721f7c14387e124ea030483987f519ba3ee481787db078213ec26b84cf1db61fdc1a992871bc6018c91c920d1e26478a6f1c7e50fc246f494291870fc647846f18eeea50f1fdc7dc87e1050e434c3f1928500c648e49068f1323c54a163f08f55106a46f2941c7e109a213543ed805f23794a066b78d6d23c149fe6e78f8aa20f134c266910699bb1f7c14387e1205e1f6c1538cdd241a443c839527d9ade35ac8ee5253a4a61cf2779cd571de53a467488e78a4f7345479f52799f72)) (q (ReplayFast.packedGroup 6 0x104c7874d219a420c6419187f70b061f8a690cff91a221c2c39e8ee1214a1f047694f6985da3d243f75401860e0c24a0983c90aea15ec3f187f71fae3fe4a008f691be234846918ed29ed31fdc68b8d111ed2399c8fe8ca7202d50063f181151cce3cb427d4dab8fbe1f7432c86630fea50641e490e323da44247e48d13286a16cc7d48e3901fa04146828d271be24dec3f294458aea15ec3f1831d0fed41d61759074a887510c30c87eea8871f741e491a31c8240046a887e1285e1fd40db81af036a16cc04f87df27de106c3ed944326e6511418294131fea0a143478def008236ac30c9400a8871c2c39e94432881511685d84f8a8871c2c20d8e4105e63ea48718e7128260c24770901b1fea42943fb868f20661f8c08b90171f3951067208fa921c601041788e711dc2508c80d90a51a061fdc88c83191da550fe72092911ce150f620c87dea8771f8c08a8e711966399aa1ad435235550e66ab94379b763feaa1ad41b1fcd50bea1787dd1fca0f2433690011aa23904a1a81b5013e1f7c3f0841b21c63ea42d994131ce21e046d685451bde1f8c34781130f6e1e3c3f254358fba3f941e4866d2002354472094350fbe4fbc20d87db0fc216cc05e94331ce23d6c7ab8f5520360c243c0833f0fee36b42a28def0fc6382408b86211f6e37b2a1ac7dd1fca39041e4866d20021f847d494331eb63d5419f9308a86705540ad94330fc54ef678791aca85f1f843ee8fe50cda50bc3f18155277a4042a17c7dd1fca0f243369001285e4ef40ad943389f650c62a391e2a85f40443ee53bda5224ef2a16d3ef0fb53c0e65a8f029eb30c3c7ac542b867a3efa754d003031e47e2716c6250c420a9a7b9c7f70ea61abc99ac7871e11508e082942301f93aae7dc861b054d4f863f080bd27754f7e9ef93e11d5548ce9ef93e1246544ce9f09132a2b34f848ac5295a52a4cd47b94f77a52a4cd47bb5127a66a4a54893514da52a4cd48a64e359c6a38b28a8ce3522a134d699a8d349d2b4cd474a5051a66a4142646d33519193dc699a92951ee13a8e94a8ea29c5738ac7544e93a66a3a4a89ad3e1226944c69f09130a2574f7c8954e8fa52a3a3a89bd3df226d45569ef9154a1534f7c854515fa7c2457a856d3e12159428e99a9295214542ae99a92952155453e99a9295229d50a694a89caa84f4a544e64e379c6e2792a12c28321b2507a9ddd3bb0fc1508e6938cbb1be14c263109308a843009c27c5343a17e3bbc9a187e2a83f0a2414387b0a83b40d43fb53098c4a186498482a6a837355c6d88deea833097c87a5417a30e044c80d87e30eaa40cc84654158e121c2c07e54138e8e0c2c3fa53258e124c92a08ceef1c9e398aa07c3c909fd4e263f685b72711491e39a8dcb248d503617a873ca81736b485e54098fbe42f48f5540784423ee48c654058fea196ca01c75b1d8550067d187ef239a463c0eb8fb91fd54b0e96187de9d233a440ce53ff8a16141c3fd53fd807e0a2c7ca53fb9dd21d5476953f98a8a40029fbc35106ed4fd629b91faa5c31fb41e292e09e0734ac78153f38fc20c140ad9012a7df1f7420c93eea7e31f948f8886923e54fbe1e091a2a7db38e41f580fca7d7073c2dc87eca7d3151c8d94e6fa3ce39bc64987f8a7374e6c3f053e79eea3adc9f2d33b223d4f8e3478e978f1e1ed2718c1552015461e08f91870fc938d671b89e91c6938ae99a8e2b12e625c47188e96a6772d3499d8b4ea7c32e849068ba2a7bf30443858c0e9c6f38dc94ac9c12522270a99ac7dd11660f2c4584e979d263a5a954d2a9266a1fb26d7cdaf1bdd3f0e1e491a29bbb0f0426884f8a7b34f640ad8ddca7b31f749ec87070e061bec98593b70fde1f8c02293b9276243f49c78df3235e375c39b8fc3252a0a9c84d920d095612248d15295a64212e435d90049bbb1f749ec87070e061bec3d487ef27724d029a5d2a726961f929e9c07308de37b47038f24a68343f427d93411fa54f562bd85b2a6071d4c8f152eb9dde4baa9ecd3d90fc64edc3ee53d98e1205549ec8de126061c2c9ea87030f3e1c1c3f79179235e4f4c85287dd27724ec47d490fd222e37cc7068ddb1bba375c39b8fc305064a527c8c843236d4a563f793b9008a498c95692951fae3e429e9c7f51f7e1f749ed93d79f2e1fb29ead3d91bc2055438593d5060e1c1c38190a522f21fbc8d780450fba4ee49d88fa921fa445c6f98e0d1bb6375c9a487e50f0e3e4418e8ed3278e34ac08a8df0a7ab4f543ee53d98e124f643ee93d700be1f6c1e093d302aa1c2c95b90fd09f23ea46e5926320161f949ee87ef008a1bec88b8df31c1a376c6ee8dd71f261cdc8d78fc31f220c7414192958fde46747f58d311be24a5468381d50fda3fe48e653dd8dfa43c492953d98fba4f5c02f87db07821fd427c92b721fa372c38387ef0df637cc6ed91e30cda4f629e9d3d700be1f6c3ee83c120421fd43a384f91f2e3efc87e8dcb0fda491c9e993db8cd219c49d353d7a7ae1f740aa8fa91ea94f663348671274e1fb29ebc7dd20424f563fa87471f2e3efc3f686690ce24e9c38387eea7a721cc3f753d1899e1f6a76ac6211da94f3e4988de312653a1e74387da9e33031478c53cd95f2073c57d53c79dde4f1a9d8c50109f64adc94893b0a22344443f253cba2f21f8a9d8c7db007e4ec29e4c54b278f) (ReplayFast.packedGroup 6 0x49549574d278fde349c69893a8991f096c3f683c90fb939de1c18cb11cee067464781a0a4330f7490c54cf8e16533aa88c7dd194e40cc20d917aaa1f339c920550da19e37baa85c68f2811542621b87e2aa0f1f748199192aa0b10c42168f82a9ff38e4a7f5503a10e3ed26a2cd451fcd54066c087faa9ff1a9404491aaa9fb1a94a7dcee3050e46aaa7cd2031a5e3eba67fd07b19fe480aa7bcb2326b22c82a7ad2b10fc553ce0b680fea9e335d47c5873ca9df1f946e1878d273153b677b85a929d742fc8d754e98c2a1cea86bc7e50f1e435a910c7f504a64882a73c7e702b646c2a72d0a51f5d538e1548ce720b9512603294489def3bdc3ee54e18e3e185439b54dfa75e1fbaa6ec15526a1536e67d919ca9b34aac9528deea9af1f9478390bd23f621b48f954d58c361cd2a69d3af0fd9534630d8734a99f493439a54cd85e61fbaa65c7df0d4a5022a13c7dd0cb610d48c950a9a152509a70ed0a918394db66b5936ca2ab455470e5427a2aa308271bce3713f138ae7159426a99313643ed80c70fc13bde25d8ef70fcd4cf6020933ca7933ba49e453dd8e0a4f72a46cdcf29194e461e087dca87750ec3f053d380da4f4a94bc583252d43b687687de9f033e043f34f159e2a1fd2a38d4710fb9504ea099390a7fb4ff43ef5265a4ca1f82a63c3c90fb9498e93187e0a18f431c3f054c587821f729b2d3650fe93afe3858ebea22f1c2488b4f0ba17e3c2aa15c747285538c671887e0a6574cac3ef522ba52248aa914d2912451530e8f1854709f94af638392bca9771f6c20c94baa9830d5c1bb54bf8eaa1e02a5dc3c1297552f630f873aa9771f6c1f3905aa97332cc68b8df0a4bb1c1492e54b7a14a1eeaa5ac7070f6152ce3c38f46a91f2c9c594948f164552c62bd94969e031c1c30c8f00a95f1c1c3da54ad9b4a3f4aa55d0a51da5325664a87f8a9530f9c8d55095a6ae42543f754a79f32342c07e54a5a9420da485287b8a9471f7c25691aaa943504c3f0549fa59e39c2a4ed0a50f6d526e26692e8a93312e48d154978fee400c764549584b61fb2a49ca4b230e2932a48c7472025523e59093591c2552366f9946b1ade477aa45cd2120ba0a9c155828d1d9d52263f1903323b5521e8e6886f231d4ece65593b2a90b3bbc27d4d55a2e61cf293bc7e30eaa49dc9374d539aa63552719c06d1c65520e75d944716f252067b68eb926762cf2a3fc0c70a0151f68c38fae9d2f1a2c74b4f158ea6196c78a547b906614a2a3cd03323c9490e1499242a4df49bc3f15243851e490c7008deca8ef1f943c391e0a8eb1e146f75031a0621f7aa39c7bf1fa54b6e67492daa8e312ac20c91a2a8df1f7c255928e9e031fbc2db8f00a8db1cd498c8e2c994b32946f6546b9b9e35ac6f94d1b8d2e1ed268ecd1d1a363b4aa32c7df09625192a34cee90292476aa33c6970fbd519634b91aaa26345b45a28f7916f62d047b68b7922622cf47ba8b77226644ac5ee8f5f2159518e184825904f6074483354619a5a4662a2fc95912ae4d347f887e4a8bb2f648aa8c1ea8531f6c8a28013215d3a9e7539428a8b7071c0e487db10ba4302970d18d25c251660eb87daa8af27fc28789fca88f2dec898915f288d513ea278b0ca8ab0c246f65453883637ba9cac4fb1dde4e543f054519bb63b7aa27c5db1615513633687dca89709cc14682aa9ab31f7420a839b1ab24682954c1151ccd4d5e9ab92a90fb5512602e8deca88f2f6c89b4d51a346354480053f18fca1d6c3ac90bd1e0e4fc2a20d1e30a8e4002653c7dd2002219483c4d2397b638745ec91549ac71f742168d631f91402627484ed20123bba926c2f324995066a0c87dd09563bdc69150878856421a691c7df26323b52690c25305220aa27b4d06309f536ae80c82aea86711842348ffaa83350643f0543985063e52a17d413060a1ec2a0cc5b30fba0f24a0c942f28721fd4336900128664c2427c5439a83250bc3ee83c902b613e4984ce4125223d52a00c5750af65002843c439210e378aa17c7dd282650dc1849419285e0f24984815b1f723d2431087ef287250fc27c5439a0361fdca1c8117023a1f8c2ba87e4a8733b3c80b8273055550de3fa866d1f7d4c267dc87dd283250bca09815b060a4c243ef830907924cfc3d88621055213ec27c92b1287e1f8c80d81171c79510e35f82a6a83350bc3ee83c91fca468c3fa941926121f747f287f50792468ca0c8fc9285e1f7ca2194370fde089c99f9021287247aaa21c7dd1fca1fd40ad83c92346506427c929121fe1f8c84287f72036404aa17c7dd079206d4a1787f50fc2510ca0c809f0cc619643ef8dab0b663da430a8d210fc642143fb8587203616249a28fc9286a3e0c69d84faa68b39047654d218afe16046908e41268934863ef87dd1f9250d42188f82a8031fdc84287e29ed3510c4388dab0fba16cca1787e10fea506404f86590cc60f241829413061250dc3f782270fbe1f7430a8ff5050a1a3c1578def1c02104c80b8fc90fee50d46b484270b0e3e0a6d5c7dd285e1f843fa9443013e1f7c32c8663036e06bc0da83c91b563da4a1b87ef26e61f6c20c8fa91f9203f471c9434a86f0c14a0987df0d421ec481085ff235a4ddca1b4f699ed20c1c18487df0cb2198c2d994010fca34846f8811b26f6034c9018e3910364bfc7f391ad0fde)))) (q (q (q (ReplayFast.packedGroup 6 0x4592af7d5751d3a3a7c4b995eda69a34d27b6cf6d2b2957ae74d8e8eabd33bdc25c91b0abcf4da439e55e59dee0a0c7ca4fdf8f1a3f7aaf1c78b0f7557867779488aac31fdc1a99560abbf1e143db55dd8e4e0e429eac4b927a9576e80b82aeab0f561c3f34f4b9e961f9aaecc7ef05e2074c7f555d78cce1fb2aead1511d263a74aba8e2b13ea567c894959b14da3d8c7b28b1d227234d474d8ea313e23a3c7908ead2b4a29948b491631c2a568c58c944716622ce459b95c703f63a948579165224e45baae9c7e52ba644428a2d1531c2a45bcad1916516323a948a24ce999d23ed2ae9c1251bd95746631920aaa6b1fb412a95351f61573ead08d23a2be42b469155cd9c2a568c58c95c6a78b0c6418d8ed92789572e6d68deeab9337b480b8251055d451659895c6a15f1f6c8579145001a003c3fc55c79c2e2cb484a9483968e520a7a6c7e31e9a37baa41ce3f290555a6ab48deea91f523c3f155c5a02e0e42ae1cf752b4157068ab95bf9c325662adec9ff252627f2ac3c4b91d894c3ead18ead1c2a56949874e3392b238cc4ab53dfa7be385ca7b8b2d2b0d56ee34987b0ab733ab4ad255b7a2ae458cad6ce191c2a5664ad655b58f0e54eaad9d1fb23e64294a4b55b1926210e449955af9c2a568aa3acfcd105a465278acf1528ea54eaad6d5a3288d56aeab48956ab533c8475695a514ca45a489e8e192b32511cad18e152b4f458c8b08a9d22ca4a9c83fd15322dd479e8f387daa52b1f8c3c2948ea7431fdc9cc875f274144c670b8b2d212a2d04a408b3d2b2a3dd48af95a117b642b45ec8ea7984e4552a47cdef20661d8c8465095a12a523aabad5751d4d552eaa59130a7bf4254aa593dea927524caba909525293ddea4995751eed449eaba9126a29b55d48a64f71aaea3dc275ad54b1d693a6eaba8e9a9c2742547095135aa9644d270bd0951c2d428eaba90a2a157524caba90aa9ecb42547b2514faaea524c8a7516fa92645ba8a8d151292641fa750d49322a23a82ad2d49314a9568e84a8b02ab43552c5bb4e379c6e283a715ce2b13c5567e71b8a10ab3b524c52b559ba9262962accd0951609565e84a8b06ab2b552c5bc5593aa962deaac8ce2b13c1563e30c873aab1b309c957558b96562c4cac3cb472b0d3f3e77b9275235d3e467c89108aad325647a195689e9f0c0416b81cd05de030c7a74ca98fb632a47e7558989f2111c7df55638fee01acab1553599d6414a919d4451db21f92a23d54b163a2c645988b451ef238fca23923316f253dca9a53bf863a399a849d00723ed38468a88e2b1c6e4254aba9493141e44a452c8a6d1d263a7475389e313ea282c8538a5714d245047b08e1b160e27744f88a071d5a2954532914322ae3864582935920fe3d8c708916b0fb634d474d8e8f22a645bc8b391631c2a2c0c58c8b2b168e38fca418b271626385c8498ea5277e3ddaac3cb272907552ca415585896216caa21cfb92616510a9f3d14b27cd41163f187f7266a163c7148ef0a9072d0ca414e358fca04743f2806b1f5d4d5e81e905d207540f6148903ca79f41b49e787e29a371c2468d4e3b9c761f8a8a8ce3722a24d5c3f28e3528ae28529abce37254e454271bce2b13d238daa49d4930fc1425684a87ed26ae41143f75151941e4542ac1d01724a137066e38dc11dde140aac0c7f50e863f4aabfc7db078616fc82d557da10e3df2abdc7dd0fea19b48f18545243555e610f82250ff155de33687809c5738acabac99d1dee266a9e6c7dd1bde40cc32a9000a08b41149e687daaae732f46f852a3a5461f6aab8c7ed038e0b5483b90531e62087401287f8aadf0a1c04a54b38fca163ca59556d8f1a1ed2ab5cef71f9155a623987e4aacf0c643fb5359963a2cbc5988b2126b22c5aab2c165234951768af90ad17b65172ab1c06f202e37b4ab0c31b1d91557e95884faaabb37943da51d38e2e474a95fc78f0f0a4afaaadc4291ff555667208f54a45b40d491655578972199c72d55558c32554e3838734aaa345e43c390a526d34da43fb54598b825162aa7c7f7022a045c88c9017238d544e3ef86a12a25553634f874b0f61552e5b98fb916e148fe64f923eaa933ba48f15547a5221402aa2c7010e223bbc27d545189f2514427d5543a9420c143d85541817637c2a9fd2911ea94e3608d938c9fff1f7c1418ffea66b1fdc2c793349fff3ffc3ef54cd87ce5332a3cc7e30eb636446c59478aa7b376c27f52f3a5e63faaa91c7df2356548c7c64de18f6237843db553b8f6e21d43dc5539a3563674a1a4f999a2e03f46828f98aa6f0f343ee553596263db45968b40a69f4d3c3f34c958fde3fac7ec821d1929547e334920d0cda1fb4140951eaa67196c3ee5531802237c2a97c7e7241246ec87587f7217e1f8c845926e9d871f743fa865b232636b4761552d830a062c87387e2aa571fd4a94c6691f7d549e22084faaa4b37a46f291e09bd737ac8fd55238d3a42f27f4c7e31cce3fa428051e79cd2202c8f352fda5fa1fd2652d3730fdd33a667c8ce9194954867e985410a014a2677b9288aa3f088415354c9a99239c29cbcf03272d52663ee86692931547627c84d72a374c0495b543d9c720114a1e91aaaa331d6c8f15487a90e1fb28bbc31d022645daa8bc117202d545608e8decaa270fac8d553a9895616ca957c7f7228e) (ReplayFast.packedGroup 6 0x485c1f85031ab0e40c4b2b809f038140c681896572bd2401c2d950319fee595e3f287e12cae1f8c089903100be1f6c3ee95a50fea3e9ca949291292156963f090310fba017c3ed83c100c639043f296570fc6044cad284b9293259148498fb5064a403ca7c9557240556963f296570fc61f9c04f934eaaaf1f743f191a32c8a48743338cdd1e8a1fb465a8df105ae0c1c8f65529aa521fd2849c185212540c63f087e52cae1f8c0898e711f521f72b2bc7e12cae390402f87db0fba0f04b1390310fea19a4a1892b6a0631f84b2b805f0fb61f749db8e410782589c21a84291e4a016c03190310972555ca4c90052b4a1fb432f8e091bda3bc47c894a12bfe1eea818c7e12cae1f749db87e50fc21f743f38e4100be1f6c1e09627086a10a479296110f76027c7c08ead0fed58463ee83c12bfd595e3ee96570fea1f843349610acaf595c3ee565386320d32b2bd5872cae0f043ed9653206252849f050318fc206dc9ec93210f61595e3f09653036e4f643f2965709f21cd494891710c3639c47aa87ed0fde046ca50830705aa40c4b2a8df0acaf1f84b2981b727b245c43f087e52cae3d541848307294239c408d9653036e4f640d687ed04b64ca499087bb214a4f147d894bf2bcd40c67fa8e4909a24c2c34990310fb54ca63f087e50fee4ca42c194bf0fb64ea401e87351f9a3ee4acd5657a52213e2b29c7e72ca6027c72a5329a76e4ca43fb5655808a3c9ab29c7e10fca594c7aa87e703564f64738815f1dae50bab29d2910fc213e41e080bd0fb540e63f187f5064a40e47d852f19dde4bc2abac54709f53ade2cd859920394f96ae193e51d6d56763fa87431f7d566ea9a900eab2b1f7434386930d221fbc81993b9200146e67d8883723713bc6774831b0fee160c77850f5882a569290ed21d21e9564eab68df2a25340143ee54418fc24ee4a2093b0a13b1f8405b909ca3ef401c0d491f69d670cac6f855a186124422895c7e1017e0c1c942515981d63f3275aceb522b144d689a912aa26f44d489b4eb79d6e5682acfd59f1d6538de71b9128ab47567c8944e2b9c5627da751ce2b13e95646ac889f49d373a6c751515ba2b6568a75dcebb2b253ae675c95949d673accacd5129a252566a758ceb12b39429e853959c9d3f3a7caba56518b6646ba9e4c185279148de91b87f4abfb57f43f2523da47a1f72a9ad5350fe9579625595e49cef339c73b538f8e064e3ab25d64b0fcd58d6b1a87e6ac6358c43ee5439a8721f7ab0ed61d0fb94e5e33487dc9a0334049cb5519aa321fd29a8d3510fcd53be6df94eea5173bdc945564fa522136a824c41f2091589eb1387dca8eb51d43ef4f919f221fd2654cca119514e169c287de9cff528473f54b58d4252d2b26c9ff01ba27f2b25c5751cd5562e3f68b23265e562a7d2c7831f4959262ba8e6aa8bb29944f8945cac731e14b1c564783ba1fe2786c6651e195916b1391a30cbe421ab21c3c12c824a5c98092b6ac83135c27c563f8af639aab1ecbc524862f1ab1dc4e31e3d58e634587baac6f1c1c39a50498cca4122b1ac4ab23f152fe33494beac6756943f156318cd2468aad2c7dd2c4e468c32f9032a79f36b47845621ac424f3a9accb2f26b22c8a757ceaf2b4958be0719202ac5b421c7a253759b9e4dd2815c7ef20564adaa1cc045287156a6271927d0a015206a408e21229138560b687e49ddb461c80d926e9de31fdc21490331de23bb2756d27f0e794db683e87ee9a9f1f6c39e87350e461c947c58d4f264e4db42825597a8f24a627bccf792b25386e70d9596ac471e143c19622ab334a4c07f4e19a2ae3864acc8f211d5a5694532916922c63854ad18b1922a244bc7b28b1d227256a489891251d4a306c60c91650e4245bcade91529af34a046bc562b96322c4c58d8b311656520e5939482a66f4cdc3ed5629a62a511ab13d07910ce3f22b12c4391bdd588e81992771be5588670295b1926224ccad8842b1bdd55a62c185b2a47b0ee491e91a0a7a74f4c98e539f92ae4e7cab4561fabd6454a828c94920a14cee3fb8793267540c681887eeac3b129c2169192a6771fdc2c79058ac1f583cacb4e3fa4221d3a891d1231c7e4cec5a252e38fde2d3c971561b8cda396ab0cce391fd53cbe79787e6a8bb281cadc4f759f161cf2a40ce17212a2cb45a18b3d29023dd4aca95a128b948f6219923cac2f4b1c7019238ac2b1e0c38a9028aafb40ccabe56139a764002981c7f50cb64c0ab08c7f51f7e3ea47ab51458fca2a74ade916322894f260aa81132791583e7b08e1aac1b1c0c37d9340abe757cc8b153f9a7f2478a9b3c74326cd582ea509284ac131e0c3da4e8f9a6a3a3ab03c6ff0e1e37ca91bd2371be558167118f08ac071f8405f95cf861a3d529f3d4811c2656549f395cea71b4e343f05601878a13e2affc73d256e13e487e8de51bae135c6f94fdb8fb6030c7ed9190abfb3b64afe8df0a6cf1c3c9b355fd86b641ea878d18723b540ae804902aa42b48542cf4ddf8e6a1cdc87e84fb1bbe1c0c87855fb8f0e1ef2a9fd42f2a7d3a7674e9574a6ff4dfc3fa55f9a386216c8c752e3a5c6511aafbcd311be1349e1768d26ab771c1cadd55f5a0361fda693cd2701fd57ce8b495f1940e56e4532535d86b24d72747ce9b1d1d574e3f281972ba541fe83f8ea49d1f3a94747907fa0fe)) (q (ReplayFast.packedGroup 6 0x478ca438dd90c2234f473e92130ed63a042a392b6a34b4694aeb93e10fb61f748fa87e124ae3d5402d87350e7a3ee494392738fee40d49ab8edd24e53f663c287871fb146963ee91a50fc2495c9449114a34b1f74aeb87e127b21c2c9f087db23ea495c88a87070e063d5480991170fde3904031805b230e0394794828319ee469484d87ed02d63ee4336961b07861f9439b918f20f2129425a918d1e9637546c48d3d0b8239ac3fb92931f3e15dc81a8cfd0ff60ab46f6847119c256caa20ce01023a32ac6f787e527c651d279ac66d0fd9575e78e95d6a7fb3a5c3f24f1d813e39b29c2c09f1cd9495e94880bd24ae1f6aaebc7dd2bae0cfc9c295d7067e528439a94430f614e168fa87e10e0e1fbc14193b9054e3ee46ef56338fc20c24a5091f5283e3b8415687871c7956d68fa95b52a761fdc3c7906b26ad4d067e990fd26821d44b1953a3a7461f92b19d6070f061eea822d29109f1575ea5095d70fb9396e8fa920d27b61fbc38392530e6a3ee4a2193570f761efc3fb55d79f2e1fb47df95d7013e39b2aebd20d27b61fbc383873528861ec2b1cd5b52c723f66a0b87e4a43b4b6c88850319416567a9d8c9dd1c553e563c787b29fef32b48f352e78fc6370c97351f58fc247d43fa8ff702b63e547624ff78fc23fdc8fa87f5060a4f843ed93b10fba0f0472090311f2a0a1c7d5921d1a263f643f290c729a237c416b95d7234548767fb91f50fc21fd41828f9527621f747c891090fda487472d4fd9a062344c7748ff723ea1f843fa83051f2a4f843ed93b100c6016c3ee83c11c823f646f683250636411432f91a29fb33fdc8fa87e10fea0c147ca903127c21f6c9d887dd050e0ddc1e08e411c12530467d8fd924c658ca7eccdf105ae341c3f695550fde01147ec54d185d60d641bb53b18fc23fdc8fa87f5060a3d547d487dc9fa30f2427c50319f2a1f847fb91f50fea0c148f6921d225240c2a60c2eb298140c63f08ff723ea1fd41828f550fba3ea43f04f959dee1f847ca87ef0fba12e481887e69f2b3bdc3f08ff723ea1fd4182828b05e60ddc76d87dd09721f9c0ad93d91f9e3e547e886b90e6943be12a90eea1431f840aa90a0a00b1f9c0aa934ea9bb53743f356279e0603fa9c5c7e3271637ca8aed14922b947d68fa87e7013e47d43f387dd0fc23fdc3349627200a40c43f793b129a2056c0aa91e30fc6151c9dc9000a9a31f847d4910ca3eb1f748fa94d10fde4e140da8f1ca9a31c1ca685385a3ea1f743f08ff70cd2589c80293850fb64ff479a815b02aa51043f153859bba495c9489385222606cc79a51f58fba1f847fb86692c4e40147d4910cac4f1f847fb8ef70fba12e425687e72c4e1f6c02f93fd20621fbab13c7dd09721f9c3f08ef72c4e40c43f756279fee0a2c3ee86690fc2443c6ee82f306ee3b6c77b84ad270a39041e09627008a469425c87e727b2129c25b92b72c823ea439e87351afe436c69d80ff0c2e1fec0ba87e508e247d40ad815523c657a43f151f58fc253b4809918723e94e8e94980dea063186c9ec8734a45f3b6468ccec91a32472a84ad2b526d15436785950c9d671fdc75993689c2f385c84a4ff78fba1f847fb87f5245e40c425c8669225254aca5085b31f5215d49d1522f8fce027c3f387e127b21f747fb87f50cd21f849179321200a1af439a522f9fee1fd4a9486690fc240c495e922f0fde4ec49dc84f92ada51aa6a8cd512b953fde7fb8f1d0fb93fde3f090311fee1f8c9e995bb02ae1f749ea87f7013e3c5aaddd3d31fee1f8cadd8ed71e3a1f7276bc7e102ae4f843ed9263206206dc76b955f0f6a4c8472087dd09720f042d9912929324874a00555fa2e21fb43c387f729aa1cf418e87ef26b655427cacf911dce1fb2addd3d31fee1f84a5095bb0fde3e5476b8f1d0fb93b5e0db93d89f2b01143f090311dc25294aa187871f2a3c743ee4f958fc61fdc18e869726160c240ab81ad036e3e747ca8ed7026233a29e9c7e10fce4f4c04f93d8ac174a4427f53d3a7a61f72693cd270fdd4f4e3f3809f1fee1f8c9e98fa90fc14f4e3f087e702ae40c472a91791dc21ed47aa90131dae018c9e94ff7a0623fdc2ba85b309721f727fbc7e10fce056c7fb87e12c161c1c3f787dd2772557ab05c7dd0fce45c408781112c161f840ad919527763d543ed8e410782589c21a84291e4a58443da51958fc2550c18386870d261a443f79033277246547209626a32b1f8434987ef2772011434886870d2e4c2c3f6815b1ce24c848ca8ef7013643d4aca87db2546479c90e81c7004a32fc6489571258a3252b05c7dd1f521f82913d22721194f36846874b206543d677b90f5279948967c587832099588eb1192249c9744648e550318fc240c472587e302ae05543fa87dd0fce19a425c952922523ea4b054e4b9c961f72a55cfdd29561eea995c7ed16464cbc709914aab0f55749784e4b9c9640c43f084b9276e561c3fa866923c653443f793b10a8216caac3c7e102b6561a725d0310fc21f9c3f2815b0fea1f743348e570fee062c8f195e91c96027c84455e98fba390402f87db07824adc2a396269c9740c43f381b10fc21f749db87e502b61fd43348e570fee062c8f18e4b0e8652847d494d5237a1fbc9dc93b121fa151caf48ca702e24caaaf4cee91f761cf2b2bd3690e7940c681887dca42f) (ReplayFast.packedGroup 6 0x390402f8135025a1f6c94183c1298641e2a20c7e12bae44543f3815b02aa1f8ca208e590fed51069b395d70fc244543f381550fc61f740ad91f5013e1c2439a8ddd1f7e478c7d48fb90fb652843a2875b263200f48de87ed28824d5a9b3d5d70fc244543f381550fc61f740ad809f27b24d9c02f87db078257bc3fb87551d5a3f4a73ed243055143e638a871d21f157be3f09367222a1f9c8fa809f0fba57bc33687ed00b64f649ab8fb90e6957be9b387e12bae44543f387dd02aa1f8c720805f0fb60f0483c815b23c6151c95b53679d7a4d9c8fa91150fce027c3f093d915ae2974aeb89e902aa1f8c8329591142a568c536915114ea44b489f8f6512921f748368e9502b6312c6308bd52bde39f43aa93031cb21fb459195810cca483482493db054e0aa4b1e87ef169a490c9c5958d266a1f9454f8f43254e3d8469a8a0b1c363a7c853916b13ba29a44f88f6b140e455cadc95bf14ca2c748b48b2f22c6448cad78b19288e562c91d906b20b94e2e3f1875523ea1f9c04f87e1070a4d5c1c08e350b1e1cf47668715271557beaf78ebd0fc2575c88a87e702b6312c63090831c8647d43fb8f5f26ce027c9ec89490fba05543f1906d1d2a419453a89e915ae2f5452e866d0cca196c90687ed16460a9c9d39049207a4d5c98587ef169a38cc7008d351bde3a7c91d89dd13e2386408e8fa9237a52843d84e19ab222854ad18a6d225a28348538a691ed644ec70d8c270fca2a743d893e322ae1d0c4b995bf2bd62c7470c8b2f1db957be3fb87e12bae44543f3936723ea027c9ec81550fc61f740ad8fbf23c65284af78fa51f521fb48de811d26ad57be75e95d70fc244543f381550fc6056c8f1875b1f7e1d149c0959d189631848418e4323ea1fdc7af8c2726ce027c9ec8a7514ba27a48329591142a568c536912d12921f748368e9515ae2f543f28a9d2bde56f49cf8f6113ba282c69a8e1b13e2429c5038a692b723dac532915722d256fc8b18b1d2b5e2c64598935f0fda2c8c9ab8b2b1c022d1c6f793e312e63ffcaf587ef169a48ec909535fa22a575c3f087e702aa1f8c0ad91e3013e4f6498cc7dd07924c6439a4fa58fba0f2439a931989f64c6476a92878a8e329a911c4450a054d9e3f091150fce027c9ec8fb90e69484e7bc8e189dbb2d147bc4e7d8cda396288ad5d7222a06d47364eed8fda574e11095d30fdd445688a8eed1cfa3b742c192130fc2017c3ed87ef26ce1f7402d91f524464d5c97292871f49484e3ee91f5050601149d4909a9dbb1f8488a8e7d00b647d43fb903526ae3b743f68f490fdd39f63f0911500be1f6c73e87dc9ddb1f8488a87e32bae1f7402f87db02aa39f477687ef19be581e94392529ddb1f748fa8283008a3ca484d4cdfa3ea1f8402f87db1cfa1fdc81a8edd19bd39f61e08e7cab533ee488551158fc21f7492b9114a09347d413f8257054d445688a95d70fba57943f791f50fc241243ed803d2b5220dc0ab8341237a1f8c8c3901b1dda1d5480a843509de138cb039213054e0aa413f935f0cca1dd4b1c535f8eaa1f849af87810e8a5814a209016a4273ee4b1b55a9a22a575c3ee95e50fde56a4aeb87dd2bca1fbc9099115250a52848da8fd30cca396c7008f149cb7528472d87ecaba73ee4b1b5049a22a575c3ee95e50fde47d43f0904926ce574c9a085830eaa51d441b8157068246f415382a9230e3f64985827f24864b9c71d8f090dfe0e141c0901724e638d2a3ad11526821d542c191f50fba575caf287ef2ba64d9c3f08e591fa64834a5082a7055246f4942930b04fe58148c38e3b202e0e141c086ff2ada38d28ffc42b23fd4d06aeb87dd2bca1fbc88a87e3250a52843f0815723ea574c9b383c1236a4834153930b2681574e7dc9636a22b575c3ee95e50fde1fdc88a95d3195a3d243f64cad8fb600f43f080bd23ea4d5c8f38ca9195a51d404a91bd2942507c9ec8f28aba71f743f092572bae574c88a87f723ea1f84ada815b106e522c8de811d2c921f92adad5b52bae1f74af287ef26ce0f0482495d3222a1fdc8fa87e1286e1fb49ab8e012bc652848de9187023a1f942ba8f4d25ce3a5c37f90f8abc74d9c1e0904925fa3efc87c865b0dfe37bc34595e2a86f575c3ee95e50fde4d9c1e095d3222a1fdc8fa87e10cda50dc9bf94a121f246f437f922326ae380408e93fd1dfd56d6aeb87dd2bca1fbc82491150fee1f840ab9213250a1fb4a5095b4aba744543fb87dd2bae47d43f087e302aa574c3ed80bd007a484c3f6935719523ca47e655d38fc21f7492b95d70fba57943f790490fc21f8c0ab91150fee484c94287ed294256d68fa935719a6333c81e8fd31f7e3694ada95d3214a54ea88ad5d70fba57943f78fb92c6d484e3f08157250a5284a1b55e5a3ea1f841419439008a4ee4af28e7d054e0d0490692130fc64fe42d952138fc205547944e7d9f72377ab02c7e129421d148de92432c0956a63f187550b06560492995a91f153bfe77f8fbf2a321d146f751a58506011404a52738fc615d4ab6938aa96f1f948208e35261652da78ecf292871575e3ee95d723ea1f849f087db1e3a1f9c04f83c12c824f6439a8fa90e7a43f47dc8f551f16016c9394f1d9e3a46926ecd00b0fc5337e1e087ef0fc2016c72091f50fee40d49ab948b05560aa43f6905d241a337c70390792712))) (q (q (ReplayFast.packedGroup 6 0x4f663f093850fce027c9ec530189f613e42699300a70b4e1404f8e6ca70b57943fa93850fc23b1c3ee805f0fb60f0488b805b23ea427c93451179f72377a84fd385214a427a763cec7222d427e14187ef0e0e427a70ad1ed1a26442288bd1170fba38548de8fa90fc138563f095e50fea38540ad8f1d0fc6592c3ee8f290fca4edc9c290a502e2427c8cf4e15a22e1f847aa8fa90fb9445e3f09117252202f43ed94c509f1445e3f095e50fea4e1441b8f1d0fc639c4a5293d9222e592c70a4f1d9e3a3a1c9424f1d8fc257943fa815723ea528418487dd1e3a3a1c7388f23022e1f94b19942527b20ab4b1f8e3c9e3b096c64787ed2aaa377c3f794191e3950767219146a9c747d4a7182a6ab3b3b3c7d85385a70a5674af287f523ea1f84a0e87092962055c0ad87e31cd63cbc71a87f729163ee4885541dab3a57943fa87e1283a1f946ec815702b61f8c7a18063025a4ecc7354f43ab3a1f743f095e50fea50743f28dd902ae1f8c0ad8f29276e2b5454f8a5d142a4a9c71b8a6d14ea44b47b08e1b22a23d8c7b289e920ca564450590a714d23dac7a18e9312e63a744a4906d1a6a3a6caf589f31e4256e4532915322de459c89e95bf163a44e48b1916522b62c64598912328721fbcaaa9649199e3344669811d00d640dc8ac91bcac9357943fa87ed04b650e43f79649222a3aac39a5115984e579462691f517aa09fc143905d1ce63184ac59114ac9357943fa91f529163ee439a53b7a76e1f826ecc7dd0fc252c47d493b71bb15076ace95e50fea1f84a0e94b102ae056cb2487e2a96357943fa91f50fc24f843ed87dd0782590439a873d1f5243f47dc8f551f16016ca4587f6a83b1f849ec87070fde1f74a0e8f3928715076af287f50fc239acb1f9445283a52c2888c7dd085210547e453b38fca57943fa90070b064ecaaced59d013e39b2acec7e12bca1fd418483072b3a444481a87e50fba49249d49007245a160cab1922f240149263ee87e12bca1fd492493d9206a1f9418491f5205e4104b1d87daa49340d43f287e12bca1fd418491f50fba3ca481790410fb64edcb1dd63b07825904924825304b64a6c3f68131026e3b54ab25249854e0ab47dc901724921fda81ac7e12bca1fd418294a10aea592c2d993d90f621ee4243902f0fb61f741e095fea2235284a125565aaca44429d9d5631f5d56763f095e50fea20dc184830723ea1f8c3ee959d27664f6481a87e5022606148e48fb5243a444467182aca06b1f8c3f095e50fea0c1441b830929421ee43c387f71f3a40d480b81171f5239c29d9c7e30fba56743f095e50fea0c241838f29205e1f6c9d987e5022647243f187e10fca044caf287f5106e0c241838e6b1dd6590c90e9496a7671f84af287f5106e0c24b1f8e6b0fee401ca2294b1206a405c9d9919eab3b5284a1251c98fca0c8c1928ed923915596aaa87350fde445c0229564a45b1f8471a85831c7944a63fb9017055e472c7dc822122321fbc3838738a6cf53247f455e59d8e47d4af2920d26ce0a1c1538fb90fba547c3f787070e693a1e3f09291017a3a1c27c4e35a00e15d471a5079994e41e481783a50fb5575e8928e43210557963f095e50fce575c894809f27b21f74916815b02aa1f8cace8e591f7e478c3fb87450fc247d404f9367050e0aac81a875b0fba1cf47d49319237a1fb48c393571c0241cc08e8cab1bde394cab78de9007a4b943ed522d8fc24d9c8fa87e7013e0a1c15593e10fb61cf49c88fa92c8243f4916910c99bf4e243f75129abca1f9c04f87e11f724f6439a55d78fc2443c9b355e59d8e47d49b382870fc257943ee95d700be44a466f87db095633dcb0387eeabaf1f848fa9367050e575cb0d82a72bca443c3ee834124ae47d414387dd250a1f8c72c87f726ae32b483983c128e157969b382870fc21fb488795e522521f7493a837705e64934b1b87eeabcb575cb0d87ed0fba57947a487eeac371f84b0d8ef722521f7484d92571ea9426e9b3910f0fc1586e8fa9367050e1f84155961b0fba426c9f087db272251c467b87ef24d640d4b0387f6a4d74f843ed939124d5426e9b3910f0fc1586e8fa9367050e1f8488793e10fb64e4493591290fba51c493a961b213603ec1bb526b9eaa4a4427c561b8fc24d9c88787ed050e44349f0961b0fb649d41bb924d05e649aaaebcfb90fc2575c04f93d90e69575e3ee8fb92bae58dc3f755d7a6ce0a1c3f082f3221e3b1493a83769d7b4294b2b558dab1a3af2957d2af1d7944569578ebca107420c75e5147a28e3af29b3d367222a1f9c3f095d70fba5104336920d02b605547ca87f70fc61d547e9874323ea1f9c04f87ed274e1fbc389873d1d9a1c549784f95a6ce47d488a87e7013e1f74a20866d0fda48349d387ef0e26196c332938b26ae0a9c7008def1f2a4afc84f538b9f721cd27cad36723ea44543f3809f0fc21f74a20866d0fda48349d387ef0e26196c33294c326ae0a9c700930b1bde3e543a1938a9f2b1c4c7888f95296d4e2e3f095d7222a1f9c3ee94410cca196c33687ed23ea027c9b3920d274e1fbc38994c326ae38046f782a9054e4c2c0aa87e302b64e2ca5594a10ede57bc6e184ef24da140422290f1250557be38992f10f16427aa55c73d29561c6c97554c39f721cd2a20d3672bae1f8488a87e702aa1f8c3ee815b2882) (ReplayFast.packedGroup 6 0x1fdc2c1901b0af64b6e96d90991f5d40de81b8ccf25661fb412d94a1060a392c3f78e550fbe40dca178697199e3b848fa92b30fda0884a529347055e06dc39e900729420c1472587ef06120c1c41b87c11bca1fdc89490170fc6045c18e93bf1da64da464f82f71e0632cc9b39068a567506439a50379caa1f7c81b92b3214a408434f868f0b061f8c2bd901b060a1c2438590072942392c3f78e550fbe0c2418387dd252e0ce419b83252466434c8488cff0fb637b49f784191c023bcc7e452978fba15ec3f285830fc6406c18287030df6401ca508e4b0fde39543ef8309060e20dc94b8fb5278e546c7d48dd90fb6372c68b90d309f54ace81b857b0fca160c3f1901b060a1c0c37d90072942392c3f78e550fbe0c24183883725663ebc83d8c9724663b6406c80d1252e3ed49e380cd1a3e55cc6ec8caf1f6255e49d592b7287e1f6c7f29052a06f333c18287090df61c2c80394a11c961fbc72a87df06120c1c41b87f722521f8c18e9037204242947ce8ed3202e045c3ee93bf1c7a3ea4b1350378fee20dc18286fb22521f8c18e8ccf0e061c2c80394a11c9639543ef8309060e4c2c34f868f0fba546c3ed90d10fda506466f551b8fba10641e08fc92a3655f2669cda728693346698901e999f333c76252f9852e4be2667ce550fbe12ac3ee56499f721cda848c04121214a363ef83e7251950e61e490fca2b71f7c6c78d93082650229d9cef70551440e34f91029e8718547c352f9852a4be26ecc7dd095648346478cab194e106c8434d0187ca10647f355f98fda3ff4afc4d2b9a5634046f84e358fca42f46f7878f23e155ce6f88d171cce160c2d9553f88c212047fd91a09c973954a5a87de9a43395479487dea6b32c749ac53bfa77e1f8a866c7db1c8243349514dcb8e161c2438387ef1db2010407f5129a2521f82a2ac3c90fda0f043ed930b0d4243443f782f1267a434a894c7f71caa1f7c8949455036e1f749d48dcb07821f6c1e487ed004e15fc25583bb191e329469087ef0442518c39e87351b0e392c985953f0d2e576aa9fc7db00ba3ea49514e4b8fbe50bc87190c89a4339543ef93a90b0215fc25586a1285e1f7c87191ab2432184c39a4ca58e161c243838ca4a8ab39543ef87dd275215d43f28dcb07921fb425587f70fc25154690822121b34364a6154559caa1f7c3ee93a90aea1f946e58c8f0fc20f243f6934707821f6c01394551c961404a9f870b0e121c1c3f78e3d21a63c9c0e3935b05aa55caa9fce550fbe4ea42c0857f285e4c24a1294a31a7e407430b87349c9739543ef93a90aea1f9480383c10fb61fdc9588eef285e427c70590131eaa046c80c8e4b0e7951561e080bd0fb5348664783c90fda4d1c1e087db055234841539019051a5154958942f017a3d52a2ac3c90fda0f043ed850128fe5154a7f93af0fde1c1ca9f5455a87e556408e94549e5f0f243f687df235647aca7f8d3f275e407430987eea2533ce43ee4dcb89f249b47058dcf1b9644a2877c2d521dd44a627d8e550fbe1f7425587e11e524ea4ab490bf0aea43fc29f87f70fca3904a1f90e30826329c9c6948b023a0c24a17963f241a1a5c3478ffb22521fb2735d64124d952c6269926c9c7b01043ed84ab287958fea5091f4a84b12acaac91ea9b531a3c95f87b49b47368c6d491a0a567401c2c1857b25661f8ab19d29101f94a1638587349d0f186c361519f8782009c3ed53b78aea16cab25c0d7020944de5a091531eda45bc89b916517b63a94b259132a22f186439a50d387820f243ed87ed004e39327f4ca072bd627ca919c3232465424e3f190931fd149d693a90d30b65417e82f911723a9592eae18e1716793c7628c91e0a13f429486987b4a22f073c3f65047a08e1f6a7e1c7dd0cce3f0ab0fd16922ce29dc8b790652c3d3b1e0e590669cdb0a648eb4caba41a323c8d1532d8f861fda83cd2bf0f79469605c80c31be1550e27b91daa98b3b448f954e39f721cd266fc3c91bbd3b3e76787dca7730d4c1bb548ba14a0d4c3dc5601991e13e2767d19310c23f22afcd5f90fd951b6ae995e4a7c315148c953858f621ef476d8376abcb54ac153920d1f7d47d698583730f614f66884950f0559395672a93d923ea57943fa93850fce027c9f087ed04b6530c15353e1a7b247d4af287f50fc24e143f3809f27c2017c3ed805b28da483412d8ecf1c12580426b84cf1eea1fdca4593b91f72337ab00c7e127c2017cb0087daa0bb0bcc3da546da7b24e143f3809f28d939569ec95e50fea1f849c287e7013e056c72a93e100be1f6c3ee83c100b609dc82e8ecf24424424a7187e306363ee471387f721f21cea9f0c7e12bca1fd49c287e702b639547aa929127c21f6ca6284f89cab1f8472a9291017a1f6ca6284f89cab39543f795e50fea4f649c287e723ea027caaa87ed04b6550ca6182a6aa8757943fa87e127b24c2caa14e558fc257943fa93d91caa016c02f87dd0fb64694906825b1d9e1fb470493b90fee4c9c7e853b98fc24e143f391f52bca1fd40ad809f0fba4ee4141935329161f8ca038fa70b7a40cc83c51a5a3ea0a0c9ec93850fce027c1538fb90e69395602291f505061f849c287e72bca1fd40ad809f0612395485f8e71234a4cb48c38cab02be1f947a3931d0f0e1e343f187f72916405c156920d191e501c27c8dd124d9)) (q (ReplayFast.packedGroup 6 0x47e63ee8e550fbe12ac8fc87e30b0216ca8fcc7dd1caa1f7c255883502aa47e46b491931c8246f2a8cc7dd1caa1f7ca8c81551e5154663ee8e550fbe12ac3f185b30fba54641e487ed233e1fd4a4d8d491a8e39543ef84ab27de1f6c80385750b063ce40d98ca523c6427c39a873d1dd2425c86490952032104c7ed9267255643eaa4dc7dd203a546672a87df0fba12ac79c93a902aa4fe43f151c38396095c83351f78fba39543ef84ab0b663b140aa87e32af61fb48fb8d8f23861f743fa8669270239543ef84ab0b6651bc3ed951927f2478c2a28541232651fc2808e410826106c8de8def0d12526c84f9468a3871f7472a87df09563b140aa87e3036a47dca3787db1b1e1c249c5903d238602f49e151c39c825124a2591c2a7871f7472a87df095616cc9e187e50e1246f408e903b2616537c81f8ff52b0e1f7472a87df0836104c25593c30fca047481d930b0fea16cc84f9469290a4fe4906865b055237bc80b878b04fa1ed2a34c4d3099a461c27b843d28d23eec39e54df8fbe1f7487f94ff2a26537aac3d30b0e121f7c25585b30b0215fc3fa84f90a02150427791e3088e53f479787432b0e1d026c7c7dd1caa1f7c79494a10fba363c7cb87ed1c961fbc72a87df026606d40d98fbf241a574ca36933f2c7e38f4a0a4d8f8fea0c346c787e3025e52843ee8e550fbe12ac8fb8fdd221e43dc90687f724ea340c9db92b52bf94ede3ee8e550fbe12ac9db5275a4ea1f72681cd0326d23b4cb2b92531a221fbc869960ca7d31f743fa866d079213ec9f4921aa77b4ef43ef4d8f82aa1f7472a8f290fbd4d769ae87e49d1f1fbc1408fa0a8bf3a5474e8ea31416429c5348f6b22ae56fc4ee89f1140e56e4532916922c656bc58c8e3714da44b47b08e1b22a23d8c7b28b1d22724d64891958b2b8e517c747550b9b1a542a918d3e30f7248c43da4d459f0635143fd4e7fa85e50d29ded0bd277938fe71f8e7ea88b15ec2d95021a8923d52a8dd51b20421f7472a87df095640dc762815b2ae616cc6559007288a1f946c78dd91f92468c6d394351c72148cab393af0fde3e34a5486a10e0e325c6ab94010fb61dd47048dbb1eaa404c88494490f6a406c6739560a75f1f7472a87df095640dcab98cab02b63c9c9d791091a2638bc16b87ed2832377a717cf27218e37c29d7cfe50fda0b5416b90c71be1559ea8d8e550fba1f7c2558d8f206e408476295731bb23f248d18da7286a148c71c94450fca32ac0ad85b326ce0d347f287750fda325c3f7935b1e4e431c8098df12036559a64bcfc90fbe3e3486f8d571b7650026ecd4450fca1f7472a87df095640dc8108ec52ae632ac2d9951b10b21f6c6ec90d3192e1fba6ecc7dd07921fb48cf87df05aa0b5c6e58dd90e7a538c39a8d8121924c2c3508fa10fde206c9d781c7278e3cfa6c7d4450fca1f7472a87df095640dc8108ec52ae632ac2d9951b1b1e3634702869f285e47ac71c85231a7e359ca0083c910b20f1c64b87ed0fb6481c3f7919f07de4d6c11081c721a638bc79f91e905aa4cf423a8c891e56043c7f8807500f2591aa00cd671a7e056c3ee8fc923463a647fd936722121fb468982d71db2377c27d922b1a9635f469d870b1bb21feaa22c7dd1caa1f7c25585b3200e40dc8108ec52ae632ac0ad951b288a15d4a0092331fca1fb4ae982d505ae32e48d18665251132e63ee8e550fbe12ac762815b206e4084ab98cab0b6650047f287ed2ba615dca8d8859078e0eec3ed8cb923563f9c98586a11f0e3e843858dd89973546c42c87db0fba40dc72a87df204212ac762957302b632ac2d994011fca1fb48cf923305ae0b542ba87e30af61fdca2290071c72325c3f793af038e40648f48d291be2045465c93bea5131f7472a87df09563f248d1865b281250d4347933f1c72148c6f792891f32508c8ff557382b65562a42c4d32909546e3ee8e550fbe12aca8d8ec49a3f09f413a87f7202e55846f64d459a8a14a2a8dc4f92a36325e3ee9021206e056c72a87df2ab212ac35091ab1f1a0eec3ee8e550fbe12ac38392530b661cd46c08d670c264862a8dd51b0fba408481b815b1caa1f7caac84f907921fb48cf83c10fb6323c25587ef21a608840e3804125464d6c16a8f3f0a0239942d993c7284a46ac6b38d3f203a376438580ff197b32f4afb8f9e9bb31cf46c38734a78f4c2c34b82af232e33949e3551b8fba408481b815b1caa1f7caac84f907921fb48cf83c10fb6323c25595130fde08840e38f3f2216140438485b31cca1cf46c390c926161a5c1578ce500824a8c8cb93c799ea5122779c157063a46da919c7dd1caa1f7c2559037288a15d43f181572ab232ac1a652978cb210d465350218fba4a4405e87db078213e29b3c15b23d932ce2408fc91966468aa37c7dd1caa1f7c255946f07ca10641e093ef1fce3f24659cd971b4e506a781c8131d954bee97d90bc9e87458cad38a9f2bda57aaa54c7df0d4252a2987d5bf0e0e1c249718a15261d3c063f786a11e01530613a94c0a387544c3f7536d8e160bb49b654af8d4252ba8e6c7ed239a470c1de8f42a2534a447208e709dc31fbc35091aaa9931344a64805d0fb550be3ef869f083646aa7b7c7df0d1e3dba859c7dd095642ca959c7e322f24efa667cdbb235940de72a87df206e12ac3ee5037a06e16ca84cd007202e) (ReplayFast.packedGroup 6 0x27c052809d0fbe1f840aa87e32c3e1fdca4d8e4128a61064704868f0fb602f465287b10f7a333c825878f1c72425c6a1829f053632a4ae481cb1eb1526e3fa87e102aa1f8cb0f87f71f7e027c3ef952b013a02943329533241a06c40d38ef71f2e1fb495091eb2356502495c8d4302563ebc852904b0f6d350e3f28e390fea3efc9068fd30fda50543d88d432916526c14f829b256a3ebc9fd92010fb604bc06b938527ca41d2950d30b0d1e1a848818def0fde3f2470082211fe6467c1e095c90fb6072c03280bd25413f1e8f587bd1abe3f1a9c6d20d1f7d4ede3818df29fd33dac8a18a7714ca41947f495b8a4db0f04281561f8fea1d547e9545d9d365174b0f564187825904936511180ca44443ed4e27a296389c6e386fb276d57f612a82d706993af675e87b8ab3b1fdc3f087e52b3a3b64afe8cff271a3c6c863559d8fee1fd418c959d053a568480b559d8fee1fd418c8ec923fa0d74688959ca6731fd48f690c72671452e1e08e2724d93a9e8339016a13b1f843f2909d256a52847f187b8a9072a7c3f292a71c6e29b48968f611c36564450590a72bda56e45358f6b22ae56fc9ac8a6522d2458cad78b192bae2d1c5898b2716863aec7508f631eca2c7489c94830fde2d347b6915f17b63a9c5ec90ad2b862cf48a5921f1c2641fcaf58d3526c625629f2c2f920ee34448294d498fde0bcc7d050d985523bd486c4d439fa6425c7f183530f7146a681e8deca50f4a1c27d54318fba0f2433684fb2862329a7b4cf690fdd3ade3839493a1221fba75cc7e320ca449475c8c1b18324b1c38d82fd1c16524c6f9527d8fc649fc39187150fbe1d143a187551f163bbc280927d1ade1f2c75b91db2912119c220843d2352350c8eb4fd787825832a81c7150e794c463f08307017e402aa5dc7db09ae171ca5d504f8fc20174827564b806e592a911c7e31f163964271927d244649da7a2c7e5217a1e1c91887b91ab61d0ca6250f9a1f23904a5487ef22221fdc3ef87dd1fca4fbc1e08ec50fda199432d8fc909f2055473f84cf09ae088471c8f8b256e1cf42a4870b0df64e3c70f8e4f1be6421c7068f45022a044c3f294cb1a4e4c447f550f9a2221fdc3ee87e325be1cf41e08e2721f144463ef87dd1e723904a5487ef0fbe1f7488895030fc6063c7f293ef07821fb490686650cd2196c7e48e7f044238e41ec83df1fe613e494892b71bbe399469d8fd70fca3524a65868f055e37bc1488e01084a37b43fd8e1f1b0e1c2c39e4dc19b5a54e2a81ce41284e1f743ef83c11f9239fc21683d907be0f0495b964125be3bbc83187170e79444672087df0fba04b40aa87e327de0f04a1391110cca3f246f7910323d650246dd92b90fca062c7d7835325be1ed27ebd00b0a92044ca508cdb1fae540aabac7e7031e05548dd51b38fba19b41e491b32aea329aa49c9e90fc629d48369493215e0f042678dc09d73452c75c93e51a45427e77b809f27de1f7a6f5cdeb1e8d4bb671c8041277a1fbab0ccfe71f1a58628c5c7dd1caa1f7c25594531bde464c6ab918aac134ba4b048df2a1573a94855934d153d333e66787bca0471f7472a90229e0f39543ef87e50af63c1c3c392eca06f40dc3f04d4782ae47da6a4c7df0832196c3329408a93753346b4ce3907ca03f2b14c7ef169e58a2859c9592572255aa8cc7450d3e1ec2964c79f0df64b2297dd48322494b7696e92faa31f3ee48c755df8d1e577a7b4c0412bb13c6e66d8deca65b2f1c7af932cabdb3a5474e89dd13e2281c79092a72bd657b43f255f1a2ae44f454e9169254e57c2a41cb1b16262cbca414ef98fbe117c77c55adab223a5474e89dd13e22834acf8a6d225a3ac45348f6b2276386cadc8a6522d244f47a195ac9c3f1fbc13d822103863faaaebcb2d165653dc5895617984e5634b0b87cd2bad387670e8e1f1e3558f67af963d0fed554e30d9552ac6f09e41bb53b79f761cf2a4fce550fbe1f847208481293d519e72a9466a6ef461c8094f2989561f729bccded289204849bc51f9967248ec2fd8f52a5af4b5c3f153ebaba640fa83fc7e5153e4a9c83f549da9420da4a4e55cd9d4a4584ae64d218fea4e04933878b25e147de3ee91f71a413a3e3f782211d1d47de3ee91f70fee39543ef84ab02aa55a43f14e7d84fa39f2b1ac57b2c694f869f091e2a42b36046e99214a38b1f6c3f786130e0e17bc81391c51c724fac8c854538826514a8fbce550fbe1f748fb8f39275205542bf87e2a3ef39543ef87dd095647dc76281b302aa1f8c6c78ca525be1f6a6c7c7351b0e1cf2a69c3c929a535468f18d51194d47de72a87df23ee363c3ee84ab0fea47e4906866d0cd21fb4ae98f290fc64ddc98582a7036a3b129bbc7dd0cda1fb4ae98669241a39543ef84ab26ee1fbc71e92571d8a4edc2d981b503661f94a0a82a705521cd413d90c9202e390482753778fba19b43f695d326ee39543ee87df09564a343ed86650cd2196c90696371d8a16cc38381b50366460c15390c906ea104c2238e4b0f6a37bc3a1878b24d94dde72a87dd0fbe12ac94687db0cca196c71c90fb26ee46ac6f7844708ce116cb1b861d1ed13ca63ee8e550fbe055479451f99caa1f7c6c787dd09564fbc3ed80bd23f25464347869f0d421fbc02090b30fc6055479450b38fba39543ef84ab2166541c1e48e4129a5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5154a04907f23d62f54ac88e951d3a27744f88a0d2bda3ac45348f6b2be256fcadc8a6522d23d0cad78b192b3e29b4896913b1c36454489f8f65163a44e49ac8c4b1f923a646da8dbb178e571c68a81b1194a41749b94d15a41a547c15382a918c209ec80b958ca75b1f840ad87f529361f746d08fe50fda071c05e87451caa1f7c0aa87e3284e5824a59945523d64ae48d58e39281239349d68f3f025a34549be82a7055233bc67291f4a6fb069c0d88faf214a4df2a2ac7ed0fba1a8488193470fde3f240d88221233e0f0486994550fb634540e38f3ea9671f7c3ee87e5281242f43d487a10f5a1a3c34b92312a0e14dc90694b325421fdab04c7e102b61fd4a4d874502aa1f8c72a87df0fba36843848ddd2c1250c43ed87ed1dca509ca89938b272a53f43f293e32812541c34b920d25414e56a4d87dd1b421f8472a815b0fea37747d487df02aa1f8ca1887ed1dca509cb04818b272a544c3ed87090e8a4e2c69094fd0f6a346c95054fda9fa35229cac7db2a261fbc02087450fbe42943d091ab23d6502429192b928423ebc09693ac9dcb1f840ad87f51caa1f7ca4d81550fc650c43f687dd1bba1f6c7d496090e121d0c3a291f71b42528477b84ad27163b940c5904f1a42423c81f9347055203dc39e87b52032405c6f281cb272a467c8c84ee58fea1f7c3f28ee52702478c978878d27e13b963ef84ad1dee483432d8449268e42f49ca956d1dca4762b04c7e102b61fd4a4d87430e8a05543f187dd0fee39643aa9609260642fc96b9223209958263f0815b0fea39543ef949b02aa1f8ca1887ed0e121fdc9c587dd1cb219a490687430e8a3bdc22482a705524d1c87e84fb272a13bcb0a960904fa490a981c7e102b61fd472a87df293605543f194310fda1c243fb938b0fba3964334920d26061d546ee87db0e861d146d094a12a261fbc0e3904528fa419c15792432c2a3bbc9ca947f088a43c48de547d8fbe4c2c14094cb23d61ed495c90a528fa4a72822d49b0fba368472a95130fde1f840ad87f50fbe05543f187090fee4e2c72c8669241a4c0c3a18745025a4114157930b0502532c8f587b525725392822cddd0fb6019438481550fc61fdc92196151d9a4bc2b0ad6150fed34860c587e102b61fd472a87df293605543f194310fda1c243a18745241a095c128938123c64bc43ad957b1c0234846f790450d1e36caabdd0171bda0d7484b4db79f720aa2ad5d5ab21661f7a6d9c6fb0f161ed28fac7db038e010413d90b71bd955ae3ee9347220655aa9bec04126fa469407e941520b9473e38f91ce9b43526c6d08e4113d252843f08a5d1caa056c0aa91f722a21f7c4b887f5189625243f18a7515ae219420c874320ca41b43ed95911d2a3a744ee89f1141a567c536912d227e3d9405e95ed237a3ac48c38a691ed644ec70d92671b221a3c8598d352bd647d43c2878b0f1e36cc6db8dbb0f46420c77787e5153e2ce48d690fb18c24a9c8ab8e4322a656fc7579359163a299489c916922c656bc58c957b0ede10fc8ed557b8fee1a3c05e815b23ee2b5c0aa8a750fc627a48f1957b168a575c5a08ebb178e1fbc5a683eb142a41fc70b954b22623a1c5ea51f59caa1f7c3f0815b02aa1f8c933868f1c82526ca5084190fb602f48de9187082621946d091f51cb21fdc7c490e506a605b43da870b0e123ada872c7e1017a526ca5090e51caa1f7c8de918702b61fd40aa87e31cb21fdc6dc91e31dd21a3ca4b92ed0fde0104abdd4d3250d4bb63fb87e1017a413c80b87070f6a09f41bb82ef2cad3e263ef868f1b221f6c3f290d71f124bb42c6957b0b164fe43f6919f29a6471480e4db9a17e36e2a4bcee90fee425ca4b8db98316435a8fac7e102b61fd433687ed1caa1f7c0aa87e324ce1a3ca4d843f1c82528420c87db017a46f48c3876f23b64ac43da904b211a42fc3a18eef09c613a4223886523ee368427c91f50fee36e4b2784dd1c4a474c23f873d1efe379c73691caa3a71f7c3478f6f235a116c2d04db9a5621f7c3478d910a4614747b791ad2572119c6dc845b2402474c83180ed1bf2187474752679caa1f7c20987f528a6196c93351f58fea395493e873ca08b1fd472a87df2702478c9788ee927e2371c0c583531f761cf2a4dd49b02b61f8283cc03d00821f7ca5a87ee9e631f6c3f6802523d23224798552985aa0b5c76c4daf8f721ec46cb8daea937526c3ee53b78df64edaa4dd49b0fc605543f0549b8fc2526c72a87df0fea3e5c3f68fbf241a4d1c32d91f72a52111ca2984190fb641e482291f4a0f342246529078aa531fd47e995290a76526c7df8e550fbe3e5c3f6920d268e587c3fb865b0cca4fec95b84fb25221f6c22491f5194a3f1aa94c7f529363efc7e98e550fbe3e5c3f6920d268e587c3fb91f702aa54a432d866527f64a448fa9089217e062c3f290d7217a37bc94c8deb1c024ac477787b11dfa40fa8fac7f52c3e1fdca4d8e550fbe3e5c3f68fbf241a4d1ca948fdd034a43648fa870725be58343f787db233e406495151f58cb6199490687b10f7a530c82582a7207e47d47008def1c4e1e3c3ed904f0fc94fee3ef920d268e196c33284f90a020eec22483c709d24ac48f594090f621ef46dd87e52096547c6f7818b27f61fbc952872924a5526e0d881a71dee1fd47cb87ed2a563efc7e9920d2a66) (ReplayFast.packedGroup 6 0x454489f8f65163a44e43fa87430e8a312c6d094a11ebe452c3ed80bd2aba0eec1e4844908821fb459193811cb2478c841875b216634d4af590fb211e043c08887352986309c9298d87207a418c3f28a9f20fe4a9c8278e172b8e55ec81f8b4300ca095c6308ebb213a0aa472182971d71418e3f187df217a47641ee921920c6162c38c948d0a0143ee85f81a503161f9485e90fb020a4a4c9fa8e34aabb1f840ad87f529361f74aae914b1caa1f7c72b94b30952128cb04874302aa1f8c87e84fb09f2593c27684e92012137c90887e102b61fd4a4d87dd0cda48348a587db1caa1f7c72b86a10e0e52cc25684a31dee1d0c3a290d90e6a494c80c8d8723b648648ea905f1cf5452e72a87df1cae1a84383949b0fba52cc25487e102b61fd43a281550fc636841e083e72aba476432d873524a6452c95b8d870e3213b4a6c4e579caa1f7ca4d87dd296612b477b87e102b61fd43a281550fc61fbc72b87db07825574906865b0cda547c77a87ed04424d1c153827b2486405c7008def1b665902921ce550fbe526c3ee94b3095a1fbc77b8e570fb60f04aae920d0fc2056c3fa866d0fda0884153827b1dea1d140aa87e30fee490cb0a96409caf1fbc72a87df29361f74a5984ad17aa3bdc3f0815b23ee2b5c0aa8a7514ba27a43f190652b2225c44a4906d1d2a3a744ee89f1141a57b47588a691ed6582450a95f12b7e56e453291691e8656bc58c959f14da44b489d8e1b26b2454489f8f65163a44e489187f50e8a312c8ed80651cae58f41e0955d241a19b4a8f8ef518c24064ac5555d8fc2056c0aa87e31caa1f7c94391e2a3b71f8405e804102b6526c0aa87e31caa1f7c3ee94a1237a534c8c391db250e478a8edd4b31dee1f840ad87f529361d0c0aa87e31caa1f7c3ee920d0ede19b4221951f0fda476c9a392b11dde557439e4e578fde58243f08e550fbe526c3ee94b3095a2f5477b815b23ee2b5c0aa8a7514ba27a43f190652b2225c44a4906d1d2a3a744ee89f1141a57b47588a691ed62854af895bf2b7229948b48f432b5e2c64acf8a6d225a44ec70d935922a244fc7b28b1d2272448c3fa87451896019402e963d1cae4834336951f1dea318480b958bab1a562c97194489caf39543ef87dd296612b43f0815b017a3bdc0aa87e31cb21fdc80c8ef523c61fd43ee9431250e1fb48cf822124a20944a2591f4a8ab1fd40c5957b286209443f654b38fc2056c3fa949b0e8a05543f18e550fbe1f746d08fe5284e1fb4a5994550cd2395c34b961d294658c48f193ef27c2464c3fb91eb281238e477487db0a8e062c69f92b91b6a02f4361861b0c2e1fbc80e94d3025a406490191fd01b61cac6fe5455a9361f746d087e11caa05543f1815b0fea1d14a138fe50fda52cc3ef94551cb24fbc8c995070fee1f6c881818b23d6502495c8dbb275a1fbc383907d06a63ebc09690e4a75b1f840ad87f502aa1f8ca4d87dd1b42509c72a9455232639fc71c87df27de1f6c05e87452a0e38247f287ed2346467c11094d3275a0944a245455a9361f746d087e11caa05543f1815b0fea1d14a138fe50fda52ccb0487df29424834a2a91eb1a2a1f6c1e094a91d321fbc6dd923b25be1ed291dc2f305024dee82583769a2b1f840ad87f50fba36847f287ed1a2a3ee411087ef0e0e1cd268ac7e129361f746d08e5502aa1f8c0ad87f50e8a509c7f287ed2966528405e904f23ee2b5c53a8a5d13d24194ac88971129241b474a8e9d13ba27c4506959f14da44b43ef95ed1d6229a47b5913b1c36582450a95f12b7e4d64adc8a6522d23d0cad78b192bae2d1c8598d352bd64834a2a940920fe385c5a18ebb23d64ae45ea8b2322a244fc7b28b1d2272312c68a87ef169a1c1c7b6937b1016467c7e48e991b6a38246dd923b178e437483e95ad167a457c82595c317b6309c7d790ad025a2f647ac91551bda4cbc709911f1d6a2f5c8548e2122924484905908318ca495470e537b9caa526c3ee8da10fc21f7c0aa87e32c12056c3fa8fe50e8a509c3f694b3241a51548d58d150fde0f8ca548707017a47ac95c8d3f28124dec7e48d631d3236d46dd90dd20fa412c7d7812d238a418c27d537b9a2a1fbc38387e129361f746d08e5502aa1f8c0ad87f50e8a509c7f287ed2966528405e904f0fbe5824906945523d61dbc3a1844526f60a9c154929d20fa40fc13e87f7248649f4814529d8fc636ec6f78d5f23b63bbc6f2873ca6f7526c3ee8445077639546d087e10fbe05543f1960902b61fd47f28745284e1fb4a59920d28aa46ac68a87ef07c61c1c05e91eb257238e4a04876f17aa2c8c50a906d20ca1d0c8fb8ad714ea312c4b88a5d129227a40d381b1014a0274b25810501a2410c9bd8c6120fa42947d79187253a42348ed9083265a13a4a418e42a6f7526c3ee8da10fc239540aa87e302b61fd43a294271fca1fb4a5980bd2c121f7c9069455235638e40d8810501a2592c9bd8d150fde4fb404e80a5034e528482791eb257250243b78743209641d41ba8faf20ee0abc8c390531e7e476c6888d1303963bbc76990172486585268ad20d0fc2056c3fa87dd1b423f943f68d15233e0f049d64d158fc202f4b04949b0fba368472a81550fc6056c3fa8745284e3f943f694b32942413c52e91f715ae41944b8894920da1f7c8598d352bd629d44f48a15241a)) (q (ReplayFast.packedGroup 6 0x1fb49f0866927d532a60db81b319521fdc87787e125224fcc08e8305261250643f68e550fbe1cd47dc903f28ca3eac30d94670a463ca43f75419a8321cd2877cca90fee43bca4587ed19be1f72a45c7070fde1ebc384870b1caa3ca43ef50ef8e0e1fbc3d787090e1639543ef94190fda3ca61a992910fc24fcc7a0830526124d6c08e83772c6e33647948ded21e643bc9a44ca9a5221f849f9901b204616ca942c353299e039c07a92851f561fb47dc903f1952060c7fbcca31fed328672a87df0fc204743ee8e710956327c650965129d63eba9e0d20d2781397e32a9506aa87550c7e455d79632575aa75c57529d54cee3fb8f8b26753a163f2858f28ed54fe23e953eac6b58d43f355ab9b1a56aa67cd0a50f6d3af634b87b0a5934c2c14087b09d07111c3ee51899caa1f7c34b91889fc71f947f18e829ceb1f6c3f685c11ce956b6af695aca86350c43fa553f9b6254fa8fac27323e94b7623492dc9b933724964511180c644429bcd3790fc148563e39214a6db0bac9b650cd88324332779cef30fe94d9e9b387f4a1ef43dc3fa5245a48a1fd2973cdbd25cd32ce23e8cb2a37346e43fa54659caa5192ad5cd912b553dce6eb946aa1db467470f8cf51bd93aa685f857b2375545e3fb818f24f61f84a50949b21e21a843f786970d3e1a3c9858e5524f21f74aa4865b21c6545aaa4c7dd0fee1fbc6f79453217a38047f28fe70fda38e40e3903b232e3a9c906829d04ae572467d8ec904b65522753cea7055d545e8c984391b5a478ca31831d19563ed4a8b82ae9ab7518c80b527ba4f61f746ad87e129363aa43f68f9721da546c8dd4ea9a4f63bdc6ad87e129363aa48dd951b1f7d3aa687890bf0d421fbc34b82210fba1a7c347930b1f7e1e0412d82af282e1f8c0c291791d521f947b98def28a6433c8c95417a82e1f72876d0f10fba3bdc34f868f0f0243b43fb818f0fc6505e3ad94532a0d43b685f87dd1dee1a7c34787530eaa37bca2987e31d9e0614876527b9ab61f84a4d91b12a363efa6adcd5b0fda19b43ee4d5b8fc2356c92b87dc9a1b38e43f7822121860f9468687db038e02ec9798df1284249ec72650eda2f2433a6add0f10d3e1a3c90693472a6637bc70086a10fde1f74a29869726160884157944d013a3bdc3f0949b1caa356c8768e39090603f417987b9282e45e43f191031f920f048cf87db038e4642a0bc6a10fde03f417987b905e241a43ee87e12376546ca0b87e50f0e1f843fb9017222239c465d8ebca82f46ec3dc86a10fde41a434f868f01a6035c75e90a50fc21e1ca0b8faf202639c467c807d19b601fc7428e5ea1db1f84878868f241a4d1ca9987dd28a63bdca4d869f1caa43b47f390bd25721f94a9781af29161fdca0b8faf294a404aa45c6970d3e42f43f2868f0fba514c9a38ef729164aec95087e29ab7356c878868f241a4d1ca9987dd28a6513477b87e129361a7c72a908b21da3f9c85e92b90fca51eca9781af24064804a0b948b0fed422e35087ef044238e41f287db038e464401384f8a323464479f4d5ba1e21a7c347920d268e54cc6f78e010fba514ca268ef70fc2526c72a92911ab6422c8818445283639fc21587e31c7248a43ed8d490a363bac98586a10fde08840e38fa30fc2342c8dd951b26013bae85f8eeb23f5342e3f086a11a0a342c82993c71ea94c063f18fdd26023df26a4d30b21e21a843f7869704421f8c15793471dee1f84a4d8e551a921ee485291792376546c2d98fdd28e642647be87f72222466c68e94a6a45343c435087ef0fba1a3ca298e551cfe440c3f1869f28364a443f0949b07ca43e491482f324ca39c483482f102264c747a291bb2a363af67ee8ebca11743c434787dd28a64d1c77b8fc907824a4487886a10fde08843f087db038e009c79f804123231f6c35091909ab74a4434787dd28a61a7c6f7920d268e3bdc35087ef044243b46ad8e391f920e843ed81c7004e3cfc8c8d3c7232143c672a87dea3cb42f496c5473a8e61cf289bd64d262a44da911d49b0eaa488c8f28501252243c43f2858f1caa1f7c3f087452942404c8c3855721ae422a878c50125224adc3ed84fb0eaa1f843a294a1293638c47aa90130fba43c48c383c92066111480a87ed1c1239643e6944921de0c6cafe8dcb0e7947963a192b109c63e2c39e5223a4461f72912c4e3244a3bba911c7550e86528491191e524fa41343c387830fca3bbcaa38e30a4fb150c2c785010fca4a4471851e58fc2528493f8f8b0782138c3ed850128fe35bc6b68e310fca163ca3b52238eaa39543ef87452446479481991030f0a49f478251e58eaa1d0c3a291e524ee13bcb115223a446526ca7687551caa1f7c3a18745294252cca81930921e2541c881878523d649f46da9028aa07140495895031ddd488e3aa87430e8a5284a4d8775244653b4a59844521e2140495895031ddd43c63f0929109ee43c480954b389f24c2487f549ba9361f743f0815b02aa1f8ca598e570e0e3d0c3fb8e5908923ab2911c7f50fc61fdc3aa922325ae41627a1ce550fbe395c350870729361f74a5984ad17aa12a42518ef70fc2056c8fb8ad702aa29d452e89e90fc64194ac88971129241b474a8e9d13ba27c4506959f14da44b4af68eb114d23dac89d8e1b2c122854af895bf26b256e453291691e8656bc58c95d7168e) (ReplayFast.packedGroup 6 0x1f842558e551d061f8c9d48f39199e1fd4a4d8e3d0fca56248d58e3923d63e5c3f69397200e044c92b8fbf282a199432d87b12572412c7d755898fc2044cac44e3d89564ea479c8ccf0fea4e5c71e84190fc21f6c7df8ca50cb61ef43c794529c7b39548d591eb1c72156c3de87e124ae5052667d51b0fc13a0e3f08f39095639547418e39199e38f48d5940502b640da667c4ab27521a843f780410fb610641e090fe9d073ce49cb8e832a361fd492b941524f53a0e79c93a9095615fc9cb8e552a363efc7e992570a82505427d84471d0538f671c84ab1caa38f48d587ef28a61c1c667503b844240ec13d944aa4131f9ca4d92089a8f39543ef91f721c6408c6a393e10fc550b695a9074a0a3402c809918723b94cde99b90509a8f351c089900b1d96204ca164e6993e64194af550b78fb601048d290b71cd2341ca984f5782b23e427bbcfe526124042ae6d20d191e329a8a6ce371d263a7469a8e9b1c56282c8538a6f229a27cc50395b914d645047b08e1b1d423d8c7b2915322de299c8a191572b7e2c7489c935928ba57348a6915322de45947bb906514ed32de38490aba4f61ec2646cc8d2bd6454c8b791652155556e8d1955b1f914a5e94b87dca807500c3fa4f7d9efa32dc7da5215a42a0702a56d4ad1f7d493e3ee9427249d4a163ef90e3235558061dd9172ab1344a4ac44f199dee468a90ad397235d53ee98594fa9baf46bc85f818b269e1fdc91287e2a60b1f7c7c38f8d23b2128c90c5397a72e06b40d993050fb6375c90a87dd1e3258043fa4f199caa1f7c25593a9241a3c643f685012446438c94287450fc202f47ab90132036464c29f82512a361f8ca2491e32bfe38246d687e51e26462ca659548a50b4834b008fbea44752849e05215a72e06dc90a8f190fda39543ef81ad268e488c2d487e10fba4a143fa9425294252747df95212b121edc32d86650fc64c4c8f55425a60a1f6c0db81b3272e48546eb8f190fda1f843ee80bd09f2009c91185a91caa1f7c64f93470a0239940d69559284a46ac6b38d3f1c7240746c7870b0e064ac43838fa127561fbc0e392a31e7e47bc678944919da33ac7be5285aa361f8278cc4f907921f726ebd3970a023ee439a87370df61c0c6eb8df329861fb4a1c87dca60b4e5c9c884f8a987530c1109304a42b48543ed93971f4e1f7290ad2150fea546c3f052159caa1f7c9cb81ad036e06cc2808e650fba3e9c9d492150fca59443f08f191f52039c1b692852bea41eab28ce550fbe1f749d4902329421eb43d590e31d071cd46c790c89e3348543ee90110fda39543ef93a92046140427c87e11e323a0cb284f199f7e1e0478c8ee90a82424ab28d0230fba547c32d87ef2a36594492952158fba13e41e390230a0234dc73292150fc2546c7df958928a9485672a87df29421eb43d590e323d6363c7c350938fca1f8c089935d212559467e996511f1a359ca909214a8ab1f74a8f866528aa1fbab09c7dd0ff64074b098502aa03361ca80544ba89646a2affd4a11c614e5e0d681b703664e5c3f295ff2816377c87e84fb1bd23ee481187f521e2483499f8e651caa4a44a2296510fee53ac3f18e531eae3f4c6d28ddb1d024edc3b487b10f7a1cf46c7920f0f1a3b6c3968df305ee382c9328eb29ca7483499f8e4123d611a474c4de98fea13ec87e90f125223efc8f194a11b9e1d143f08ddb20264edc6f991870e7a54946f485a91ca63542a05c1b3036e4e5caff87f521e239543f2929110b21f6ca0592d31f7e478c7ad87450fc23904812902323261fb4a228dad0fee42f4a65901923124942969cfb921e239549068e83267e488c2d4857b0af215dc8f587f725a63edc15482a70fba0a3479794490fc1502e0d981b7272e57fc3fa90f11caa1f9439a87370df6502c9238f370e8a1ea474187dd2046196ca04540b9caa1fd43f292911ade35b4a05920d1d061f74a63865b0cca11243f693472811502e3fa87e51f7e478c7ad87450f3e39048f990232816464aa2ace550fba408c32d8f12a6d74dac8d155ffaa361f8281bd03721c5488e72a87df27521f72654c78d0f794e5e9cb8ca8993f1bec39a873d1f72379464f5397aa361f8266dcde50f6932a66549291035a06dc0d987f519b64e5c7df8f5b2942488c3f090130fee0474aff8cd523c63954a2a87deabff1fd494881b3272e3d6c7208fbf036e06b46548cdb1caa1f7caff87db21b212c49f09584a72f4834aff87db036606dc0d68111021e32a466d87f525221f849cb90d91c9643dc83c87ef0fee3bd480c8295052e39c47aa811d202e335c0e882a71cde56a475f80fea1b31f840db81b329423d5c911904f00ca1fdc80b90d8abff06cc0db81ad1952336c72a87df10b24b7c6ef95ff1f72327e99f87b499b74a443f18cdb1fba52847184cdb8fc61fd472a87df25221f84718811329424f047388fb51f7e392c66d8c9f0fde49843ed885909ae4adc6ef94111f724cfc6f05261a72e40949308efa995332a43fa9291035a06dc0d987e127d652841b98369221e0c3c18693c11fba3f4c6508e6321ee425c80b87f69cc71f8494887e3022639c4731951d0fb64e5c8128eed054d547642c951ca7d732a43fa92910366402c3f193eb0fee488c87b53eb8fc24a440d99013023a402c3f19309195206dc3fa8e550fbe1f7481194312752))) (q (q (ReplayFast.packedGroup 6 0x3b7a942d4a12a134abc8c38f029ec74f84a8b8f4ca29b45347b14c8da29a3234a84536ba6d654229d4d3a92a11395672a9284993f327ca844f399e725422ae6d5cd2a11351672a8d452a1147968f295089cd3453473452cda59a5422982ce5526094a5e94b95089a033954680545da29a5172a0bd4172a114a1e9439508a99b5334a844d699ad254228c8d1912a11440e8819508aad755aca8451b3a3665422686cd0d2a1152eea5d9508a86350c4a8450f99caa43e273fce551cfd586672a96189b7336e4a844ebd9d7a542295cd2b92a1147e672a91f89df3395477c4f019e025422a29d4532a1157e6afc9508a6db4db4a8450b1a16254228adce5522b550be72a942ea19b4334a84528d9caa4a32a54ce55295147368e69508a95f52bca845231a4625422a8cd5192a114ef672a93bc9edf39547b74da99b525422ad6d509229a56b2a9fd53f2a1132ce6599508abdb54248a695eca8bf54248a6945ea16742cca8452dda5ba5422b1ad6352a11577eaef9508a96b52d4a8455eba29a57aa74dd14d1d353a768a68e9cabab4534aea554daa9a5422788cf112a11544e72a95129c23453470855399caa54e290cd2192a11548e72a9522aa235444a8454ffa9fe5422a51ce5529455416a829508a9af535ca8454cb9caa532a86bd0d72a11329e6539508a8b7516ca8453f1a7e25422961ce552585502672a9408a7df4fbca844d51a7de542276dd3ef2a1146ae72a91aaa69b4d34a8452ffa5fe542299fd33f2a114d1e9a39508a5574aaca8452c19caa4b0295dd2bb2a114a3e72a928ea4bf497ca8452a5a54a5422893d14d224d3dc68a68f70a1474534851514fa29a453a724ce492a11432672a90c8a0fb41f4a8450dfa1be5422861d0c32a11438e8719508a17b42f4a8450f3a1e654227fecffd2a113e6e72a8f9a9f1b39547c64f879f0e54227c1cf832a113cae79595089e773ceca844f539caa3d4a907c3d92a113a061ef95089bb70f8ca8451eb9caa47aa787cf0f2a11476672a91d89ca71a34a8454eb87d65422a22c69f2a1143c634a95089bd31a3ca84540b8d4254228d4c6972a1151561f39508a1270f94a8455f589525422676c4a32a1133c620d9508a3df12b4a8453ab890a5422989c4ab2a1152764329508a84b104ca845549883254228c5c4652a113c4e22c9508abff11b4a84553189065422a25c47d2a1158ae2409508aa2f11a4a8453e188c254227f3ce551fcd46b672a91ac9a8f39548d54f078fba40cc7e452afa6ee1f828a2d02d0e3a4514ac6555b8fba0f24aad550baa1239546c8950aac5354248a68a9d0fca4d347498e9d276227744f88a0d25f629a47b591572b7e568c536912d1ec2386c3fb9629255d4cde8c9965121194f3ea848e55220610d4a0455a9ab52368c9e791a0ab53368c6d28f08aad34834a269108a2171a5ca845433a86654226c7d5091c720fac082501b9caa46aa92bd0432375365ea5884f8a3ef47dc3f34c9da30e3b2aae9d5b91d5e2854a2b91529d07045c8df53edaa124fb479c55438fc24a4498490132016461c3f19543088a52ca9f6c7e127da546c3fa53ed8fc2546ca8493ed29423a0aa37c1171d954fb69f6904328dd4fb6a848e5527da19b43f695d30fc2327425585b31b2e19a490690e324ae404c7aa90f920361f6c3fb8ca520321cf439a8d8f055e360498590c8a8df3954a8493ed0cda1fb43f08c9d095616cc6cb86690e1232dca37910b0e7a363c3b787430fb63604ab487f724ae438c77090132a263fdc3f795a926164322ab4d5090e124fb4332865b095655a476693371e0d370672a8dc123254fb6a8484ab27da3b12954c7e3196a4aa29f6d3ed24ae1f829f6d5091caa1f84a8d87f51f7e1d148f184ab0b664fbc3ed8d97194a4fb464e90e31a8e404c8c993e10fca406c6d687e32a2e50229f6c7e12a3652847df53379f8a1f8ab14d14d169e1fbc98a9359168a3de48b6964d1d263a744ee89f1140e56e4532916922c656bcaeb9629226e496c99b95ea9dc33954a848e3900823b826cbd509272e3ce2a1ace551f92369ca1a8d972355334e72a8cd29abf357c6ab926ea62f39547aa80fd1c824c5ab28d20d29423ba43b79108a087408c2d995092086528474187dca08754243f08c9d20861fd42d49651272e1f748718fa927da1eb49d453ed9caa54247f287ed23564fb46b48e3d0fb5410ea8d87e0993b056c8fb50af8d425422b28d49b0fba542425585b305e61fbc9298d812a1259447414fe9a6161c2c1ba87b0a29b39544b855099caa1f7a6f1cde32a113f0666a8fc0a7cf1fb4591932f27cd3d8e71b8ea11d263a747518a0b214e29bc7b18f651a6a3a6c4f88a072b7229ac8a08f611c3645ac8a6945d1fd242bc8b19157193a56bcadf90432c5540de0c29214a82b056c3f0500787823f22ac4c15b0fc138f63f782f31d1d333e768922aa6d74dac7e44e5f9cbe37ba753d0a506a61ed2b12c42b2c49543685f950c9f8b1f840aa900b10264282ad4d5a923c648343368fc51d4d340668087dea39f177c8e755fb8fce062c8dd52cd8c460efc96652fba14e3ac450a9457140d564e9db9592a89f309c6e2944f24724bea93dd27b2bf547968f287e4a7531f74741ce832a361f8279ecf191e7a3f22741ce830d424c2c79c93970fea3e5c3f6927b0e1643447eb87da9d07) (ReplayFast.packedGroup 6 0x385c5a18f6d22662ce49998d831be954f64f48bd52a7a140427987fb29c236143f68bc7228a096c0e195da9ab338343f1931102263b64848922b218254f42808d59072613d490687fb277e4414157549f8f0e1c0c81187e70fc6526c385944523524c2ca4f93111ae64edc7c58e0d2c923b6484887db2a92333c6f790bd258658649159459230a43049068d589ae71f8c089931120461f9c3858e031ae614049488d6d225235bc2678f230ae61f6c02e8065217a4244ad48d2b02ee0c74ae24d738fc6044c2738d731ae24f249df85731e1258ac6d190bca30b0abc88d93c90a01527e3c3949f25024614280549f8f0e1c0c81187e70fc6526c385944523524c2c9db8f8b0e6e5924a4f953d209a446c15794950fc65384311940f1cc213d42798f87259e4efaa4fd30b2522527c9ce920d2342433c6f78ccf8ebe368c3ec539d855e446c774875f1f6637bc85e939d199e3f9a91bc7870f721c0c38592d526163f7ca5a92370fba50e47eb90d50fd94ea69d4949b2361378e08b8de2a42f485c9034f11a5de1f82724c29d1d914bbe9778e491e2232dc3fa531faab64a5ca294f119c924bbca8d87dd02b63c443f787090f621ee48dd931f22f21f8cb2087db00825474a5884f8a5df3ce43ee4e499c921f82aa0d291202556c6ad887dca4f3096c9a34e498e121ee485287b1288a37a49858e4917aa49e43fa951b0fce056c6268f110fde31843ee89492b623a5474e93872a823904a1295492c5629747af87db12b2518c69a8e9b25de4cfc15781ab25b6419473492f7230e532453a90e3252a1fdc71581211ab54a5638487b10fba51143dc92950f821cf2715d51b15ae3a5474e8d351d3638ac506959f14da4544896913f1eca57ac3ed87ef0fee420c6ad8e43285204747b887e5153a3ac4a2b8f6114d2428c70d89e91ed63abc89e914f14ca56fc8b2916726b22c748b091392b5e448c58c87f72a362b5c5a78307258e27a48a791651d4a4f7c6139124a9931fd4a8d87e702b645dc08981151f661f94aa8873ca5ef39040798e70a5b71f8c96d811701e639c2977c7090f6255046f492790fea546c3f387dd28a639043dc90a5191e096c3f692970fc64bbc14e8f9d25ee1f940798f22aa8349e43fa87090f621f74aa094c925de1f8c76fd1032b994bbea8d87e70e12056c97791aea993323c9068f18aa833c443f792790fea546c3f387091c924e1c3d8930b0f724294a228de902b64cfcaa082af1dee06ac26887db28c6532478380412a3953263f192db022e53229c3cfb90e695166a2c9386aa8349e43fa87090f623c4407b951d09f14b6e3f18709202e1fdc97b87e502264b6a726c7ed038e39348c882d72a81547698587ef0fba323c1e083c921a61f6c3f694e305aa071c8cf82d725e6547293ccf110e1239243d887b9261637a439a873d24f237946c387e11dbe37146cb8d4d19ca4bac87b8fbf1fa652b426987f7241a36bc2808f7b2a420a9c157853b0a8e13b49528ef70fba0a649308dfb1a8933966cb87ef0e1249e46f4930b2a32323c3ee933f055e434c6ee83c91dee0cf43ed87ed1d8e071c8cf8f3f19ca4334a83924f1c0237b467a80f7232d3b7e3f18dc58e121ee439e8de51f8242949778dc51dbe13e407b8f110fde49e43d88de926165464a4d87dd242a3774a2890111dee1f6c906865b088e1fb495d81c728423f9c68691909b8b1cf46e28dbd1d9a374c7dd8fd50fed51466ee87db1f821c2497787b90e7a37948528f110fde3efc3c08ee928a2374c3df8ec91da60f246478edf0fee40646ad82f705f61fb48699421216d32663f287e302aa044c7d78c991915445eaa487db1f2e4ef671e87ec99e3545c7048d910fc24fb43f395490fb65274a128cf11c82394c9de92531c7202f48718f412c0639c4a50830f0e0e54ac39a91171fba3f4c7dc85fb0fda479c7fb8cbf1bda44643ca87c523ad44663fb9119207a405c0d591fc9e434fb4a4d87e69cb31fd42c7926f087e3962800c7dd234640046d69452a27b455c89e8a9f22d23c845324fc18fce4fb43ee50238af6408a6f1cde31f6933fe3fa825b26cd4c8e6f694492645480e3f087e502260614850920319fe3f02b18c7dd23de58c2776c53d0a8a435aa8ed541232132863ee8cf120663284a294e638fba3c1c33291a29943196c653547f89f651fca6953eb9c824e6c9304efb9bd2545c8ec5261a84a33c47a64f859f0a1f9a737d28f1a02511485e4f839f0614a292dcbc7051e2f127afcf5f24b61fda66bcedb0fb5392e8f5930b2c3152069f687dc9aa71f9485e8def1aa64762ae8ce3d0fb541f6383907ca047408c2d955d38a26145c6f94f5184f63d44a654f219e42574a960d0932581531e6f494c6a2672cf4ae1913317b644d48928e43228e57447af9480ab0b546c3f050d99be232d665a8cbb277d4dc69b8873ca98f1e3c3db4f378ba617647c34d7d8e3a494a85cd0190fed535e3a8875329ad3c2e3f28f471e1642f2a9ccf0b2a714ffe3f284f90a0234dc6b393ff23c147d6a3b87f6ac27584c6bf850099d71fb43ed81c7017a47a41108f3f19d63224a2491f5232e42e467a809d0561359e6b38d7d0ff5491e6a887da9e5f063c90a4fb78eaa4fc490287f6a04b46c490a90bf204a38ec8ee8dd729dd46260799012a04b528407992ae9eb7424c3ed52d3a5ce)) (q (ReplayFast.packedGroup 6 0x5476720916b0fea52d43f7935b044202f4a3c93ed0fce32aca8e90fd1bbe3f248d186c1242e1c2c0738fe90f621ee415394c9a20642940d587e3299241ea90bd4b50fde0884788907928f21f947d09349259238349db551d9e2202f4a5a87ef28f21f948cf90d32a3a54a43859090a2d752d43f793ed0fce526c78894790fca45ac3f190eb030a044c7d48fe31fca1fb4110921721f21f6c0e3805d20164f04a528fa11c964c2c98687b719f2381c6dd92bb1d321994a1590d2aa3b52d43f787ed0fb6071c83c82210f6254749c69190a42f4fb43f394790fca45ac3f1949b02263ea473854a58e16039ca52907a9fc73904738516ba96a1fbc7d4916b1c8255243ed907928fe534c9588ca11bd21ec28b5d16b0fee52d43f78fa91fca1fb41108fe3261646a46f494451cc6541c1e0919f241a1f6c6d592a29fc752d4a3c8f110f6e1ec46f091eb1a8e4b7c6dd8e991a7e3f8c1e39216a2d73c44a3c87e5296a1fbc7d495df0eaa3f84b0f87812c82483432d86650cda1f6ca298f070fda41e48cf90d304424d6c0e382d523224d2438587b0a27344e48b594f7163551e63ee94790fee1e1c3dc870325aa51148118fdf0fc2531c9f6963529364ea465291bb1d523bdc3ed93432a920f04ad48fc91e7a4a648758f0aa8f3408ca5a87ef0fc23c443ee93ed0fce526c8d895751dee1f8ca3c87b10e164ac465287db287a58cc93654798fc2408c3ee93ed0fce55d43f1949b23623bdc88194792a92401aa3cc7e120461f749f687e71e2255d43f19103293646c4a3c920d298e46ec85f90ab1dee4bf4a5a87ef0fb602f49b9907905da36947678fc90fda467c11093651c99369672094532736369484654799dee4bf43f187e127da408c3f394b5213e1f6c65290790f62440ca8e8ca6a1571f8c85592b1194a51e494c87db0cca427a97ec7e327da1f9c811949b2376531c3fa92fd2156499c73193b71f7e4ac422293a4a047408c3fb94b50fde1f84a638fc129363d743fa8fdd295a3efc90687dd1f2e54ac7d494530cca1fb46f790bd044238047f9903b1dee06aca658fe72b9238e4888919b1c3e534c189870b1e0e1ee439e87e3287655427aecf5d1d7a4ac43858f110fc252d43f78fdf0fba59043ed9079212213ec64783c921a61fb416b81c705aa467c65e4ebd9eba3f04a4d87e120461fdca5a87ef1fbe531c75e87b1270e4b243ee964122061f6cae680bd28c641e415790172a3a40647008ca71ce23fec7fb87ec9ebb3f04087949b0fc24e5c81187f7296a1f8c9a98f5d0f621ee48528f9d0e7a1f8c18e949b214a063c3f78fbb2aa2045495980c91e5a4be4a8e84fa9f771f743f78e0b05e23c7c7dd4f5d9f824e5ca4d90230fee3c443f087e326a61f7477b818f063a52d43f794c70e161c0c7ae8cf91f3a3b4c14e829f05363ea47d991b91a6232d43ed830721f24e4c7d351b99c1a3444ac990d321f932d665a87ee9f673f049cb87e326a63bdc0c7831d0fde3ecc8dc8d11196b34c465a87db287a03fa7aed49b288a4c2c38587dd1dee1f8c0c78f1f276e38347ae87db21a234c43f68fb919bd3d763ee954907824adc7e484f52c4a3d72811d4b51fbe1e1c96a87b90e161c0c81187e72936044408792370fba49e48d78f1f276e3e2cb24911b1c1a380a88dd1a926161e1c881858f2b9a1d8488d82aea4f306ac9a192790fda0f2427d4e039fbe52d43f7878725aa1ee438187e120461f9c78892370fba526c38594452616531c63091af1dee3c7c9db8e030ea248d47d495770cb61fb485e945326b643447f387db1c720f0407f93491e7a531278fcef726161fbca1c87ed044243443ed9549213e0f042678f1f286a32cc6ba945b2c31380e70187030e164c2c7c5964924aa1f6c7b48cd11be149561e092549c07380c81187e7293646bc77b87e30e161fbc93292631c8232ac92a90d307820cdc3ed92a92121495681187e7293646bc04e8ef70fde51148d4930b24aa527a668ccd10fdd49562ca859314ba31343f189e920461f9ca4d8ad70e064cc45ea870b24aa1e1c3f793b71f163834b248ef90ebe368c720954924ca44ac3ed8df119a333448484da38e6e1fbcb248e0d129231343f195b1169e309c50a8da3205a0c7469887db27620c1c9ad8fb3236e1fb49068d0729c2188c91e8f872c314ec63f1831d1c1a29dc9a68e931d3a4cc44ee89f12762283497d8a691ed657c4adf95a314de44b489d8e1b26b234d4af595ed2b7229948b495a72b5e575c5a38f7916323a8489f8f65163a44e4891934b191a385c5a18f6d22664c549998df1022a03249df4c8da6624d3469a95eb22a645bc8b287db1d4a323454e8e89223a15740899411072a0e5c7f391cf1a961fea65ac0e5196a57dc8ce4d318fde42447b4901f1a62436277cc7ef2c9238345a7902315ae29dc50a8a5d269a3a4c74e89dd13d227c49d88a0d25f629a47b595f12b7e568c537912d2276386c9ac95b1129234d4af595ed2b7229948b495a72b5e575c5a38f791d4244fc7b28b1d2272448c5ea870b1bde42f4a298fe72c3238e48ce8ef90fb6518c84890d11ed258f469887ed164237c4a278cb528393be6a2c87371a963804b248a5d129234d4af58a77142a27a4af695b914ca45a4ad395af1632575c5ea870b24aa309c77c8d59153a54f41ce83a3223a449c8b791651d4a) (ReplayFast.packedGroup 6 0x4fcca014ff781e63b148218f411eaa1fd4a5092b90fb63fdc3f194dd1dee3b0e76195229fef03cc7628f410fea4ae43ed8f55061e528473880f7236650143f695231fee3bdc1b99582a48b49149785523aa463f949de5523a9d6548a816d02d0fed36c66d88d46aa6f54dc01387eca5e73cfc9798f8ea1431c243da4f5b8fce3f147ad87e70fc240148508ef71c82351a95cc4d11f4d40b63a8871d20593fa63f08ecb202639044098f5b23b147de0aa815723ed34ce3ed93751f1634cc6e690c09fc33f843f393ed0fb94d563f08d8d1b22545ca048f9b26a93f863f081551fc236346c88de90fba438c7d4900b255e1f9486b94ed28113f86a508fe10fc23fa46c68d9125721fdc3ee93ed0fce05540c78e371dee51e46f483692bfe445ca0452b99fc21f84a50947929021f9c0aa8d8d1b2237a43c283692bfe545c95c907b259e58bc9a855ff9bd21f9c0aa87e5030a044c8028faf1dee1f74aff90c523d541ee6f487850fea1ef437d870329021f9c0aa8d8d1b22545c95c92cf25b24014b17cef70fba4314a0452b9a8f237a4a4087e702aa3fa46c68d9129da502488b87dc9fc31f847f094a1060a51e27f0c7e12a361f9c0ab8fe125723bdca76900521ae4abc94880bd0fb63e9c3ee52b99bd21f84a8d87e702ae36346c8940923d61f9495c818521d6402c089962e9fc31f840ab90e30fb9495eaa48fc50fb53fa67f487e727da1f727f4cfe920861f840aa92571dee53b4a6e90051fc1495e7f487e11b2236547878d8d24ae061483d81131a8e50247c6945525721f6c7d783691f89495e3ee87e52a2e495c3f081551fd233c47c64c9387221c9c9294c89a3d23cfc6448c932c8d495e3f081551fd2410c87592572aea42fc7f0c7e50fee1e543f295171b22365478787070f7a3f8486b4fe99fd252d27f0d2851fc2504a71bd2150fcd353e67687db078252ec6a755bfa9021f9c0aa87f5060a48826a7cd7d1a9e43f492e505b8fb651542e384d720b53ef63fb818f1f7941ee3f094810fce055408990c50fb952d6a5a87e50fc243aca5a87e5030a1f840aa907d0fc21f9408990a520f6038c80594a128f152d63c794ae9fd34fb43ee4fe18fb63904a2a91d8a7d346bc77b90e31a8d51764f4945ca12b27a44f84fdda93a4762b01c3050fe954ae3f187f71c8255243ed87e1017a5624a9587ef21c65284a029453218a461cb0183691b7233c49298fdd212954ae87194a1280a514c704952b0fc20c3c86295490fb602f4a4e828100824fa43f68ff704425722ac4d5891e814c4e77b931323613b163ee8ec52626526c3f34ec5a9363b12b0fd61f0fce526c7f0561fa7da1f727f0d1bb27da1f72a26d20d289a47b2795d0bf03163d1c94287e0a5df1dd49774cdfa9d6502c8d64e51aa361f9c0ad90e31f9253b427c9291255e423271fcdcd1c7e3942663c7a72a6247c2798d4ed0a8a464a760c665217953d64f88a0ca44b48943fb4db19b623f9a844d089107246c29c7d38f29e94ba627184ef25d13bd61578ef51dee53faa3cd4790fb93f8ea3c87dca18b55248628fe2aa5336ec8f5531f87924c7aa3cd4790fc13e863f787db0fda071c11080ff1f423e7c06b95291d823cc4663547992924fb43f3949b28f21f9466f8ef723de46bc7c0934f03722f544f48cc30fee1f8c53a8f2b1fc2587c83690652c823fa4a3c87e51e221f6c9f687e7296a1fbc848816512ae057406b8ad7153e2854af695b9254e564450590a714d63dac8ab95bf1c6e29bc8968f611c36518c83c80bd03122d3ca4d8c6114ba39c4809805d060e39cc9a495d52b1a3134a96833b067e0cf43c08ff92ae13fa69f687e728f21f94a4d934f0fc61c2c7f48ebf0f623b7c1534cdfa96a1fbc66f92a31db645ac3ed95491bc23f228b5d4b50fde337c9518edb20f245ac94b947f0f6237a4a29955aa8ff4ac4a3f516ba96a1fbc8b587f528c641e405e93ed0fce337c9518edb293651e43f287ed0442096c0e39535261646a46f4956b055e465ca298fe319ea381ca8a5535a96a1fbc3f682210fea518c78880bd293651e43f287b10e1642448688e712a5209cc08e95351bd94a8e1e083c90fb61fb405e919f25453b6ea3c87e50fc6337c8b587f51db61f6c05e8f229db74fb43f394790fca1f8c089818522d61fd4a4d95491db640dc7e487b719f247ac6d38d5699bf4fb43f3916b0fea526ca3c87e51c82337c3ed8edb07823f246d38de10fc6061408990370f6e33e48f58d579b7641ec7d78d57257601dc79d8ffb1c0a1fb46f69529207140de3fa93ed0fce0f047e48de1293651e43f287e3206e061476d8da7286a37a4a2296251bde33747da8e0126223b6427c83252b3a48ac38593269bc3440c6f0964099bf45ac3fa8f1127da1f9c7208cab296a1fbca4d94790fca02f466f8f8521d606e48dd93732c9641a43fb87e3013a02940c382f11db2577caad957099bf390466f87ed2a3a3b6c1e09435074613e266fcf2b00ca41e4a3c87e527da1f9ca5a916b0fea3904655949b0792337c7678fc309f6468c7dc866329924b2438186fb25624d0c72787e3022658b2964cf1127da1f9c08780bd0fde51e43f287b10f724b24881933f214a407c7b482af035633d4664934928920c8464c54c9a8f24fb43f3870b01ce3fa43d887b9299238b2a8ece412a3a0f2466f85e52345)))) (q (q (q (ReplayFast.packedGroup 6 0x56143f394151c6e42fc78190b5017a461c93887350e7a3ee46c3936107920f1c1dd8e230fda1dc43d18e3d1bae3d1ca6a87e5207e4b2a9b0d0bf21fa13ec7c593430fee062ca924e23aa3656143f387351f72505471b90bf191e0f24a2187ed0f7a38f471194d529cf40fc3fb52718e0e4e3c71e927109f5546ea8d87e7293651e43f087430ee252843ee8fa9255e404ca738e37217e375c3f2936126864e3ca92873ca6c31f9c85f87e10ee213ec9b083c707764d4c7c99179263a1fdc39192ca9baf1f9ca4d87e11bae4142a73d51b0fce526ca3c94a11e5e539c3f087dd1f523d5480990e30222043c3a287751dee027484f81ab25163ddc65591930fb61fb477094c3279e1f9471887e32a521c2c3838fa0a79f438c77087ed19461f849e787e324c645dc83e87ef26b6071c8da92f2a2ef42948bb878721723b22a73cf2f2a361f9ca4d94790fc21d143ba94a129ce46ec3ee8ef7213e438c3ed9193017a3b846529013020a36a4a94815d27965432797c7dd1e5e3ce43f24f2f9e5e1fdc78887e129021f9c1829415204a347c77b900529da509c9378fa9255d509e22084f89a3f3c448128ef70fc2520480287e7282a485418287091e5e1fdca769291255e414493784430e7a1e0438a8f729e5f52043f39415204a3bdc7c08f390fc94b2e789918b0fee4b2c7c350259e72409292bc73d1b0e1cd2812c7e51e221f8418294810fce5054812900b27e63d0465192571e5e347c3f187250e46509c6a295051cfd351678887e11e5e1f9418294810fce5054812900b255e4fcc7a08ca324ae1c2468f91070fc61d5439287231f9242341e383bb0b36351268fc7e11e2252043f39415060a1fdc1a9818b1f0a347c07c8376a4af1c2439e50259f521f82797cf110fc252043f38305282a438a9b4d08d24de3ba43fb835326d13c0e3f094810fce50541828f0327e54bbe7f087e29e233c4479c87e50fc24bbca8d87e71e5e52843a287dd0e12409480292571dee54a2812d51b0fce3cbc3a187450ee21f7438494a10fc24bbc0ad90251dee438ca94c7dd2326541c88195290f69546ea8d87e09e5f3cbc3f187dd1e2252847e28ddd0fb53cbe79c87e4a2f737bca22874b0b7645eab04d6090fc14c263f09609ac12096c3f687dd29020c143f39415191e4c249028f2f29ce4a7c3f191891fa252c48c394eea6135824647830529021f9ca0a825b0fda1f749068ef71fa24c248d155ddabba3b227bbcf770fb94fc612b95c8ac131f84a4087e70fea4834b048709221e3efc39e91e30f5a1d143a187a30f924fc43f193511eb655d476187e4a7e33ba43f393f11f6e062c1a98e48a7ef09d49fb50038fba40449848fe4a42b54b490a4fc18e2a1cf279cc7e10fba3ce47e090030fee1e1c9d087db2126552477d961f1d8a49ec9898745258254e432d9192a7433f0405e87f70f0e587c76290bf24f652843a18745250a4e84809527b8e1249ea801c7dd1e724fb47e095752c3e3b143f19003262639bc3ed80bd241239049f5939b1b7148267e087dd27da55d43f18ec5262639bc3ed80bd2c3e400c90487091dc2544c3f791fb294251e471e830527ad47ee3ee8fc11d8a4c4c3f1942726ee47ec17994792a324f3c99b51fb9f82041c28791e123f6429485e951929f60dda737c7dd2a92509c7374d4da126134429453a182c64e84a7791e49f833f046a693971d8603cca4e94a11a6e149488387f729364abc8d794ed1f021cf40c7952525a534de3ee8d4d19da527428084f91a6e1c243a190811cca1cf49b88d871f055276a3c8d4d1d861f843ee949d1d1e1fb48088525220e410c3fb4e8f81f237743ed8e8f0e1a53ac6a68ced293a1f8476187350e7a184c82187f7220e1c9427c85290a1640726a6cd4d28f2391c98582811dc646b43f78f1323161c34ac48735220e184c30e85290ac2158c2af93feab133534a3c8e471dc64c2c8d6951729f639043f093971d8603cc3fb958929ba1f8c3ee940528a5391e7238d4d0fc23b0c07987dd2bca3ee43848734abcb0a9caf293c12ae632aa723cd4d28f203e407b8e470fde0a0484086210d823fb43f681c7248d35363f08ec301e603e407b87dd1bba1f6c6a694eb0a461fbc27c901129a61fb484087451c8201748618fcb1ea135363ee8d4d0fee4e5c76180f3294258243a191af255e39547c0929f031e1e8497393989a9b37743ed94a10e1203e488387350e7a3ab48088d870e4a35341dd87ed1f0e548c7f38f2121c5548ea7590c31d1e4c2c7224ec38fc23b0ca918fc09d871f843ee8e411dee03e47f287ed1bba1f6c02e8ec328f2544c3a287ef21a246d61398f509d871f746ee87db1dee3f943f680f92a263a3aa91cec51dee03cc7aa87dd29423774a3c87db1e82548c7618fe11c82438ca298f41294254cc8da55239d8a02f43f195231c8254ac9cd8f411cb1548e77b94272a45410e3ee92b90fb63b14079904326a246bc85f8d930fba4ae43ed952301f21f7476292b90fb6410c8d790bf26a2481479587e301e647bc7fb805d203246cc9f9918725ce4bc46df84d31b2e3f4464787ed1dfa0aa2978d4ef25e13cae94287a31e564b9c9cc8749217946ce3ee92b90fb646cc3f68e8f24a240ec81f94eb0e1a4c2c7dc94bd23b245f48138de7217a170c6cc92449b271f8c6c98d8b1b22196c7a69187250a) (ReplayFast.packedGroup 6 0x4fa29c7d38f22ad57ee9f695faa69f4fb49a7552daa5a455a7c2d3ed1f0933fe67f915699d733ac8ab5203a406455a9bdd37b22ad4536987914ca28345049879628a1d74fb48754fc59f8a455a84fd09f22ad44de9879136a577526c8ab5617a282585a9b3d36722ad56b698795aca0ff4c3c83f545fa61e517aa6ed3ed29b956be98795aeab1b4504ac652bfa57e455a708d30f1c2154ce9f6934eaa5f4fb4a9754eda9da455a7c0d3ed1f014d0e9a191569c6338c48ab50bfa17e455a98ed31d22ad390e8a08e429d4b4c3c7525175a2ea455a825d04b22ad553e9f690ea9f273e4c8ab5205a7da48128bcc19322ad42d60c59156a7e704448ab4f41821e455a7a7c0a522ad3c3604e91569af706148ab4d658356455a797c18f22ad46ee9f691baa3634fb48d851afa7da46ba8e1c27d061e470a69fc65b0eb6478a802d3ed0fc21f748028ef7022647dc86295129acf58248424dffac061f82a9bc66d23c532267298ca09d4f1d548f152ffa2ae043c4098e411fca1fb480d8e390fba0ca47748ccb0fca47ac8f1866525fe3a9c87c80ff01ae3b640e68c89004a54dc3fc8fc909f6377c6ff8d3b1cca352c6b34ea78fca03a42938ea724013c6677b82a11b0e0cb43f18ee90fba4c2c9aa915b249e478a6c3d3172211322664487ec9fa719a48f153799bda4de43ed83c51fa6328c809929109f13f4e3f08ecb1eaa04848bf53798fc251249bc95cf1be1546ea8d8fd2a3c7546c8f14fbfaa363efa755c3230fe9582e18c87f4a62f0c6c3fa52d984a61fd26cec31d0fe93a7616b87f49ecb0b543fa4e3fa2ae05643fa5061a0c2455a731c2590fe9550eaa187dca0a341443f04e91a14a3a42991d3230fc155f67f0957ca863546ca185057a0ae1fda650cca11cc550d6a1a91a2aa7f54fc3ee4d9f9b3e38fa73cd0a51cf152e668494b8a2bb45048ae513fa61e44fc7b2512fa61e44bc7b24e959d2a3a72749ce931d3944ee987913aac1f4c3cb0755c1a61e5702647d4a11ea9467e8cf87dcaca3455c3f2818b06ba01ec900531b9dd252843fa910926364fb471b8ef72942594464787dd21c6468a7f7cfe11fde46746f8870b299e345c3da8d9d2af94ed63f782ed2769378e3f18de31bd94c6e98d8dcf0fea52847749109191e13e298dd157217e1fd4a508ee91f221fb4884931b0e7a1c2c38487a9271e4b6477b81ab262e323cb05531b8fca1e1c38a931b1f164a04a0787dca5b3455c9f694a11dd23e4471b938f0fda1f741e484fa9b93455c3f28787217e37227e0d1571dd21f943c390bf294244246e4c7430e8a1d543a987510fc642f40c78dc91f824b6273ed4af0e0e55543f687352aa643a473e8eaaac27156484655b7a61e56da983d51b260d573e06295cea9eb1d14a0451419896546c6264e71a02e406408e8e70a12b0a0411082ae9d373a6c84a4e5fa3521f748f7950b22b6397a7abd1570fea0c747ab530fa7da2b5a8abc7e727db4fb43ee55f38fca2a7c95395f2a4b7496c8a8912f1eca44e47588a691ed6455c9874cdb8df6336a972d2df25ca336e66d873c9c371d14a3c513ba276386aad1cea32b4629b4896914114ee29a483290a713ba53d2a6dc5211a8d58de3f7963704f2536a781c7e1016e404c65d80feacaf1ef485296569fd3461c2af8fe899531f943998ca9268549c69c78734a82b1f7433491ef1aa1561692990fd1f15546ea8d95850fce50549388ef70fba3c0c948961307820f241e383bb09ee1f6c3f68e3d28161c1c92987351b0e3c648718f8d1a8e34fc79787710eea1e8c3f092af2326359480e95011af641448f04f2faa3656143f392710fba3cbcb0983c90fda0f043ed8e3d282a3c648718f030e0e1cd477b940b1a8e17f47868f8d1dc2494c7a784f7191e4a4404e90df214a36ec3f08f4127e64abc85a806522f2553ca99877325765222aa7d0a50f02541c77487bf2a9e1f8a78cd51b060a1f82b09d51b2b0a1f9c9388ef7282a584c78c83050fc13c663ee8ef721c63c647f287ed09f64da46598e991fc236ec3f192b10f794da68f58f8d26161fbc179937a9acf4aac74c4f039e0613e2b09c7dd29421dd487191a29e07546cac287e724e21f7477b941507820f241e387db0fda38f4a0587071e0652843ba90e32326406c7c68d651a7e1cd49298d872c253c0e797951b2b0a1f9c93887dd07821f6c1e487ed1c7a1c1ca058f4f07760f1c647809d1dee50543f090df060a02f485290e31e0642d4957901b1f1a3b8469f91790e6a14049298d871ace39947c392190fca4ad46b2900b26d145e685f81ab22f2508c6c782d52ca63312938d51b2b0a1f9ca0a8e370fba49c43a187030e6a3ee47d387db20224a446e88f4127e61f8485a8e410262510cb1895110fde0a04179926906ed54463f087dd2b0a1f9c86f940b22f24afc3f195111cc6110c3b98e50a88749c4a8d95850fce40443f0929127e6461ca0a87dd1f4e1f6c85a87030e6a3ee43a18e37217e323c1e484f728861fb43de8e3d22f253543f191dd207e439a808d51b2b0a1f9ca0a87dd24e23e9c3ed87030e6a3ee43a187e1202213e48e08305017a1fb46479537039e3d5485a8e3d1e7e0194a6a8eab055209d48704fa789ae3e9a938c7dd2a3656143f394151c6e1f8418292711f524abc3ed92b707824e3c9b0873ca4e3546c3f083050fba)) (q (ReplayFast.packedGroup 6 0x54b477492bb260e389c3fb8e710fb53f767ee91ac99b31f8408b9012a61332fc07987e12c064abc9848cd91eaa51dc8d78ef72b7e1f8c74287f706a2407ca2487db251e1ebc6a6501f8fee4b646c355bf99b20dbca3b91af1dee1f84b0195592a263d5491395bf0e1235343ed944919f6538c80f4cd98fc2580ca3b91af2ab23bdc91394fb06ed4c263f09603244e443c3f79309202605cc1408376a61303cc65f54778fc2580c65f947702c603cc8095477997e489c07990bf0fc2580c7aa9013255e328c8f09477214a1fdc1bb930927ee33646c38dec997f46ec98990bf197e1f84b01960b198e1f84913816302d23b2c1bb881326164a3c3ed4cc7a522331c94780bd0fb5582e3f09603197e46ec85f9313244e556480992af02c6478485294fb06ed331e66387af0a5132fe98b93132376489c65f87e12c161f6c9f78d6920364c2c83a4d69a41a38543f092271c7251546b481011e061fbc05f8df11a5e0a041bb53efa44e4c4c98b87e12c161f6c98993ee997f580c3f05075a17e489c9bd83770fda42940b4943323e14c5e87196030fc1582e77091829d83196c76051df9dee47bc8d783830559489e91387e0aa4f549c8ef4e3f9c7e42129c4cd3b23413eae7748f9122121fb490683c9250d496ea7685591fcd489e95d922706e2438c92d87f705e61fbc7d593890fda3e4482a8cff2c164c5c83a80b720263d546518cbf197654dcaa991a49f573eac1b8922721c63f94a66837121c6489c7f287ed1d661f8c17987ef1ca632841e087db017a3afc8f454cd8fda489ca6687db017a3afc8f4c2f30fde47a48dd90bf06e23d548098ca3299e489c8718eb30fc6496c3fb82ef27221c2c39a940d0c2638a479c8d3f199a54dc66582912b924c2c1b58f192356471c71c82fb2845333666682752bb6502ca7a920d1f7d47a61b88f552026328c91390e324b61fdc07391e91f22415467f960b262e41d4a9b8cbf234947a69138eb30fc60bcc3f791e907823224a6651e99d661f8c1b882f30fde34fc9c894cf1aca3d5492d87f7244e438c3ed901928160db4a7a90972a35533e1b8925b0fee3ea4a6791e8a44f496c3fb83711dee47bc98980f1299e47a68098f550fda3afc651903ea34b33341b890e305e61fbc17582752bb652a48d281eb03d203d48f455379d661f8c17987ef289237b43ed8e05078253347298f06a7130dc475987e324b61fdc17987ef05d60f2430c938920ea02dc9bb90131eaa328ca9b8ef723de53b49138f6719aa4b6482a8ded194e463470485b520653d9e8d7910923da361c7b3838326f209f41565227a41a110c913553786e24e4417987ef21c60f24a9b94331f1954de87191a2a7130f2470a960b241a3e449c4918d0fb616d405e920d1eaa329c8198e0925b25122759d25b0fee0bac1778f2f23ee0dc4385873d24c60db4759525b86e2496c3f191f724c641d4a9b924d0fda49bc755ceab1f2149be6cd926f0cca1d147df526f86e2496c3f1939123ee42f49378ef7262646bc078931d202549be1b882f30fde47dc8718f8c9b37196c3a991e2aa6f1c2c39a525b85e61fbc92d861b2a6d496e95d93910b1e0dc492d95371f720bcc3f78613249a1fb4714875523c64c1c6cd8d3f217a1c2c9378ef71f1949be3aa91e3260e163c8d78fa91d5a4ddc8098445028e49ba714c2f30fde0bac9c8837120c241547c88e151dd241d499c80b724c64ddc714908d23ba10d4218842d09d23c3c90c901b1dee4c4c8d782a91e8239da92dce4121c6552483091f70fb61d5405e91e324b646f2a9bc70b0e694e461b8870b0fca4e443f0906105e61fbc86390751c2a41543f686190e694e463f087e527221fdc1b882f30fde553c3f187552a6e1fb475393070e161cd4929927f0c3a184c39283bb0892111c9b492a52556493aaa7ce3101e2553a9c8c7e127221f946c78fab06a642d40739201201a0bcc3f780f106e250b467992bb2aaa46bc8718f551d7e1fb477b8f8d22223cecae44cf399e609f46f690170652324c68c4d8f8fca42d495d91baa7234e44b0587e506e2363a9c8d39106e21c2c3f090611f221fb4926873aa7231f9485a835306e24e44aee87e120c23e0414e9108a723582c3f0942d8fca42d41a9942ca0ff1f8c53a906520fd48163348fbea99b5334aa4901aa0ff57ac83f4d8fa0ea4aec86351a5a8164c4ca548d470fb646946c7510fa21e1fb438686190e69443e389910f0fc24184b018f9129d6481467f90551eca3a7427c93910fb64c946f882eb0e6a186c7dc84f906b242bc1bb827523861f6c1e087dca387470c99187dd19ce4ecc72a5325823602ec809520589a6133490293250fed481688787e120c2481477b95fb2c06544c720936ea21f1f8488790050fc64ae427c87dd29d64fa43fb8755260e478c3d684470892351a9f4c7dd29d642d485792bb27d1443e88787dd257213e422384492a254ae695d87dd25721f6c883830f00ca42ea883c70d220e1fdc1a990b509a6133494887dd25721f6c73891cb1efe1cf2a18d4310fd9496e8c3843f24dd4c3e987925a995332a48ab5271a4e2455a9b4d36922ad4d869b09156a7db4fb46eb4f1f9e3e455a90ad21522ad58a68ab93ed037142268ab93ed21113cc679891569c6f4fb471b550daa1a455a7add3ed1eb53ef67de9156a937526c8ab53e9a7da) (ReplayFast.packedGroup 6 0x48148d587db19ce545c92882810fde52ec95d8ca3a4a20a043f78ef70f460f0490294ed235e13e427d8fa91d5a4e4c95790130fee328c0b1903f23c2436ca5e52519dee3c0c902922706ee4dec92892bb1f9e478c1bf92151b921fdaa8bcf03078255248f595171d3146ae95d8f031e721f8405e9205244e438c7aa901300ba58048d587f721d348148718f03244e339c7688ef723de43a481f4ce7a6161eb49bd8fbe9da347ac76091e31f7e464c6d694f4ac0305bc0b180ff1c6e3bdc77051ab8fc248149138787017a4abc8718f0323563b049bd930b1c7a58048f98ed10e3a494ab00cf031c7a1e1c3a190dea3573c0c3f09205017a4abc87191e31f7e1d443d68e3d23561d0c76851ab8f0e47843e392529da33c0c79c92271da2574c07f8e392356494cac28ced2bea5802781cf0320c21f82925ce9d24954b6696c910919ce36dc39a4f039e061f84984920519864c2c14082751e12415496c87ed1e0240843ed4f098fde1f8477b91af29da47bc8848f091e263cbc1c187e305523ee4810902b8fde57d467687db297640aa784cee90fc246bc3fb87870e6a3c247dc873d21be39f415487150e96339c9a1905720424f442804cc3a6123bdc8d79227240a0ddc0b48f032626330ca7691ef24b6383482a87ed07924b6491383770fc246bc7f593f71e5e0dfc3f182ab20423ee43ed8fa91cd61cec95795249fd741543f68e6325b20ddc3f091af0e6a3ee430c82ab1fd64674b1b9241196234b47488e7928de33641b38d0f1d1a39d2706d1ef1dee0a9c7dc87349e074c249898ef7235e53b492d9205244e1e9438387ef05020ddc0b487091f4e3c0c948928101fe4abc7aa9013276e47847a38ca31c1a144479b91ed2212477c6604f37abea47bc77b920d20aa4b643f6924107923cdc8c74fa7a71e1402984d25b240a489c98490e31f4e503c8f68f1d0fc23c0c05e917f0fb60f04a5487af0fde456c9aa828106ee34b47cf919d219651647dc918d0fd93c76984925b244e03f407f9205281e38548f68fa70fc23c0c8098f1d02de33063fb8cc10e0e1c0c3f7828106ee34bc6f88d071f3e3fac67d8c9b2c9239e438e83671d164e8aa07cfa724b64814913920d20aa4b6473187ed281e0f247aa9013194637b413a870706ee1fbcb1b8cfb1f724b847cf540fa0aa1fb49068fa7240a438c94883c9281e1f848d08d3b017a1f6c96687af0f5639948f592dd1f0e1854afc517fa3da38548bf4fa79f4e1fdc3f08f1da40a3c4c91393f721c640843ed83c11e3a48348d14f1da44e481498490e327ee3c4c81087db29521fbc1408377069e42949dc925b07823c0c70a8e3f1be21f8c05f937721fe39ac78e80fe9e274b646c34fa7a40a438c7d387ef0f0e3e34789918b24a6437c3928723203a49fa7d3c7e1240a1e1c8718fa723d61ef4789918b0e7a1c94391901d24fd3e9e92d92050f5a502c7d387e324420a0487192270e6a3ee47f5963728b23eb43ed93270782470428094f121814c26984930b240a1f84a0587af1ace1fdc92d8fa70fc64884871962b2a624d143f792271fd658dca2c8fad0fb613448234fad9f5a1f82b15d20526121f8498592270f5e359c3fb8fa70fc64884a05925b1a021f6c9a296371f5b3eb4a3753459f721cd27d3d30b240a489ca228de90f4e163c8818fa7268a58ac96787e30b1e3904a128c9d291d3e9eaad8fa723254c2698496090a3e46aab04d20521c5359e90292271ace58243f191091c2a361c77487e126124fdc8d4928f1fd21f6ca248f552b9e02ec6f8834f06ee3b8ca7d8f6f235a42c4b0951a9ac124c2c1bb91a90f5e0de41578fb90e69496e9028e3921c6496c91395271dc23bdc1bb80410fde203caed87e11eaa017403293d920aa55543f655279c724814871930b2bb6496c13a91ab1dee38dca76880f0fc24abc810922125b24424673952705524e3ca71525b8fb64814871925b197e03bc9578f552026328c77d827529fe09f477b94ed1bda38dc96c8d8702c647d277dce39197e03bc90290131eaa328c95787e10782438caed922706ee3bec852817323e64784789918b29da46aca1794a91e0e1ebc3f187350e7a4e1c9318f910fda50cc966923d2a013e463f78f9120aa3aac67f8ef51d3a543c6f881c328c1496e9028e3921c6489c92d92c31fce476477b931326161e9c71b80ef06ee05a49578f46a58738e490290e324b61f6c1e095db0ac61584961828104ea53fc13e87ef1dee4c4c82d8d7901de3d548098ca31bda488496c8d870fc644243fb964119ce3e2c37e94bd05514b0e2b085632a2e38e490290e324b60f04aed922706ee4b0c77b9313289603bc7aa90131946381c6a98e0527b2483482a92d90fda490478085bd280d381e77b9227240a0ddc70392411f720f046ef5241854e0aac7319240a587489c9028e3906ee545c1e090e3235650bc9618e072ba203bc7aa8f072b521f8c1a89084aba348149139517237654348d0953f1f4f4dec3f6518d9ff64632aedd2051e3f47bc88590e3235542168428f2f1b3a48fa810c0bd204151bea24946f1bd93e6e9068e412345488e3348fbea40b0dcca5087e12c06481418792271f7e488c336865b0cca3b043f694c3054e3bdc7cd94531bde3e34a048e011c7a1ebc78f95db0fb61cf43fb8fa71f153e6e3c78de921be3e6cae85307aa36))) (q (q (ReplayFast.packedGroup 6 0x478c931909f235e3cbc7e087f6a13f3bdc84f928b1fca3b446e087db2616502c71c8fa30fde0bc40e3822125e54b9695d90e32a661f9482a8f5b0fc24b943ed80bd1eaa51e43a28ea71cbe1fdc80c952d1dee542ca83552da9860aa2972d09f268e51e43a192e4aa674aeca9987e32a5a1f6c84f8f811d4e1fdaa96d2bb1eb654cc3f190e328f2478c3a28ea72a5a1f843fb91af017a3bdcad18f551dc23704a9490190a4e1c2ca799096aa6754cc84f8fc50fb5415695d87e120aa35443ed8f5b017a51e49428c8f00ca3d6ca3c87430e8a413c3f2920d23c6468c77b94ed1c6e435c6e487f71e5e3d8cacb8deb2685468e9068f5b23c63ba43ed94790e8a438c82787e51e72542c7708ed123463f948c9941710824c2c3d0940b233e1f8c69395d92a1a1fbc931957d1be2071c68b8f329aa3413c3f2920d1eb6478ca3c8745078235446538ef71b5a38dc85e95a3250e4c743f1504fa09e48347ad83c1213e54cc7c087e30fee51e496f8eaca09f1f6c3f08fc50fc6438c05e904f20aa3d6ca3c8745241a478c753952d0fee46bc77b95071c120a9442082a127e13d6e7ad87ed2446339c3f292272c06443c3f78dff20aa08841408e3d26f6513466b4dffa44637fab01d2230fc2418467387e52c06431c9dc87ef1eb61fb4878905526ce385474e8df129825344383827d262e3bdcad192d92a294c5e67387e524463d6c3f690552c064d9c74e90611c2a3b6498b922729fe3ea407f50f199ce1f943f0922320c2580c9dc87ef262e3d6c3f6922723de43c4a51928d1c721f6c05e9013249603fc0ae8ed9235e0a9470a53b9a7724c5e911931720c21f829dcd3b924463d6c3f6905519ce1f9491383c121a61f6c7b28e9d1db242443f053b99eb61fb4110828124464154a26922723464decb0187e0a89b3bdc8f782a69eb73d6ca2692230fc24184b018ce70fca431c9dc87e31c62044c91080e326ba480c8bf53b999ce1f943f0922320c23d6c8d78ef72772580c1e492271f563f448d1955b21fe50d4ad184fb241a3824915811d1c2a05b476c83771c1609f49128f131bd93d6ea2687e124464184b018f5b19ce1f949138d651fa24a44809811d02c20ddc140827504fa1fbc6f6870725b151363f093b924464184b018ce70fca0f2491391bb2626468c906944d1c2a53ec1ac81612026431c8bf54fb86ee53fca7d9180a773488c830960321c53d6e91187e120c2199c8f783c9262e468aad1c7e11f52404a911cce70fca489c91187ad2b46528488787ef05023d6c3f193b90fee1d54a8d9430ab47488ca5087e119ce1f9486f87e32b4619b41e4928723c5568e67387e50fc2488ca5090df0fc641b483287ed2b463a545ea94150fb64af471e55a399ce1f943f092232942437c3f1922704fa4ee49bd8ea70fed3a5652e8a1519ce1f9495389e912923a547518a0b214e29a454f95a32c1e1f8491194a121be29d43f192272bda2774adc89f114ca450cae093592be656bcaeb8b47256a0ddc3a28743050234fc859963d169a34d4a2f8f7920fe385c5a192bb23063bdca7692151f524fb28c1d2232942339c3f292270fda4aec8718c2706ee0a045a68f6d22be2f6c3f787e121be1f8c69f82750f562c8c3d6928d29fe1f6c05e91832042404c7aa80ff27e6530c39a932f04a24f9c995815d24a647e470995c3235e447c8568f0d05363ad45ec8bd7215238848ae914725fe577295ac7ed19ce1f943f092232942437c3f1922706a61fdc3aa836f2a3752849bd91e2a1bf3ea4718522399ce1f94911828106de1fbc95d90df2a364854774952d05363b243df9252a4471f84673922724461fbc3f2940b21be1c1ca8d90a51dd254b41bb92b5061a494c3df9656a447488c3f08ce70fca489c95d951b1f7e3ba4a96920d0cda1fb4825937b212a0c3c7d493070fc6044c6748fae99cf1f8467387ed07923c0c33692052b9e3bdc95d8e3709f23ea49b08dcf1f7d4d86957936109f5573e95d8ce70fda3c0c90290e31fc94d869c793610e79339e3f08f03240a489c67395cf23de52ec8fb90e31da152eea5d87db2b9e40fc0628e0b1e061f6c3f18fd324461e8c95d8f030eb219a479c9205244e438c95790131e3e3cc4b008e392b324782ae7d2bb244e48147818ce721c63b44913920529761f6c7818f39207e031487190132c02573c02e92af1c7a382c77b8ced2bea53b4ac283bb1afa43a43fb4d7d8f0e494c6be91e12ba645caac2d2af21fa56143d286fd24ba4964a6e92e6ab0b5614a7194e6a977489c9028f03207e52ec0628ddd19ce0f04aa48e0b282a545c71e8ef72576404c27d84f91c6e58046b5927124a64f746518ca8a9773c0ca0a8f03240a489c67395171e063bdca5d951f050249447df54bbabea33b4781903f256e0f0427c9227240a339c70587ef29761e8c9c18ca323ee1f8c73584e909da4024a2a503fa07e3c0c8d594150fb540fe3f091ab1e0648149138ce7207e52ec3f7828126f63efaa5dc7db07825524a5d94a91dee40ac3f194dd2b0a1fda815c7db078239ac37e878d0f79515637e95f519da1f6ca2a902b23aa184c1cf8f870ff6145c6fb5383a1fa3bdc37e93830fc647dca6e94ed24b140fe91387a3240a3c0c8d587db19ce0f04aa495171dee494414087ef207e1bf49c187e323ee4d3ca6e94ed1a9e1fda81fcf03244e) (ReplayFast.packedGroup 6 0x34cc7fd928523a13e1ea9f8d3b1f0d45d683090e325ca1fb41e48fd10fc63d6c3da9175214a46bc8dd8ef70e6a14046a391eb1a96185473292ad1f0e50cc9c453b789e613949db4fd19fa24b943f64fd19fa23d6c9728b2114ba309c1e494ed20da419463089e920c24a44a1c84fb256213a44a4931f1b2a363470495ab1ebe3f8ca508dcf2ab23d549578fab1dce52cc91c8f752a1636c47678f9b21ae48948418a9f085a361c9538e43289244943ed84d11d02285470854eda5ca1fb41e490611fa253b477b91af2bea3d6ca1c84fb28f213bc9c79291294251ac6e792af1eea1fdc85a87e51bd65494a74925e9dcf3b9c5ea5453a8a63fec8bd4ffd8fda42f47fe943323993c4e3fb8f131bd24c2c97287ed07924c7c3f18e3f1b3a3bcc797920d1cc60a8c14e8d291d9247f46888fb51a12341c682919919f648fc7418dec9f6b1fdc3f18f2f288a3ed46f89087022a46847338e41297246fa7dac7f70fc63cbc7da8117202e34a47be91fca3633d6ca3c52e59eb64b94a509478a5cb1f847ad92e523623f8c67f9061237642fc82a91091dd250247d492af202605143f19015279a48928d8d2e520aa418467f91bb23623d3c71f8f8522f2461c3f14cffa5ca33fc74e905520c238549a68ed92672383c86f87e32c821f6cac8870b0e121c1ca495591a1be29d452e934d254e4b944f487e320ca56448188a6d225a454489f8a0b20da418467f8fa91eaa415470a93391c1e59043ed89492bda3ac45348f6b227644e403295a3023a39cc74e8ed928123d049f990e322123d6c63094c323de3b84aad8d971e4e285407f87ef169a4db469295531f1a159459b8bd52b5a56346c396512041365e3ed8ee11b2e544c8cf8ceaa3df418477b91ef289a4b641548cef2041437e86f934da8123d049f992e520c2438c67f8e9d20aa38544f48a5d22a23d6c63087e5153a4d347498ea3230e1f8c53b8f5724c644bc3fb958d1be21e1c707964d298641f48188a0b0fde2d3c5369315225a583c89c916d221642847228a150e06429c9988a6913ba3dac4f895c1140e4d64adc8b4514ca3de48b491632b5e575c5a08f6d261e2f548f792f521e6457c89a8bdd215a570c59e8e171d4a45948b791532bd6252469a962104e64ed2987ca9d14ba1f949a68e931d46593450590a714d23dacae08e0f1eb61c0c99889dd13e2281cadc8a6522d2458cad795d70fee1e1c83e8b4f0fde4c548188a6d225a583c9ac8b451ef24544897913922da4c3c89b96212bd6252469a510b953a29748a893f31e82461c53b912f25ca27a43f2934d1d263a8c67f8e9d20aa418470a87e324c637c4b26903114da44b4b0791391eb63d5c3fb878720fa1fbc98a8b4f1416530c9b68e0f1fc63184ac692212812438c613930b221651143d490d117aa0abcad8873d12921f6c69a83c126ea3a6c97d8a691ed6462450a914128ba4cc4adb8dcd178e3d7c86087cb1ab946268c480f7022e43b28c3c7e528124b9483090e320aa442477495a31f52461c0a48f551cee4c2c8859347281651148818ef70fde3c1c84682210782163c6d54e77a5ca4184ad18fa91eaa41548848149230e1f94a0490e31eb639dc8f58d471c7255342ad87b726d6556c8cf83c120fa33ae67587eeaa9b1f947ad92e520aa41848848ee9202a423427184ef256240ccaa695929cef4b9482a90612212568c0a48e151dee47bca768e371cee54b2a04d2e520c237a4ad1918728121f9486b94ed26a950267f087e31eb637a470492e519fe3a7482a90611c2a3b6499c8e0f2c821f6c8108f130fee1e1485094af26da524a972cf5b25ca50247f08de90fc64ddc3f0952f257651e46d987430ede41c47778e3b2a861402a97d1872576568a9bbcde90fca1f84a4d9355089253b427c90d725224ddaa04d2e50cca196c7ad94531bde5024a9787e51d8247dca4d91bb262642fc8f58f470f4251e28fbc5370fc61f848fb9089262654248808f3caa5f54bc3f091872576568aa97d40925ca19943f092bb2a5d5026a048ddd25ca199433490551eb64aeca3c94c30e861dbc39e87e12b463ea48c38f552166044c83895e119b61c5487c930b1b571fdc6d587daa1673d6c6ee94790fc24aec97295a3230e3ea4a04873d0ede1d0ca6189e91e824fcc32d94530cca56c43368b230cd22f5482a87e51d8242cca4495e121b637948f950b3953a1f9495d94791eaa1f848c38743142a42cc52e8c61263a38dc77b8f0d129243e4a7a94cb1f1a1f6c3d08f691d8e3d1c9a5963d229a585aa04d2e50cb6514c3328f5b257651e437d87030ede1ea43cf87e12b46461caf090df0fca3b04a0494ed259d5786af087e29bbb1c246ee8f5b257658a46f487b5257e46eab14cf5b28f21f84972876f25763774b148ef70cca196c6f78f390fca43ac7c291bb0fc61fdc85f90331abe423468095090fb558a695d96289bbb4b947ad8ddd1dee112482a947909f613e464f87091ee61cf26eecf5b28f24b94332865b1bba1f6c84087a929b6111ca29954525dd536ea6d94090a021f949748fc50fc542069728f5b1bba1f6c3b786650cb6420492b873d257653ac79c90e301e603e43f290d120a24c2c6c090c8a9d7502c83e94eb19be36ec7a95051a0161f8c9579051211a35fca828cd2a0e353b483852e5a5ca1f8c95d90e32a661f9482a8f5b28f2)) (q (ReplayFast.packedGroup 5 0x1f7497287ed0792329c8f18fe1206640043f18ef71e5e38da7f0cfe11dda1f8aa3ccfd10e8a51e27c0d2bb0fba4b943f68fd11f023bdc80194a128f13cd69728f34a5774aec3ee87f71fa23d6ca3c8d9b29421d0c70d90e32a123a9c3f287871e7247946f78dc726761f8a79ccfd10fee1f747ad8e1b28f2528475387e51e721e1c6cd90bd2a121f6c1e087430b26165427c8fa9256e3ab46ef90fd2726418437d93b71be643e47ee902d2bea483c8374def9fa21fdc3ee8f5b1c3651e46cd8fe11bde1f9485e87870fb60f04a5092cf2a821fdc3ee8f5b0fca1e1ca3c87431c3647946ae90cf0df655b48d393ab1f913a9e3ee8f5b28f2528475387e30226568a753c7dd1fa21fdc753866d25ca1fb2a84c7f71fa21f747ad9479294202f4a84901329ae19b497287eca9af3f447ad94791b361d0c70d91e31d4e1d443f18fe1022637bc3f294d727c21e1c96892cf295e4a4c3e387ef21221c2c39e4fd19fa21f72830c7a928f13f4697287ed07923f443f18f5b20c245d438394790fde52843cf87a921c6498c91090bf0fee3cbc6ce8e3f1de646bcab48e63053a0a8c1508ef723423b246f18d2921e633ec7f750bfa0c23d6c8ba94790f3e4b943f683c91fa21f8c85f91af1dee13e47ad94790f52528487191eb25ca1fb41e492911c624dac3f250bf9eb651e438190bf1af64c6c7c98f8b25023e9a8bacf5b1fa21f8c8ba9291236238c43f28f551c8a51143c3907d1fc6373c830901325ca1fb439a873d1eea188c9ba87251ada367c7fe92d09eab3f443f19175252246c471887e520c23d54910926321c64b943f683c90fee3cbc6ce8e3f1de646bcab48e63053a0a8c150923f1dee46847648d2923fa33ec6888df11a0a341c8cc940b2b1e521c6a387290e5634f46ed9304a36352848d85175a2ea52848d84ec98fc61fdc79791af1dee4b943f683c91fc23b247de828d202e378c70081171ff643148d05175a0c2438c97287ed07923f443f18fe11eb651e48ba94450f424c2c85f8d7b1e5e54343f287f7263654fc7c98f4723e254246bb8f8b2afe37349d590c12b523584a29530ba2ea502c9858fd10fc64184910926325ca1fb48d791bb1dee3c4c39a93870a02188c73287e5255a402caa780ef01c646749018d2d22fd39967ad92e50fda399472e873d28f21e84a05930b20c23f443f1917121c60f247c38fe71a7238e49188d55241e35043ed92d1017a404a918cf5b084a10bc9184e39a0c2438c7f38e391fa21f8c910926325ca1fb41e491a1241a385415790210fb6483c6aa85950d6637ea810d0211ed24ed46f84d3987923f443f18fe120c234e469d84e52342) (ReplayFast.packedGroup 0 0x3f092bb1eb61f7295dd2bb1fa23cd43ee52bba5763f44a4d8f8128f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12002010000000000111102000000000100010002000000001000210001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12002010000000000111102000000000100010002000000001000210001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12002010000000000111102000000000100010002000000001000210001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 45, 60, 97, 112, 128, 169, 176, 180, 184, 188, 232, 241, 253, 256] 0x12002010000000000111102000000000100010002000000001000210001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

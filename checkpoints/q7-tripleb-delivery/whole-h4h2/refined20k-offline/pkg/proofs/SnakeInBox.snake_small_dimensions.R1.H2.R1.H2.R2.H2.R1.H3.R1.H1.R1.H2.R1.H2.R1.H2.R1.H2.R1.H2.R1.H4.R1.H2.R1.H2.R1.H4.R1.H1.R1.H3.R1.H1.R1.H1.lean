import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c437869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd8daa248)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da394668c5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x128820)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11e88c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12e8ac)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x105147) (leaf 0xb155b2b4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11f88e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1161a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc05792f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf85e925a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1161f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xcf597242)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12c8a8)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe5dc4250)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b924c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc357f23c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf75e725a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc838e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xce595242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff260)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac568ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f8ae)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12b826)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4346)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678cb)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121812)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc4d82302)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1622b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf95eb25a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc758e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10213d) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd95ab248)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12c828)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc8250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcdd94242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1171a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12f82e)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45582d) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0x19626c45883) (leaf 0x126645488))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668cb)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfbdf03de)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f899) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1181f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10a60d264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf3de0258)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c678c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x130830)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f2fc)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfb5ef3dc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbfd782ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf7de825a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1141f7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xced96242)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a839) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac578ab)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x1822844e821) (leaf 0x149862))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x117197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121892)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x1131a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd4da2246)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e82c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1318b2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xff5f73ec)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd85a9248)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b44ca407393320dec1c08073074e0872208c2250caa162c2c2440f8caa24cc48d440b9322169c30b44058ce60ffa201c771148e1dd2200c8291056086a1ffc7810ef6087a1fec44b034204f40f243fb86a2104a1f9c7cd07e50fe616582cd04310fd60dd87a907e71f4410f43f18b4e20ac2c243ef93221884518861a87db0344069821c87d31e2c3c7821a858f0b241638218837b06f44ec81b8837726543d281bb0f510f9e70e8e2c85430a8463c43e3854231da1e6c2a118e90f061508c72877f0a846384245848a2e3a1dbc24517190ece1228b8a876309145c443af848a2e1a135c26b17010eb61358b7e871309ac5be437984d62dea1b6c26b16f109b61368b6286d709b45b0436984da2d7a1b3c26d16b90d361368b5a8697002c5a9428985122c0a1a4c28916010d1e1448afe868b0a2457e410d821a2b8a137c26f15a50d061378ad084e309c4562426584e22b0a12fcab504be0994553432d84be2a8a195c98b0dfd0c964c585aa8637261c2ce425d9312097202dc98900b50be649984e90ce10bc64cd894d0df6215a177c98d011e0cf406242df8f2a265c199830685bb0b0c10c42db8b4a187a16bc6230b221822167c0c713190ade64886fd19250a86636800118dd0a7e5b2859916cd00ae4c680c50056032214cc82d105e086a14bc98f0c122844303428f95b62b74139c4eb132509b65ab822516b109ae5ba8b77021726442d4810b1335099e5b289d316cd098e5c88b93025b04b44c785d1132109165c18229170908e65a18b41139a2c62005cb07001609a41448b3d04722bcc5818b1300160a240868b3d04722cfc5928b2716322c3c580828f15e108e65978b2d15d22724575400b852e0a641448b0504d22bdc1398ae704de2b64136824504c6099c1358239001638ac7148a688017002c53b423984722a12135c26b151d099e1338a9c84c7098c5564245848a2af2136c26d15950a665838b16852f0a24134810d16522cac58c8b0716262c0c57a828f95c62b6c4e18adc84bf097c54882211525097e12f8a9485132be41138afa84d304341398ae4821b0a24147826904ca097c55b8ab915622a945538aa1152a0434549428f84e22b1a144c26f15a909ce139827104da2b22139c26f15ad09c655f8003158109be5668223159d09b612282691575091613182451555098e13382631535099e1358267151909ae135826d1c52389c533426d801629d2135c239150509a612282651551091613182451531098e13382631515099e13382691c4e38945324269801629ca133c23915010996122825f152d091613182451511098e13182651c4a388c5314265801629c2131c23914fd097e1228a8704be098c7108e1f14bd098e0058a6c84bf08e453d4245848a097c7118e2114c1097e0058a6e848b29f411cc98914f1002e4c28a6a80130024507800a84670024506800a84630024505800a845f0024504800a84570024501800a800f00244f6800a800b00144db8006845300144da8006844f00144d98006800700144d88006800300044d78002844b00044d68002844700044d58002844300044d48002843f262c4c389a2843b26244c289a08437261c4c5899e843326144c4899c842f2604005421592fe002a106c97d0015082e4bc800a8413257c005420792ba002a0e6c80d00150726405800a838b1c5c00341c38e2a001a0e0c713000d06fe388800683771c3c00341b78e1a001a0d7c70b000d06ae3848006830f1c1c00341858e0a001a0c1c6d300050606368800282ff1b3c001417d8d9a000a0bdc6c9001505e6363800a82ef171c00341758b8a001a0b9c5c3000d05c62e0800682df16fc003416d8b7a001a0b5c5bb000d05a62dc800682cf16dc00341658b6a001a0b1c581000505862be800282bf15ec001415d8a16001a0adc509000d056628380068297141400341498a06001a0a3c501000d04ee27f8006827313f4003413789f6001a09ac4f9000d04ce26a80028263133c0034123899a001a090c4cb000d047e2648006823b131c003411b898a001a08cc4c3000d045e25f8006822b12f400341138916000a088c4890005043e2418002821b12040014109800e11fc0024107800e11f40024103800e11ec0024101800e11e400240fd800e11dc00240fb800e11d400240f9800611cc00040f7800611c400040ef800611bc00040eb800611b400040e9800611ac00040db800611a400040d988ca0022067c461001102fe22e80088173116c00440b788b20022058c435001102ae2018008814f100400440a586960022051c349001102861398004813f09ac002409d84ce001204dc263000902661198000812f08c40004095845e0002049c22b00110206114800880ef088c0044075822a0012039c113000901c6088800480df043c002406d821a0012035c0eb000101a6052800480cf028c002406581420012031c09f0009016604d800480af02640024055812e0012028c0950009013e0498004809701bc002404780da001201fc069000900e6033800480570194002402980560002013c0290001009601380008047009400040218046000200fc02100010076002801f000d006e002801d000d0066002801b000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd2c11c8b2080170d2c11c8269164a2cec0058b548daf098c5ce426797622ebc36b8b9f04ce2e8236bc26f16de0eb41db836b84c62e6a137c36b0dae0d1c59d826f04d22c9a36bcb51068e2cdc5968b2f169e2d0c4e78b40868f09bc5918b0704e3097c585426f84be0434588425f868e1b5c37e826f04e21b4c12f46fd851e2b8236bc6c315dd1b4e55784bb15611b4662f800718c11b3e64f800519411b366568721195d1b2e365898d1ac20cfc6af46cb9abe201c6b046c99b8623046e243499c1a08cc70742899c2a002470b4269821a2c5414486c304d22bca086c3490d920a3c08646c98d862bc215bcc93056e266c12d8c9080e726641a780728d8f264c49885970ccd1b0e574809115d51afe5a08b430d6f15d42b7821e8d6733746788cf319c6339466b89fb199d1ab610f86a1844e087234dc4990c151a662d2861c8d1b1b8c3b046898fde1fa44d34687800209fc11d82348d03264c2cb899312621ab4336466589c619c232dc66d13250ed66d383b51b511966453890b1149192640c88b9114d191e2888493091919163c984df09ad16c62d8864390121c02320c50f0a22086a31fc71d116e229a31ec99111c6102c31e86f70c2d18f62c0876c8c2f102c10d46158e560c22308c4e504461e4c27784ca8c0b264c49986688be306ac0c285f082cb264c0b481650cd118064c98131043e05b40b986688be7264430d81670262087a2f8c9950ba629443d545ed931a04ec0ad85548baf172433a846a8ba71e8c4ca45d18cca264a0b3c9910ab6059c30d45c98cf219f41ff45c7857a0aec10e45c5982e306434089928b8734c469987e5132917064c8855b0c36042c0b3832484171abc10584648b7f2464528892085bb0afc16e45bd914628dc45545bb929a208c48c45b985c2027417345b79036207410d45b58c0a263a2d5c99102ca05b430c45a9931a155c09b85a38ac6087a185c997066e0c2a2cec99708a20c2a2c3c195027a114410781e48b0704140d945818e4e1ca410d44bb897626422bfc3a7075208722bec807131904de4c68557026e154a2bdc1e703e227ac34a45798f4a26522bbc83b133115ce6d3886d1b5115c61f982e30adb1f843f3821e8ad71f843ee87e7043e157e31989a68ab7185c4c8454f93320ea4079837e8a9303fc0e381b48a83093417b82e28a7715dc2bc89a68a6f137c29445358802215a291cdf3086237d228fcdeb1bda24d44ca402f87d600ba018c61f142e1872010c991004200c44c78437132d14764378875134d0b4e2728994807f209c412821a806b2f345f140338aca159c169402f84ae0aca011c5370a8214ba010c01f004600bc01a8031131e00cc01f80210196118422d84650a17264c27489948197032c4c645098f5a2652283c6fb11d6110227ec1590292149a27cc46b0eb5120e241898e89a7169c42b44c99bae08bc6ec4033806226440198035004613f44c788bf09f2265c4fe84c90a0e134a27ec031131e116c00f803f004213f401780350046119426489fd132d141e27189928a0b04d40a3855e8a07279c0f344fd931a083c06644259b4e36a443d887d043d030e066898c8183087c37187ac8043008401880351322030c4c780330006008c11088bf08c22654244898f09ca137c13e86e30182087c10d86230b92181a060c48909ca0302063c98d138a031a060c4df04fa1b8c10d8587043d0086011802f006a00c44c780c308c2140c00f8023004200bc01a803f0062263c0618425018213f2281c98d08ca1aa44c945019a0e346a27fc5cf11c61c7425f422b9ad608ac6b644fd803e008c010802f006a00fc018898f018610944e2898c89f7238c45644eb9bee13aa263c99705820c1a061c4c7100e030a242c4851c0113ae2428dfe818700c44c788bf018510462e485a708210b4e4a48945134d030e4c882d3098e00c401980350006088406144798d761b0c23940c3931e13ac04880c308f113e64c784eb88b6264c2c8845889ab13542ac447988f2263c244845b1326116426e84e30b16087c36b821a88f3147c291847909ab285c2ad44d387fe1c743ad44cf931e18140b68602899b266c42c8a5b10b9120e0b9816f0c0111e628f85230ab10b4e018898f1322120c4c884c701860244018898f005e00d4010802305a611e426484650d6607a43618807096e11ea265c50f09ad13263fc83098612265a23cc479132e1fe418444c7938e2632262c64f0b09130e0a5821e8983238c45244bf914e297445244bd8c4a18a44d344b99b4e0eac6d4448b8eee286c3ba44898eb229243ab44878fae269a242cdfb046237f223dc47b1319120e21b8996890322fc38e85d9114911fe39b87430ee111c63cc847088fb25ac4c1447b8aa628942aa44798d46144c294447793fa0c2223ac973104622aa099c133043511ce0cc81e488d3173c456442588c211a4351842488e31e5c10d446f82b205bc10f446d860e265a235c77d0efe269a234c1e9059e1acc232c529144a149a231c6fd133511863fc845d8616265a22dc6a9132511664c7860314661802221c9471296269a220c76f14921db221ec98f0c021d6c0b983fe88771ba4497883a87eb0fd44ca4439873627cc1ce443788a2115421ac8bf0b9e238c214c71d114910964cb82cf0616144c3fc852884fb1c6c36e875884ef09f413b8218883b) (ReplayFast.packedGroup 6 0x34bc6a0492b9a5a3502480cd071a3923d666f8cf491db338467a48e999c233da473c3b319950a8661e82a091cb30fc15048dd982630a246bcc151855234e5f58bfe919b2fb4600400b80162f6a462cb330699097e462825f161923165848b1e8513381414443b79c060a221d6ce051c110dae7018e0884df09bc5e1432d84de2f02005c26f00162f12138c32d175109be462836b076e0eb4138826f16e123161968bac91870cb45d542899c0e0a22242cdf90909147e6f4851e9153379c28f47639bca1d8a449cde30ec513266e084c890ff36fc26446d39b7a1b4a365cdbb0da51b0e6dc86c287c735741f143cd9ab60f32115cd5904561b2c6b2422b845635c243acd2110df3434436ccfd10cf339c38accd10d9f0adc65e43b3991a0eca1d8cc8907610e2664283888d9b32041bc42b7877e1b343678c7f056e3252367c6cf19451b363668cb08543313c1504367989a0d9a1a2cc4b06891b466238340877f21941df86d1188a1c5462a46d18da2318a432cc2f10c3306c42fcc0510bb2fc442dcbe110b32f2c1d7cbb706db098c5d1434d968e0a3a131c6c904c60ebc1b68b69168a0d32131c26317291b2659883e796122c6a132caa104c90d2654f826485130f9c14483491c250a261448e1a87cf0f9c36483491c211b261448e18899313246ea86c91b9513262648dde8da71b4c6e986c91b911b4e2648ddc8d871b0c6e886c91b8d1b0e2648dda87c70f8c3658d6887c708ac6ba43cd879a1b2c6b343cd845635ca1e0c3c10d96358a1e0c22b1add0ece1d983c1056e32721e0c6cf19550ece3668cb887630ec41d982b719350ece3678ca887631b3465b438987120ec415b8c9887631b3c65343898d9a32d21bcc37907120adc64b43898d9e32921bcc6cd19650a8615083790e2a31721bcc6d118d50d9e1f183670e2a316a1b3c6d118d10d161e683450e2a31621a2c6d118cd0d061e083410e2a315a1a0c6d118c90cb619683b304e22db41c4432d84c62e62147c28f07620de41b38b6a851f098c5cb4265868a1b0c147834104ca0cb4369459b8b36264a403c8210b1e1954116433f900e0cfc4c6485787fe087c3af81850ee50b4e16984648c8f17542c0821b0966191a2afc7cf0f96157c1f945b18fca15aa192c10b10aa096c19285b106551c3e6988d330b861c3a425c12b0919136e4ca892f0e6d135e11184db09ad1a664c886230d3115f64cb82c506661c1219cc23312ca25ea186c30d067215f2076c22506aa03c4076469b931e189c34d40798446022403c464584461912421c2230a1e1912420c195041e114409e81f0907f0884323447d8446023403c4009801211f229bc5150a6d20f640384c68723088c26542d785ae263a1c6c38d072206ca1f8c22507e120ee5a18569168120e617389f305d120d617589c705c919be2958a1f0a6119b64c9866f144219b2419c6c1001223bc4028982818f031c06544119056104230dc61b132118863108990872b0e544cd466b8cd6264a334c6691325187630e89908c3f187c4c8460b8c16263a36ac0010da908be11788f4903b20f44cc480f90c2266a406c85b133508c611889629017215c4cd480990be266a22fc23308bd0c3e187899690030c344cb450d844e14323d5c7ab13291e9e3d38994846b000411a44f58122262c27a47a98f522652268c00309a10dee1bd89988fdb089407647e9844601e23f1c221005909d6002827487030e044cc437f86fe26621bec37d13310e5e1cb899a873f0e7c4cd439d873a266a1cdc39b1335055e0ab898e82a305444c7414d829a263a0a9c153131d05560aa898e8b0b042c192422d844a1612003c00704591f6e41f89988fb321044cc46078c0e263a304c609131d180e301898e8faf210c4cc47cd846625ea3e4c6671325157641c8998818b03144c645598ab226322abc22309ad15562ae898c8aa7154c4c644a38aaa2632233c55713190da60048466868f263c2e788bf0c0d010e02184a3131d09c61b48347169608e45a08b43169a15a45978b33163a2c1c1384347868e1f241a38b0704e22c7c58483450d860a3c1a082650da60cb454f89bb15411f2658c8b1d160e09c23e2c20f03e1053e0a7898e8f5b1a7c274852c863f0c7c22e430792ea0c1a3d2cbc70c562f2221dc43b13311e8e1ad8218888b00242228466819303244c642db9322188c16d479593220fbc0b38627043d1dd63ed87e3134d1dae46d87679152292c45046d38da62aca28fc51f1be11d8e28f8dee868f0d1c59c428f851e2b7a361c6c315d91d5e31d89908e97265437487f30f49186630c89908e770fdc1f289a48e6f265418f86e90f590ae667182b919c91cb669887d31a651cae015821c8e3318e40c9821f0e2f001410e471598a6084c6284713984e300c605471199c61e0c672470f8fba269a386c307132d1c2e27387f30d1b0ffc346821e8e1311340f84707925a24a44d34705861a27d4183470191c6160445046ff8f9e1f2c4d346fd811e1b5e21581b28bd71c9424b87588bab17542ed821a891b07dc0f343998346068410c434b8bd217ac10d42cf8732266a136c221091909ae2f285df043509a638e88b70ec1099e4c9866f145e19aa122c993126204362c7866680d701ac04b8218819b263416789c70199002e13386d7048a09ac1378b7304da002c583810d161e))) (q (ReplayFast.packedGroup 6 0x181221ec993132a07f40fb8aa712de263c5258591117e19e43e4843d0ce6138424b896b0532246a532c333131a26544c885e711c6299425b8166847f26543758985047d286e1978a8d08d9181e50d8606941f07f40fb8a0e955f0dac1db4aad978e18e45e44aab885a107c539414584e22ef45e88bd3178e16cc0a2883b0692097a554c90512062282553caa7132529be5378992954f26540fb8a6f131e2a963c089ec954708bc4d348dd932a2a846e78a7d0e2234246678cfb1b6e13fc4c78ba1146a09c41968bbd00162f5c4698be911ba2fec1508c0f11ce309447a8c390a020d9c49583b1129e331c4ae8cdb19e2341468b8d291a7a352c1e68d7f1b1a2a146f08905120622ac450861304d61dcc2708a9e954320b4548456d9a6215b46994a9f8e7a15e254ec13b026a1ea20a4c15d02921ea254dc8df00112a6645f88a2952f345c6944a958a12052c2bc49d59332206437488b713a92a4e129839495231b7436a4a8f83fa07dc4c788bf05ad2a36146828704312a2e0ca8197043129163b88a450ee52a26256877089ff22fc27f4a87978e18c45e44a859336365c25c89611b3e2a0e6d78a0a885f2534217899a9503354c4628d5494ff26440fb8a4b131e05a40b985cf0c3d29f663d86eb18f929664c98991025604fc4c782190c46000430f85a114b123fe47f88a494130e945044a7b918a030253ccc170cf63062339c99303fa07dc525898f02de05cc33988bf0f92182419c84e108d6175436e876091ff23fc4534a779332206445b8595087529d60fd81f5134929ce48f8a5d1239283649d886d129e352c4ae83cd141929c62bf810b059d29be4ca81fd03ee25bc4c7821f117e29b63718761038214223afc21f0d1a1b8c50a875e94d70cfc199877114d312dc4c64a678dc606ac2844a65867e0ccc4c684b70ee20ffc2738a638bda1ea2530c6e904d1297e2cb898e94b30594526c4e10435292e4c981fd03ee196c2c8898e949308b410d4a4782e2196a2c4c21b0b1208b2521c99509ce17b43d34a3d9a5234f251acb6701ea2d9208cc10101f604642f948839112220c30d4473841e11ca053c0a713491bc61ff821f0de21dda45ec603023a1822459c8b3117a269a519c5d5114528a645d86fe868f0d1c50dca2b0b69283e4c7849d117e189c2da4a0d92c235fc5058d8d1b3e36ba505c9690d961214449836b09d60eda504c3a31349280e0a384a293ff083c4c64399851a0a1c1cc49f7932e20044fb830893eb2fdc60549f393ca29144f749ed893a27b24f7c4af11c61dca4f6c8bf13d71d6c51f875c93cb12bc47187708a0f12dc28346e587fe087c372826893c3139c3d749df8b221f224edc0010435275e26e855693ab15dc0b887d693a707944ee81ea939f12743ad81310b691246248826c939b22dc37489c98eb2047c3b040c1932a0fd41f984e70181271e24d85630a5d27161f9821f0dc61eaa4e1c9950dd225042bc49c1893e23243ac49bd89e6155a4dbc7f1093e26da4ddc56308dd26de27486a90a5126d62e785e7091a263a4d9c4e10cd126c60fa820503d5192e4c780030326192a4d7c98d041e03124a1c943132926b63e481490cb526ae2b084e30a5925e64cc886b12f126a64ca89410e95268e10d86ed04d906760cf819d10e926864168299069609b24cfc25b0f8e0b824cec69d0b961a520abc98f02a227440ab498b827a04fc16e4989892a09b2376c5e10bba086a093c12704311b6e36d86ed0da9261e4c888d50c52186a4c1c76d0ee2061c2f9498186aa0d4c10c497f8bc6238c450497d89ca1584296497b843e0ffc379877692f326643eb87d90dca165410f49778fb206fc2bb49758dbe1b524b7c99509ce19ac0ae87a890d721a4435821e92db24c448d47a386b21e8a4aac2530469254e199831091e724bc40c891a919714642ab48c58fe6265243ac2910526086240fc81f1042086a437c81f03071bd436a417f830605fc405486d9a7e349c433cd091a25106e4cd83a508360e7a432c99b085604141ca48619b0e367242fcd871b310f066bd8d570781217669a8d4690b7343c691485999d233fa40bc2b719a51fbe65f8cd28da332fc66c46cd8da21b3238ccc1d18611c5660e8c368d9f2fcc60346c997e6303215ec2bd17c5098e1318bbe8d8b2e945df46ad84c62ee22d9cba5177116be1df88751a6d0efe1df886f1a490efe1df886d1a210efe1bc88671a010de61a0871519d50d0615b86cf19a90ade15b834106f20efc64142b7856e33021a0c5ad0682219462445ad875e218461943af875e217c60f43af86da2174604436d86da216c5fa436d857a21645f242bd84ee0ebc5e7427784c60db45dd4263869a098c5d3402d801e0034110805304ee00b215dc2bd0f0a1e1c15d86ac8a3f18c40c68718898b177440b82250b4e163c26244cb8f321374111865709e6132a119c6ab04661fbc465893f12f513de36285b288af1b1427b443391e616ba1f3c9550b590d0e4bb895280c30d0c030426188660982121c4330485090622b82408407115c101407f88ae01fa12fc25f11890a3e12f8b33051e1b245a4434d84be0d341f38b348993132428f487f90fe147a454c4c9115125a643f88a892cf368c6da49639b4a36ca4b0cda31b65257e6c08d9292bb36046c8494f9a9e0f8a49dcd2f1a8524de6968d42926b) (q (ReplayFast.packedGroup 6 0x1a9c357846a867322ec19c48ff91c612dc3b648dd8eb606dc3ac48978942127c3f188838252263a2d0c98f0b9e07d2276c21b04d61684276416f8f9205bc335488193261aa44ef425184a208d2091c03b0fc5047e091811f0a4d215637b821a909b05a430c44398afe10e23afc1af1015106620c841508251a060a38a628b8b0cbc386455f87fe1d7a261cd0305af34646948a0c83fb108420941f5931e188c2c882d7142a182a014c997005220044fb833f0986157c0fe81f703f607d44c9898f0d020ccc1938331131a26444da88e314d612dc3b689830ab6186c2e281470c4a2a6c425866b125a24a4235484b827205642514589933610ac2c447c392962a6a3a5c623043d1b66312861a8d03157c0fb898f132e00a41848195032e21d427f89908cf336bc6d884b91b2a366a33bc28304fe2a2a339c6d90da9157e0148801067e157c0f589f7132226d418488e3041e263425b89830ee2079c0f5820f1322263425b81470bda26d41e988e3097e1d0c39e87aa8b8b042c218884f1336162612d8aba828f051c09a84a28abf265c01489f710020cfc1848333131a279c0ca819703d2264c43a899111c629ac25b85e7097e260c39e8a431266265226dcd9b1b550a3e3d28bb50b65097e4c98669145619aa11cc25f04720a3a261c9991032136c2af81fd03ee130c4c9898f126222e434089ad12ee1f640bb821f117a26d44c8455f89b6266440c80290612079c4c883d30bce238c31f44db932e00a44cc8309116e279c0ca819710ea157c4c888e309b5157e0f481f7131e13fc4c844db8bce12fa261c1f714be264a21eccc319ad0be635482f8883b227444b891a876b369c4408da884b3222c442891a82db34c417e8d32829b04842da407b8f0227ca014c997132a00a40a6832f08da01ec499899280f70c644628991136a05b4145832f132a10740f381eb041e263412c882311b61dac25f896b12ca22fc458898f024a2a3423e808d00f61ea40dd843d132626444ca83b50abd10f621e89910fce16c42c4821e887b17141734259863223144c889b502da1074197899b04b210ac12b8319118a26544cc843d139a136c3a582eb0fc2130a2e2c423086229ca2c4c4ab1105157e2af861a8ad710ac12b82e114020bb220eca0f14dd05b64ca816d1266264a0b6c995132215ac0f3816d04b227520b6c99111b6169416d861f131e05cc0b68125151a11f420e89928ad72a3c4c942599336095c2158991065e26c418e831503d6084450488e3034e06c417082591325107620e860489db0a642c4443d863223144ca899913aa27341f984da885f042c0d343b5929a26444ca84ab096229ec2d2861f02ea05cc0b688630c0a0fc437c8a4c84b307ac1088319118a26444da89b1132a0c7418a899b076a10bc4cd83b503d6083c4c6821103ce26444da89b1132a0c7418a84ab096229ec4ea8a09087a266c4c889b5109604f41e5898f14b2188c111861f0532042c2d0839b04360964548443d897e22fc4c78129024a069c08581b10c3e05cc0b6860509da13843f48299043208b44ed442f82ce156c53d810b139a069c5048998876b10bc2108a72834f266c16789f1073905364cb8195032e286a014c995005224cc4c94029932e0c643888ccf132a29f44628a811a1232ec18e8315160e35dc5ef8d4519f630b41da8997063223144ca819913ce06540cb8a73132610c421e81e90ad6279c4cb8319118a066421e81e9132629cc014884d10a6264453285e70ab612dc25d8ab48053279c4cb8319118a066421e81e9188229cc2188bef1326148c0cb81951502265465d8d7717be3514616802913262992014c46d10ea00a4545809513222ecc2f388e309fe23fc4c788b713323614460814d1322042c0d6855b096e12ec4d7414d859e300c0a687bb0f861f1c284873d0eed053668f82e1011e021c0d3898d0afe305c25b803d02ce156c30d8193029a03d455880030ada2374533821e8ad7266c41188d9129a252448d8965132229942f3846d10ea00a447f8a8b1162025417582e1011e263425b81670ab6186c2d8884f156e14221dac9b1076a26545538993149619e4339899111c229fa1dacc4103ce07ac1da81eb1322083c4da88e3131a1ffc25b87711306059c3c084f114060fd21dac991176608441078d1f136a238c4c68b2d1b9e12dc0b3855b0c360ed44cb88c5063a0c544c9899111c6156c0858167132a265c532846d07a600a427f898f024a12fc55c88550ee60ffc39e84e70af10ed64cd8d951046300c1da88c514ca264a1dac46d07a636dc27f84bf0ed618fc4c78ba1117622c44b589991b0a28d41da85c31a6234cc2b58994876b09c41968145177a002c5f38bd717d223345fe8c0f11ae0a8447388f50a0224ac4a7895d13262fbc1da8991096e305c60c85c50cee05244d387fb13050ed65fb85231aee33ec605871318720d9c1d88cc719b633c46828d171a5234f46a583cd1afe36346cf8967076a21244818da91bc22a0a1daca730846104c6108415186a26941a283b5071236bc66186cb19ae21fc67684851a060dac68983b71a4e13ac69c87631a921b0c1158dab1afa2af66c48d9a957728241674ab98856265445b899914120b3c04a825b04321dcc04683ff0e7a20e43f38508956f1cf43b94ab5931a2ace04780c49563264c4ca814909ce) (ReplayFast.packedGroup 6 0x2b76160899691c323845934a8388aa2a0a550c0fd15b92a4638d8a9094cf299c4ca48838d3e1ac4354888303d129ae3918aa0936b0cbc535499f8bc626d2437c42d133d1e5e3cb886e9197194427088ca947f1c945714599896216622e3c7850b8e1e1c5074a0d947e26523fec197058611f23e1c7fd0f85280e0db899503822834501468786a60afc1298686930b194427784d9119501f6139898500f91b1646186c496cb263404180c896c725344914b61917e23725afc6e9116e1d625aec933123d2d6e1b1836504312d66329891a96af162c3e446c7932613a435486c696ab352c1e64b53905e103a5a8c4b70ab52d3e4c888db02cd21ae4358998969b2064497892290d721ac2ca881c8c07263c24986029583208c5604ae389622b8a5a4c991169223fa178c82311b20bc25a5c4df07212d2637a8a00927f083c0de47cd927e1f32310c121022e18825a3c21313a507f60cc81fc968b0d741af821893831ba44e0494f929e257259fc573133526fe15e8bb28187263406489bf01852bde69c822b95ee35241154a118a5a2844297474b8c4e1d2a59ec175043d2cee5a18b4101ba15a44c64ad195a21b2a59cc4b9084a266a3c1cce30f0633922dbc5b70dc21b524fdcce313f6339242ec85d07812cde25b8770889f113c4cb49439286264a59ac99b075203fc0d34b33931a083c0644b31824a04a410c4b2b91b6039e13588a081c7282407180e70afd2ca66058c20959b263c24f8acc964f1b040044b259332164c2bb48d191a2238437f4b23932624cc27385d089ab13544c64b21896a173458fc49304d916662e6883e8b0710ac2c14191982e19ec60c4151931e07dc0a8418f831e06444d240f581ea16644c74b1d81161fa2518caf51b1920d6272821e901f096c41a480d9336203c518880c9637023c1734b17809a031a54ec08f1319135e4ca8a9d09ad2c5634f84e90a512c4e329893312492c4600182f704392c3e3298992961b24cc3e4416982d2187237cc6f90da92c2e45f88ac8b37084c04781b28303263c0a980f581ea166c4cc4133960600ac2dc821c8227044c0c0813296131c446764b05931a03240638083009a15fa4e4c7611392070410f4b03931a034404280c88db3264435c86d896031fc44ca418d978e2f240c6819304392bfe19e8afd811e0b822d1c5610b4501c60a7807102a1119e25b8466950b035406b89a49503028410e4603931e165c45c8602933b1aec4ce49739b2e25844b48485150a367c6d786cb112613ac4b98a8095f704a40a74a83889a23ca42ac99111d6102c42a8440941f08a410f49df903e25d246ac9951266283a3d3c8d50efe2912261c995141a1e9a1a4c3491506277c6798d0519da130a16bc3491506277c16b4a8586922a12505c349141521fe1a4887e929f2a0c4a743c193be2a0c1e046c386921b0a115ca830455230e14f88c28d9b29f436642b7853e29f413282b719b10e2653e8388875f0a7c13283af186d0ec653e83b091cf29f4473432d853e0cb2138c29f04e1098e132829f04c509be14f826e86830a7c53e82650681205e132829f14fa205a1dfc26514fa0a7c1df437984ca0a7c53e837919fd1ab6132829f0d5916b614f82650b592be6132829f075e30c215ec29f04ca0af213bc29f04ca09da1a6c29f04ca0d3211cc29f04ca08e21b6c29f04ca0db460648d38016234a466c00b119925a61a4896889930d2426448a9869222a2369c3490da51b2e1a486ca92bf277c4af495d93be25721e6ca8307990f8e5418d5107c52bde4ef8d7c95eb277c6bf4af38a2a145c10d47f78fee1f32375c6eb13292bc628a851705312bbe08287ec95db0f0c46084be95d7086416e825305c12ba634f846295cf0f0c46084be95cb265410d8ad90dba15e2571c5110bca2622570c13d027e086256fc71317de2fda56ec98d020212ac2d44a2d931e1a6c24c8627145919ee33f867b043d2b6e197846c88c71aec2f1869484b7096c2314a918dee2a4251fc7a7147e1ea256cc7910f26086a516ca2d0b690aee67182bb19c92b5e25b88eb0ed909fe13f828304312b56092848c92ff25c44bf47058e0a265a2b4cb430ad22d02569c81f04361b844224ad19b5e36c42b98d971b352b3e4c78493159b1aa43014acb841e07aa564c2b919ae32ec6614ac7890a224c2758a80958b0d2c4504ac38e361c7c10d4ac188aa11342df4abf8e3a229a55dc99705022ae618c847788ee117255bc8b711552a9e4cc892f15371b842bb400b853e2ecc196800a93bf35dc4188d78853f2d944ef8b6516ce2a6c14f8992953703d44c749df9332166c5b343499b9e277a132c26509420d2253eca7d13292a0e6aa87f91aa52a067058288938b27144ca4a4b8252292a53fc12b14f70fac1ea4a6f8f4a2e82536c99b04ae0fac1ca461f8c62187a024c04900421f8a532c78113dd298e3b9816707fd1d7e3af880894bf095c19782ea94b329b44ca4a4d931e189c1a3c5cf068d292e0298a4284ab08d4128825511c61db2521c0370fc515662ac81170aa528d64cc89930b2a19a40bb881c9457158c24d89c7143f28742954a1b8aca159c4d34a0f932a1bac2748578941b287c2844a03838206dc3d34a019322238c25b826b130527ce354849f08c927c619788e314d5277e471899093b722fc23449d5931e23242cb8458939b)))) (q (q (ReplayFast.packedGroup 6 0xf0621587ad13350a7e3af8b07137d09965bf8b070ebe2e041e08a7d04ca0a7c2d78d468a47148c4b9434996fe148c1a442d78a460b5a505c523141521665bf8858856f1d7c5838b81056d0ebe583875f075d24065bf89008a032dfc2804263960e098a40bcb070ebe205a1dfcb7f0ebe2c1c5c083be8d5b2c1c35645ad960e1d7c2d64af9960e1d7c57c42bd960e1d7c15e4277960e09da11ccb07047100d63af803486db1d7c583836c91a71d7c469400b8ebe002c5f58c00890b148c24244eb8a4613aa618cb7f1a052fa63af8be897cf1d7c5f34c2f96fe341227dc5e3116e25c440c871d09f5270e3f889c298531bcc614897a98571aec4c84c2994321dca613c3ff1489307e3ff84b30ed919b6133866c983b08941fc47ab823e0fcc10f81b70f5510162eb840508d5306e02287e2982b168c29949ef823e27ba609c1bb15bd30464c886bb09622dca606c1bb08dd302619b846c980f15d42934c05807600b25c7c0f10fd919b6335866d12862e3a5ffc0f50f910de63ff88fe81630ccc26340a786fe029c1bd80b106fd0d063af8b7f160e0d0442c89fb06f12b1e29188a9158d2dae2c78b6a97eb12dc5f9c13713051dae411876a97e3264425b88e30c35129625284908e2b1c541a24bed8216156a5eec98f00822f725efc93116b12f764c780f107be053a451c8b71032228a5ebc49d043d27ee4fd8cce919b1d7c5f488cc8e2730443894bcb93261dec3c083ff09c6291e56f85308f5b25c441189208a6314b450985308cc705dc523446f8cc61eb4294811b08dd2f162f3899095bf1f24237866a901b26543718bba8ebf2f740cd8bde838b300c6078ade837f03a425a8bc4808f011c10e4163932a2fb44cb880d1336236c3af8163179606fc5b8890d15b217945dc876b17ae0a2c4cb845108d906fe0df81c509852f5e3798bd697970ccc5e5898c8c271c042c086130ee52f2e25b8bca97db195c4c94be5837e07143f887ae97c71154226892297c328c46cf48698bc61daa097c99910d21f5a093c12f024d2f6e38c86cc97b30864163847c97af12d43b949cb8de61dca174c2e913960baa406c187038620325eacc17038e3062594c1cb17de30645fb8b28979f083c4e94bcd841e04ac0fb844b03e107160d581c510192c3e095820f0336114458781e49797266c19f832f11d61bcc40681c30edd27e64cb830f13f220025e2c58114892f0e583898d165a15a413b434d960e0d325e0cbf9181622f20dfc185037e20323bcc4b70ffe1de25c5c08f17152efe5748cda977726543f884e90ba52ee6391872504352ede10c8bb5811a0b821a6c34d047215a4597495b8446086a2acc3f30f621ee42ac472f91b6204445345e98e5e1ccc294422d8bd208b227ac31508b9115e09c820909ea254422b895a96df0c4c5b74bab810a2eaa57dc98f006e2bea507c2f70fc2283a57ec42b15f92bfe12b842b15fd2ec667886b319c633943c38cc30f0a2ebe0c88bad868a308461a45c799c6171c6724bab85fa20e25d1c4d1043d24665d189188097012c0654ba98976014c3b94ba7932a13a45d240ed820a03b21a2cb8106891b365c086cc86cf2e041b348e597022392150cb8105410d065c08340902f2e0440b437997020de25d2c995126615e25d1ca3b1245160e0ca8582941f283c10e4b9d8bc61aec30d4b9b91c609ac45645fd904623644554193932613a42fe4151807a064c0a84b99931a2e5e0478b3281cf238c0734b958fb225dc0bb821e80af0bac02b82e092ab0b7410c887512a92e4e3f8849f0a511e86499878d12391e7e289869f0d29052e0a587a10f3e272233dc67b13252cf64c884b70d76059a3c3cce30f0e339245ecc2317de1b3a304c8bd167a18225c8cdab1b5a15cc6c2885e942b182c50a8608971f0dec07ac0f513252716080810713890fd61fa8994933b194c4ce4835841e01be0dc806f0365154e279855287eb20d41fa4b8d8d621f225c5c20f03652e2603281b8970f020c0614b858caa195c10d4b83811e0ccc1704b8198861ac4620426f84de2ecc5de4b7f99f62dc467c4b7d932624c43e44b7b8a2e262252ac9930ca624cc27480f50d3e1f222aec9990b2e1ba42ae8a550aed2076090821e848f091c11a47d99332207452087d88a33146428d821a96f3137c2ab4b57931a0ccc01545fd932624cc354865516ad17ee2fd85fd0f912dde5d086c517a62ecc2d94b7583ee140a534c9910426083c534861a8a07140c0f44b73932209ac2ad47d59a7234ec3968d1f10b511a64718468890f1f542434593931e188c2c9860896e30b144cb483f81d620fa590c58116412dbe18b89a48b6f2b642db4b6d89ca1584297483f8baa20fa519c8b91465235e46b8c03181d2dae4cc89310aed2da60cc8aca802b004400a82dd049e0cbc1704b678a32146c14c4af5965a2c1c11c495f932e0afc56d495d8e4a1dfc46784b314891cae4c682dd066616e439543e387c6257a1c4c3e312b90d161a28388865b0cb45ea426f84de2f5a4afcaf512bd0ece57a8d8e87630ec453e83b319992c9e1d88cc895d30ec466343cd9a9a0f32319c9950ada18dc319870e91e323c44c846b18d62264a569c92f15a521ae07e886a8b6f03dc2db49df81ee277a4b7c51315d10516583829f02890b964b78992837b10ac04381bd00d20b92571c32f132d) (q (ReplayFast.packedGroup 6 0xb940dd801f086612ec10f81530b0a18e430e46e78c82263232ec991133223cc4458895083a24744c6820f132613a40b783c911e2197461f808f06661d5c06282e50a4e12ec10f89ef023a213c30e45b7825e15ec1e383cb0a06264c27486b100ee26640d782450792143c32085110b02306c2db417b93862e9a097c3bd078a15ec1e383cb0a06264c27486b1035e19b403b899916fa09145ba83c911e214c409786e716e21e4c16f8ad9189a11b42c0898d09660cfc0bd89ba8dcf01dc4c9888f133119764c6899309d230fc56f808f066615d4599412f878a0ef41e483cb078e29ec56d899b025e263410785d703c904be4cc892f103226ec373812f111622d44578033124906be1e3899309d201dc4cc83c9161e195432b898d035e190428887910b02306c2db41af8af60f1c0cd89d304260f2c281899313222c3c4c686570caa13a43588b7500ee26644978819079223c429885610ac606bc2bd8b0f131a0ef41e483c707962dd44c984e900ee266449783c514f619744cd41af8b0212dc2d5821f0dce06bc4c1833f08da270c5b881ba8af715ec03b899912e2314447988f110321e4c3c8834b1159314632989928af70f241e3857b0a2602c44c6457b92e201dc4cc881911e215ec3c98791069622b22bdc57b132516a647f81870b5109164c984e90489313e274810d92820432626c7f9061131163568c4493871fe422e41838dc2060a44fc6d3158d223e27489c2835f227c44787d7038606bc3b94c4b839608724b9c4c90ec625ca624c16d043a311e69882f71a6522b645b871d1159311601a8a6f053d310e3f883ff14c12c466988d3302da2c442b64c418dd215e261fc9990dce04ba61ec2fd043930de37085789823042c6084aa1835e1dda318c6310c72087a0b4c17302d11e5e37087969447168c55084ab1446155209bc581026d19763f88999102222dc37489c70aee25e432e89aa9867305c6104b818b4614b208bc1170242186a3afc581130501de4cb807709d2264a03bc75f078e0f2c03b86b10a05073e4f5849b0d1901de3af8b7f170201dc0cd83c7131a0f2c28181f7039e0ccc0b787f107920f1c4c682df011e03240dd8c2b85ca087c603c49b180d30a61e483c700f630a2559c333156530a63f882df0181175e4c685d700a6279c1774895912a226c48d4b7f9266264a2ebc3c70792257c54540778ebe0f2c1e380770d62140a03bc71d079201dc1e38b7108da0cfc18487f905be264c27489331702066c1e283bd11e219b40b78339132212dc4da83ff10961b042eb417b8be21db203bc75f07960f1c03b86b10a0501de4c88a3f16fe12dc38e87f1132624cc5c0819b00ee29cc274875f078a0ef41e583c711e219b43e483390412140c0fb89f308ca12840c08bcb0a1e0a6448d817b12d6150c202877097971fc44c984e908ca126c0b78a4717961b8c3bb81ab0f5d30063ba8a0c96ff264c27489331702066c3af83c5077a0f241e583c715b62dd428186b1065e19b40b7845d141a1fe40ae8b7f08c92e063af83c713a630a45c0875f07960f1c0f3899309d224cc35889d30426123403b83c5077a23c4600850f0a220a646158c010a22264c27489330fe22862615c66d0f921fc44f9833908ca12844c88181096e05ec3c88ad902be2dca614c20f13191d5e3fc85ae82f7264425b871d083a29cc48d8bf1041225ac0bd8757080a269c3fd8770983705f45d287f908ed16ae2d5884d0ba130065c0875f07960f1c0f3899309d224cc358848d11e230040b787f114561c745e58a470be21dda600c993132213a449987f1147e2862426c17310992fae16e846c826f264425b87ff026e2d225c0c75f078e274c1e581e7132624cc1e283c9077a2b6c107898d09d21ac42468b810a222fac336816f065e117450687f902ba11940dd849b043d2e063af83c713a60f2c0f3899312660f2456d820f131a13a4358848d1702264c32b8655132213a449987f1147e2b925c0c7f114562e025f5c3c7079213a4499832f08ba1fe450c4adb96e22b6a5c8c1bb0292087a0f9c823152207ca508c7f115c90366508852f0942053a03bc99703320b043af83cb078e12344e981e701b201dc0fc87f1078e0f1420c899309d224cc1e581e70d620ef41e484731322263451f846513e6286425087c9030202ac4d2832708d92e060dd8a46969f30a410f4a198caa195c57241f3970a28fc4c840218042306a0f6c1f3040a07b229fc81710b114f629e85a30a7e2d3a44bc9930a5214c424d889715be2ea40d5880c90f3045c293487390e621e44d347778ee628643bb4b7f83762c1e24d821e931312cc4c44a7d8d72269a4dfcd0904c925ce24284eb155d224e4cd8d951b362e423d6c89309d5105620a841713491d7e1de83c514aa1eb41e4875f078e144c4c682df15e225c44b9891b016302c44cb49738d1e1d7a3d6c943125e0dea3afc9930af61a7c32989710ebe1a541e483c705be2634615457b8d3e194c1de83c509d219b449987c90fe215ec0fb8c0c8af71a7c3298971077a0f14274866d126605bc3af8695132e0f2c1e387ad0d3e194c4b887f112660f2c1e389910af6066448d85bb112a266c1f5807b01811eb62bd81991236247c4118217133626442188197032a25544b7822108ae191414c475f8bc626422d7c9970666167202dc4bb00b5) (ReplayFast.packedGroup 6 0x24cc23a8be3117622c4107808f128a25240f78b330d6214ec29845e98e4213a4236817b05ba220c2f44605916e1ba42c7884482c3264c5d28ab115ca1d340b0456589d21fc40dd81908a3b13a43f88b5882e325944b5899312661fc451584e9120624440b8899117ca291c10f86b10d4e2db40f38bc50e3a05de45388b10e9a1dd43d7416182c2229a0b8c99312660594404817102ee1812266c8f11326266c49c8767178a264c4cd81f3132623c44cd89330ece1fc451584e9124a25240f389910d6214c452383390ace159401986e30a3a22c43c487af045e06ac30784cc87330cbc1cc84c692731154226893303e6246a29ec4e9116231fc29e8a1b127206ea63fc4e90a6214bc353874d134e24e42bc4c4b99021b32350cda71b5210941dd83b90d411cbe45b872e902f205c4c64bff8dee19020dbc6f30eee07040db87ae8c7b2ffc63f863c838f305c60c81c71895321e58c8ba1131a2cb42b4829e94f3305c60c8a79038e2c4263dc125025231ec5984c799806308445e8c7903211c5e36687190397305c60c81910396071c38b4c8586662002641c3b31b3d30fe61f89969903311438c42bb950e0aea63fc26b18fb1bdc56b4c7b858e093a63ccaad006921c64388a1a8237046c29440a781e6029a63bcc5b04392c265848c3098eb335c62c4c7392e223c440c871d156d31561998c5498e334c469982f315430bec4d241c383862a82072c0e501c5292e1468a4a98df0a64636c26b0ecd0e0e1c2838307522a02635cc3906cd31a64cb845518cf0ccc16e870498cb04a40928bb6941f0bf45074c6397a22f9a52bc8a514ae2282630c12501d92ede16e8bb698bf083c0f74c5d96222bda62dc08505fa0b8a128c25705ba09445db4bb58a3e2f22164c2c9176931666768c3098af24cc32b891a957309e455c4c49932e0b042e2c5c5132d0ad66988d3318920bec179818e84eb0ad413a4c5581160b820e7c7f1039d28e64538a391155314e199870498a300d45fc425d8b720b8412d825c989b1aec5a84c45806a1b3a620cd311a6605b45074c3f86661c12557caaf18531b0c60fc76309d521663f785c710b1306e6628cd6941f1f9c5074617932209ac30b4bff8e4e26442c085a716e52e4e6768c311a252d664978c4096432f1c5e4818d044e18c2408cd1f1a322042589cc3506892c3e01a8bf918152a06175805715012b1e0478834902334a449d886d129e2d544b08a311b3e36bc3658ac6849f093c11a47d590222ada2d6cba1131e34e43ea816d188e21640c687ef0b5a1b32585c08b018929ee12d82e0839f0ffc0e7475b89361d6a23bc477132d27ce374892f1529276e68a8d271a121f524e1c519043612cc1364825904a2a422e4c5c90809205e04780c482970c6445b894113521cdc2708bb9029515de10d84f389e6232a2a9c9990dd222dc4a085768573205c1a08859057232ea09bc98d132204dc25b87ff0aa526764118971129a2c4a446c7ef10b11be636e86f890af06ac0c285088eaf264c273814904bd13d63e88a0c878f0c9c27a427d92662d6212cc581183d053660b81cb183101de0a68077131e0f241e38993032624cc12c8af112e2145c289865315b22634058891a84b3264c499807709d20f241e583c71322096403b898f132613a40c9814d07920f1c320899704fa0efc4f94259931a0b7c3ab86ef131e173c4c986a907920f1c05881bb0cda09640d746ef8336083c0f241218242149a336c9930d522204290c2e5043d09f61e383c9029a265c1df8077131e22fc290827c8af713a449981ba8a6725c44ce44d78e4e2e120a6c7f102990f16379876e877f31344fe89c284cb09941df8d1f0e5a21721dec9451245053603b898f029a1aa44c9414d932e01dc4c78b0f0d8e0f141de899309d216143368991126622040c985cf07920f1c0a68b0f132201dc4c781930b9e0f1c47886ef0af61bbc1e583c7078a0f241de8a7b1336208c4c88b0f132624cc2748077131e173c47884d713b6222c0d7849f182614ca2bdc57b10ae1bbc26b485790ae221444585cf11e218e242bc4b7131e264c49984e91102064c0d78b0b04362f2c24f86111576215a0a6c98d06660b7c058814d104622144cd81af070a0e0c2bd82990c8a02442b887a88ddf01dc4c7819313221e4c56c86ef0b31135e03b898f161e264c49984e9110226442e7888d0dde06bc26b865c961f264c03b898f1322064c2bd8b85078e22fc585c4e9131e127c5c9827d957609f24aac20f03c91e5650b86988ddf01dc4c7819317711b9e24c85630cdd19ce3778672829b24cc274891b083a222c0a68b908cbb06ec10f46398e3a2c2a267c98f093e22fc26745d7931e173c45c85928b6f0b6c4c8821f09561e522c2c38106fe250c5ff457b81b62c820a6c98f0932053429941af931e189c24c85b480ef01dc4cb412f976631144c8411b823614b203bc07713320f241e583c70af6140c35881af048a04bc2c2879105be1b9a2c2c57b078e0f2c281899309d21ac403b8999035e2df407a892f02de0ef41e2866d048a1b1c5ba8819079223c42db898d08e6161c107891d11e610740f28431041225ac2eb8197132219744cd858500ee2664497857b078e0f2c28186b1035e16dc4c68473041e07942eb899309d2264444a816f185116164a8808f06661d5c4aa8957018a))) (q (q (ReplayFast.packedGroup 6 0x15ac4c68091169507b60918303050609fc5db822304b629ac0f6874f174d048e22a8b530e3a1fc42748933141a2e9c0dd86dd0e9e1d040f684750446195c10c8a730246081c25d87730ee2096c19582150c8625644a842a596a6206455b8c5717710a8e2158257176e00ec09182a5054512b612d832a891b08645458aee880b2ae44cb43dd92ca22ec35787f6871f09fc091420b8b46190429741ed84d6160425f4097812a264c4c788f1012e365c4cb81ed06a2223c4cc41ed8416095c0f6420b931e11340cc8bcf131a0b043f8899309d21c744998991176628fc25b89d30426082c3f88705136a1d042bc420b8416096c2208a6b0eee2e140148ba70e7a1cfc32c8023169609aa105cc03199e2e84138826f119a2fa45f78bfb11ae30b41508af516ee2f9c5fb871318720d9c1d8871111ea32ec5748cdb19e230bc48085b3131a12dc51f8d450ad21fc44c984e90e3a113420f8933165a0b0468f8db707ba223c6c28d09141a28640dd8d17005234a458c8c8712761b244a78c79186a0d146618cd719da30c44368b55071e03f407d85630f02126c0e789b50ee2134410588b105d620142d843dd9326223c4cc4111932212dc3bb811114c50e3e3f884e9126612e44b08d09111e06ec6898d850322349c51885ad1b3e08ac6d78d890d96366c2648dab090a2aba1c5c4ab0aa90e0601a80051652063206fcb4301be2d021bec819156d0d2626486c3090a1d8c1d684eb051107ce4cc8d850972204204bc0951326263c478838b070e0e3c0cc89970582113441181ed0e3a025c24689d3178a084c1be8766812f209438e841f05822e0c4c6882313261fc404b8bc50c7e1d9c55f8ae7132224444b5896506fe12dc5d380f50e7a0fc420186410ff614f204bc41f089a0b044c98b83131a07cc38e89331322140c23c86b1012e2f2a0f6c41f05822e0c4c6844d126607f41f283f7065e297c4c882c905c20244226819909d21fc44478a3f141a266450c82f30722105457281ed044a0d221bec91100510d265468c7a85af26641c089d106f9035e0c7821c812b02544b8899b012a035c4c842b789ce1f9c50642a794f6298a0ffca8d1891035e411886881ab0f7420b831d03fe117a053c99901aa035c05383ec82e3049409482dd065e1714153828718c9044639e87431529025e2878170812b266c4118993131e265c4cd88f1056e02540cd89d304262f3c4c6865702e10256478898f1326266c4cb8111056e13a40fb8503178a0494094876713220b7438e88a7117622c416b893312d624744a2843102ee26d42368801016a28343fe8b31012e02540148b8305d226343ee8a7c85af07dc2818991178a049409482dd0e3a1cbc4cc88f116d206644c689d3042600a45a2822302e3264451f8170856f11542268c57081e2ee44c88a91165506de4a18c12822304444cd88f1056e1a4c28b86910a2a06da15bc99b1046264c08887f10d3e13a429488f10e3a28e43a68ba6836f00fc3b3416192e209f2088c99b104605844c984e90fe2265c4c788f1022205845d0827104de23345f48bef17f6235c58c834d16ee2f9c5fb871311ca30b461c83670762264c27487f1132e36544cd8d1f11e236dc49c85110a1e0adc0cd89330332279c0cb81951bc2247448d8c03128a25244b28c0b0e3a06dc4c984e90fe20cbc546846d03760b74441846502de0b9458341b7999e1c4441281b711ea190416b899309da264216bc1770eee211c6d486051b0a05ec25684030a8605c215bc50f0a2223c44c78993133624e44e9821302e104464c68333056e13a43f884550c1e1d9c088893314310ade15b819b126606644f38195011e24744d78b3308621e2416e81bb110605bc61542b7979e26320bdcd450322308461a8345164e336c6788c2f120215b4495894f12c2282c6d78d9f14622d5469e8d09152d05de4c98405139a19aa0b8c991104a12dc30b41619336208c4c984e90fe2265c478853b185a264c27487f1132e36544cd88f1180605c40cd819913ce065c0ca8de11266246c38e817716da184424a816082ef264c4998bef16320d345bb8be717ee302c49c87f1145635145d0827104de23345f48bfb11ae1c4c4728c3906ce0ec42748d1f1b6e109428e8d8502ee264c49984e90fe20cbc546846d03760b744418a4682ef333c5e58711036e23d40c88c21186a0d145938cdb19e230bc480834919ae330c6628cbb0d9a1c643678c87110631a20b8c993133607cc478898f132e264c4cd8939180613340b88de112d625944998c2d17de2c641a68b7717ce2fdc6058bcf190e22f461a83450d9e2cb427487f11a3e1c740bd89ab16da1ac435381e7178a05da0bdc991131e274c5d982131326266c49985690fe228ac61684e917de23c428e8d850bd2266c212899112662e84138826f17d22fec58c834d16ee2f9c5fb871318720d9c5938d45119a235c47283b11b2a36dc19785650e321b3466286b319ba30bc474890105ae30c438882ad19da05ec15b86e3150e087a2f4cbcb036e12dc358821f03ce2f140b3453b931a0ccc29d819b0c1e24cc107808f033206544d7891d0bd210c43c482dd0376009c44188970f02291a29dc98d1326266c4c788f10a762f3a3c4c333170611b404a80271515183e22a844d1266246a29dc98d066613a422a844d0ece315c2078bc51772) (ReplayFast.packedGroup 6 0x263c47889910bc61c7445288c10a9e2bfc5c1808f04b6093441c813307da0adc10980c70976298a0b8c743153d054e0aa89b902a504463fd87e5134d035610b898f132e02ac0f68999042a0354160871d012a024c0db899311e2264435d811109ce138451089710cb21d9c5b3829903ee12c413684a50332059c3a9874d0e8e087c20c850910ae05c43bb411193221aec4c7899901aa0b0438e81b7083e264c478893312e219643b388bb120a07dc0cc8419141a05c459e8833022105c60cc82c1083e297c179873b040a05c40f84111932212dc5f888b1022216c412d880f05d60cfc4c1847f0d010a8e197856a84ab2ddc5f342178126178c4c84215889a265a0f9ccef186107b6639809283b323c460881a6836f23c44188351133222dc38e8a388157024c4c984e90d3e1fc40f689930126194c0ec89970582264c04a809318e6266405587f10d3e13a44c781b70582107c3f8899309d22e0c1c2871d05ae16144a188c102de0b940e741b7931a144c4e38531089a06dc0fe41ed82c224cc3298af10f92303433541d99326024c32980950126265c6398993133202ac4c783df0582107c3f8869f09d216141c28b83131a144c4e38531036e29541bd417b84b62eda0a2c2c1089a30fa091c29902c102ae418835102c1025e4c781f7024a2f72049c9910126264c04b893307ba1fc42748095085637845d0827104de23345f48bef17f6235c61682a11a3e263c4788db7132e02ac0cd8197032a29cc0ec8bc502522cc45d982dd0002094c5c1898d165a05145f38bf70e2630e41b383b102460cfc1978ccf18061c7438884b7181626d425f88ff11ea1e043bd873d116e21443d789991b0a365c10384b902f605dc10b8166824710ac16e8b83131a28fc49983dd0fe213a457582e901222d2c2768c6f12d61c7425f88b1096e28345d381bb056e16c43a6873d024507660558195032e279c4c98095132e024c3f884e9085624cc4c78b7503b228fc4c98093131e2dd449987f109d2140c3588465093602920ecc98d011e0ccc28180c915d61ac41108c070149048e2d18ba28157264c4cb80930fe2263c47880ab178a048c38e89b5097e1cf45d34123931e025404b8093015604944c9899702520b745e28bcf131a10ac6168bef11e2274c1098123024a04a4215825704a2319444783531331048e667871d096e29a425f870502ce22c445b8cbb0246351449983dd09d22834151896b0b61048e175883904a6023459840ab979e2dd428186b1132624cc27487f1131a28fc232849b014b264c0dd8a1902de1482049c991019e264c04b893307ba13a404a842b11e207640cd89e7032e06540e881dd14e6265c21f8a831332024c0ec819b012e264c499899715062664307883103ba06540cb8095085637846168bef131e23c460181ed0e3a12dc6a280a5067e27f418181f304aa048c65d40a59326025404b81d9032e06540ee89330336265c541899903da12dc38e84e90c1e28fc14c845516a620b432085570122184453988f1014a0c14437877711fe1dec1ff86010a96059430c40a5932613a404b81d9033624cc4cb860f147e0a6422a8b53105a19042ab8091012a10ac0cb819515d600440ee8a83133207b425b871d199e184441187f11bc230b45f7898f11e2048c65d80a504b61ddc47f877b07fe18042a581650c3102963888ba104e209bc4668be917f6235c15088e711ea35142158933131e0b8c6848a0d03760bdc2668b2117ce2f445de8bb28127263404783330e3a26bc0648aeb09760ac400f81570156024c5068207014a0b8c12d8773088208540bb40a5814a2a820f6c455151a0caa0ecc99309d2025421580971266263c478899708aa2d4c15281ed178a049409481d90ece0b74418871d15da153c156882d1062049409482dd147e190414c8b850aae088c048847516610ab64c6808f066628345d5872a83db264c04a80971a8a23c44cb8455054a26646f08ba104e209bc4668be917de2fec46b8c2d0542263c07681ed1976239c38882ad199e23d41c68993012a025c4cb845511e20a944cc898f01da0ab466781ed197635144998de1185a2fbc60181f305450e364c68b2f011e083c11c8b7717ce0e3468484cc88eb2bac1298303046909462158257065e11d412841f3974209c41378be917f6303c38888cd11ae0a844738ccf11ea1c7422a8db7067e0ccc4da88ff15ea1e043bd8b7703222f9c6128bf71872302c1b38c2115d230d466d83451762330c6178cd7120233b461881f31b2e208c4288be2854724cc51f8711174209c413788cd17d22fec46b82a111ce23d45a987f109d210ac6f0898f1a1228340dd8ae50546315c04888230a822c842668be717a22ef45d944cd9b2e300c4cc84b91b0a347c6db8bf7038a302c61c836715d2336c5d88c2f1202345c694893b129e07cc2918c31146233b45aa8cd71a7a330c1a28c3514f23082151c7f109d224cc15142ad855e0ab4158832b153a26ba23ac287176d0cae1978257085611d40248221065e095c5a987f109d210ac4998a0d15ca286462b8b4b1062208c0488b3506560b8a23ac25106a62eda195c54118790a8e5728a19169507b64c7809511e2264c04b899708aa0a944cc80ed16a61fc4215868707be07b43f884e9085624cc12b832f04f20a8c5db8a0d060208846028a1915ca)) (q (ReplayFast.packedGroup 6 0xafc12748078a0224aa3f7c4e70ce11f763a585b48fa324cc06047398dd224bc39c89c9092e207c592458d8fe227022aec941133223242ae443b8ca624cc3b14321933223242c688210875090e3298b5c81471fc4051823f04860c823d5c4b91b55136e4cd8d970972136a2bbc231134d0dd61ba839e86470fa42bb424384860c8a147c6c518c60a3c266478b931a03445c3478996e217123c3c82915211d8e48f8a5b12351d6661083668c0320c4450456395d21802295c49b0ac614aa318c5170c611d5e18a832713f11d56489890f11411d4e5278bba88bf33c428e41f983f2117a1bec71d06f906060ab818117191cfe35884e90f911cee22889968e731ba43ac424f850e093a359ca87155a1aca0d1c1a313a51cbe667871111191cae18a8a088e3303ec2b644898fe21254244463787e618dc37f4709915612fc2f282988dfb0ccc4fc43ad8fe22e9a144c3ad051104c64c889e5095e04c2326c64d1325193e1ff864e876f0b041db46f988fa21d2283c7ff0a0d1bbe37d87ff15ad1b4660181648d9b12d45bd46b784b61bec5c146b387fe2d3a357c25b0f6e0baa1dbc333076d13d627384f48d2317b40a38a0c8d032a544e48508837b03f40de466d963a21d206bc2f701ad0f3669c83cc8cc30a941e6465982562dd20cfcb2719b501e60cf80788c9f12bc3b9464d89d21a7c0b7464b88d6122a321c7d113c118be1ff86f1095e2912316c6ed149104c6098861c876f108c58d436b86d60eda164c4230591137e26f857887030e04619438b8c5a18bc4d34117931a264408b838a8c631fc424a8b148c3f264c327869f189d060e40d81828c0b08e42d9460199b60bce67884ea83e731640f987870fde06445ed40d785fa0bcc06b45e9997615522d8c7e116410286050824905c516b612d8a628ae31bd415545659a5634f22aac6d10e2231621c0cc0318f20e0445e43f5820603ec1fa454b976a2f1a29ecbc70c622f22263c997065e131a1ccc99713d20e6229dc71f0a222622291c99708a22aea1d8c8e507610a8615083b08a43239447344858542239a1d6c48507590dae242836a8a3b30bc48044ed985e3462275cc2f1a2d0cb61968be884df09bc5f4436798760d9a266cbd317cd129e0dd866c894b1eac4ca446f8cc211ba248ca8b17b111d6629899683ff07fc4cb4463947628621f3c75713290f1e5c284ec818f031c4cb42b7856e26521d7cc85132d0e365ac8994870b2c2c4c64383878e265a1a4c6530ddd0d164f9899483071e2c0c1432b83322f320dfc0db037d0c6e08489c486172e744c8430381b620fa16bc10310d50b5607589de84031ac41004145828a265a156c88f13290aae3c88a6a855303d418d42a593b62652066c129180902ae05586cc807f00fc06640d3931a034c58b4259894e124210bc527138a1ada10ac8731b510436086899283db2be436641e3932e0b0464241db98421c520eccc03178106f64c68101144506de3f589a682cb0ebc1a241518332083c384414f8df60962078c7550e7212fa06ac5a7100d033e15482ab018903365dc86f9043500d601a86c8818f09e418540b7841e06644e940ab97de2be2049c44d0125029e36586c312e502563658348812706645e7404582f2269a01ec8f1012a024c05580c7132605846398999132e01144fe82c3057e00f44c689910bc620c44b8898f014e093416a871d114a23042a783ed041e0322053c997008a0afc4c782c3166202ac0fb88f1012a024c063899302c231cc4cc89fd007a26344c885e3104620c432989331556029c0478b330f8a0b8c4d780d101a62a2c15b84bb0afe00dc16781570216147c30e40a7931a27f432989331556076c0f086fd011e2ccc07f82e307da0bdc021c4e9141900f64c885e3104620c44c9865312662aac4b8898f0d7607dc598804309c2232c5068091007a096c12b8151085100f62a082e305fa00f42bf821d01fe0b3a01ec991131e000c01e857102ae059430f404396ce178c4178971131e2ee414c88a5044212c44608219134203c4021814e808b025404980c718e626644c981610ca624cc4188aab12e202ac4cb898f11e226442f1871d114a23042a780a704b60e14126825304ae0dfc0a880f1131a0ccc1f6820f0089029e04a8093018e31cc4c988f11322178c4b880a70e3a22944cc865312662aac4cb80b71706263205bc71d1322178c4c98161104620c43298933155623c45b386bb016e264c4b889910ca605845b384630d2e20b441786bb1162178c499882310622aac478832f00ae0b8404888cb053212c40ec8b9d02ce15fc325864d07ce170205bc151167a12dc2ad810b059e02dc19f833317e502de175880107061fcc15b800314ce087a053c0931322178c063899302c2025463989991062194c4998aab12e202ac4cb898f11e2033c066825b070a0934129825705ae02dc38e88a51182153c1bf80f102a2263419980a703b60112066c0931326025432989331556265c06a8b83131901164c68b030266033410e808b008a08620a8c71d1322178c5b38777167a12dc3a383ff130a268206ac0931322178c04a80c718e626644c98161104620c43298933155625c4055898f11e21aec0f181db03c206f438e88a5118212dc5f8855b02a229c2063c09312e2264c499899701aa263419980ab03da025416081b7083e) (ReplayFast.packedGroup 6 0xf6455f445386d6114c1444aaf931a0ccc064467b821219ea555c78d04850a5e4c788b9052d2a863f88a5e953b265454e8076953f27843834a9d8dd615e254cc333057e11b254bc99516fe1ea204fc09f007a2652544c12b0a052a064c88bb30f4a2a220bac1c518d505ae0ba816b0c3926ce0dd81490e95153e626899085671fe44fb41b993320d3c2a7412f825e1b3a02ac08700aa06e2025c04b05650e7e540839e8ca32dac4cc43a7932619444d9424b9336092c1d3839a91db300c60548e991d223b44fd8cda88cf119c4c647798df61de22d9c34d0b652a5638e862e95271c74378438187022c4a548c38b045d0bae4cb88750e19026e04d809f05d52a265de8c628faf1f5c4cc44d585821ada0acc13902b2135253fc28b14fb25c453dc82310d129e64a6878d124929c6095834913252696102821113491bf637e899694d7114416f472b863a1caa477c4b7100a23bc22042f585ea22aa533c98d06662e5a52fc49f16c1295660180aa94a7303c612463b8d721b044d34069999e1c4463a405580aa01a41734635978e2f2431a863b134d293e47188149493168c51749218862108c4904a2f8d3e1e623edcbb9101d1f5e3eb8a2f0fb51b465f786d0925324a44a38a72937b178c46d88a08dab100410d86f70daa1cf43bb481596a226423ccc4e30a611c5646485971599076640a821e82cb1e644de414d87ae01dc1ea4019853e2fbc367834d003207644c9871502ca05340c8800500e9291e24a8b5e9477086c56185e094732f245e38c171832053433f851e946726345b8898494472a4c4cd4a218dd6093a0f9ccd718b207cc67249fd829a27f250ec42b15d50f864cd83e107460e6a2f6c33f13f1174e2f681470ba51f7e54a85090fbe087a1fdc41f07f528664cd834f07960e6a2c6c71d0b1927fe4ff87910f26206438e8a33121a1b1a4ffc9ff131a1b1c3c88793170a19541108646941726dc35484e9144a0fa24ffc73b132e2dc41998c3f08da1c842c649d5931e127c4ea49fd8322000c5ea821c8c4f2644255862707dd27ce4c78bd70c0d27a63c6899493c7173c4c849e182522dd24ecc81913b1181e4c785cf0e96181a4efc993126613a4335493d841e205a0d0c1a1171d1fde27187f6918f0a4c01047f79326099c2e4893d118e1fda4edc98d01162d5a4ecc93109e5273e4cb828b098d1e063c08a888873266c1a78438934726642cb88b912ed26764cd842106a22cd23c2c99111b60b6a254c4a904d90ac641188d911410abe41188d9158907ce62c81f30f0a338a062c2b1055e03120c1c727030525d62158bb692a3264425b88eb08151d864ba8760925b096c37d82e889df2b6413e44d989b213bc2ab48659336095c432489784ae274223ac99705ba11d2439c21b0962268a437c4bb096e27fc06247dd8d621a7c0f3432d865a2f1c137827117422e7c4f18bc8828304b40a0442d933610b44a8468186321a0239cc7391331052e0a589948e631cc437187330fb918b6074862c82cb0af40b248258696225a15ec2bd10dd1b0e15e86c2902b273c4c7464f81fa193a0a7c6531049036e06d814e80e32534038418d902a06323abc28b10e51b363ab89968bc3178436644f589ea26521d6c3ad13290fd608383f48f0f1e344ce44f39242294c48d43dd8f221e1a186c92d07b90a3e3c784f284ab1fe41864019851e095200bc019002e01d200ec01d003601d24e8c42b05c52726085861c938b1d2465d40d98a5a1ac406c493b8b1624ea4e1c24d01fe0fb24e0c287051a2a2c1438a8d166203b24dcc8bf0b9e12fa407c819101d26ae4c6808f16ad268640c8bde92f32664409893112f11e563ca85b69313264c2cb8b850d522df2351c6b10d4607aa44fc8e30c7120964b8896e8f8736ac6f0889e8be7263423d84f10be50e6e4cd839f13b20e6a32cc4510cb11d7635e87c289a7287441240e589a6266a071ca8b0f89038607180e501c215fa0c2c185030e1d724c2c99708a22612408c34f08a20a2c4084985851602723adc8e3184d1b961ff871d0eb61b924baca130eb925ce10789599516079241ac4b511c611020a7c8d9029d07060d581c10edd209e2ec8a98813b30244cb402b931a0ccc160820f17060edc047802b013a20d410e480f916e16f2269c82711b6134a3bcc8eb0ef10b461688d308f5711244cb42479336203c10e4237846e091a361c86f1625025660f809510c21eac361493b8d3a241249ccd3b045524165868992920312ec3b642fb964202aa06bc2fb01ad224e35a86bd0dfd18b62d3862c812b36546c58d9b112636c404a4663935a198c10f48e78d6207dc29448e580ce014417348cd821606ca45ec4e90fe21eba455c42b05d9229e16e8afc912f16044e1488f84ae015a439c721114521be1a688c3177a318c0ec425384a62bf2435c98f0b9607d2422c6510aad04ee1398a0c826b04d409d8a0c8d031fcc340483f8b9219aa414c24515b107b660181ec842b08546d3472f8dd614220a9c153131d14de3f8853689cb32ec39741b589ca0fa20c6c6f712e901d60c6898f0f4a2642038c431011e16e2023c15700e2011a036c06d00ea06d2412c993126219a2383c20f1516274a2bbc7070aed20861ed8a7e90230f6453f455d8aba2662407c57f04960e7a1f4c7f1093e149a01fc3e9007d13e638e84f8849f))))) (q (q (q (ReplayFast.packedGroup 6 0x236c24b821b05ce0a2c197845107ae11b4162845d0ff223043918a5885cf173c2db421988b2197c44a88dd0c0d07ee0fd8995132624cc4c880fb07ce052405286530ba2088425885cd03ca03d410c821317da1fb20fdc45105160cbc236898b1322050c02588db132a0b1422e87f907b2263c4c989330376173c2db41e78d621a740f3414384261aec0f2404d88460b04173404b9336095c1f58445069e18dc0a1857f0096265c228842b14da042c4c881fb11c601fc2a78213009a0f0c1b9824f0d9e2562026c99b07d60d3c222899708a20f542228997065e262c228846c8097263419e804d011e012a367c13f00911116145899686e315ac09d4143933626444cb81fb065e021c1f5834f10ca050c4c689af130a014c16e41fb8b9e20444c74143933610ac4c884b7132a0d3c536810b03f61aec2ad8891132e0cbc14589951336095c1a7863707d611440a18adb02c2264a0fdc997065e0a2c4cd83eb04ae0d3c20d83e108562044228898f1326282c1c1870d03f6262c281414388a2021c4cd834f08560b040fe88ab06e2050c03183d50ffa2b8219dcc5114de14ca0fdc1fb14ea269419d84448d93112c1ab83d4899b0a644bf434d869a13345d985b28d8b2fbc2ee8c03188919ee4c68b2d0ad21ab2336c08d151918de4cd83eb07350e2e3e7838b0c6d193e3ba874a8c8f16740e246398d522752165c2cb15c211ca316ca11132908e611c84cd1766181230fc07d177a13345408ba10c090dfe4ca86e912821d4c156417591a605d20c4c59b0b3a235c0e2818882e705cc1bf426380fa098a275ccf309d513b667984ec8a3b33cc28e461799e213b2306cb2711d117ae5938cdc8bc32ba4474436798460d9a2eecc2316250cb61968bfa8bab0cb45fe400b865a002a137c26f17f516761378bfc8b3709bc005429f853e1b2229ac29f0d9d14ce14f8bf8869b0d343624517869a230a11cc2390d8903a64c880e901f203bc46d86168543040c15042bd857a1b42262c731131d07f622681fc89672cc455b44578fbe2652206c51910e5022e045899680bf108c02f4409811e24fa1feca99132d0d7e2288a7083430d7c0d043c1927a26321c2c0fb0c9d0d2e2188456850b0a1409f802081b703a406d418d8e360632181c71f0bc10b1e07e867a856b24cc06042a18e961644306426195b2183a12ec455132d09064b889a082eb235c0ba423f96e205844ca42338e3a25fa0d1c1f71511062e5b38532831331ac150417582ea0a8205cc8e30c7d022e140859c80e71ca4039407f949e264203ec239118501ce259830280df0ad40c4818b18e1017e21883c080b3265c1a5898d0a2e29ac11985170a6a0f644c8834b14661eac262878d132e263419987930f222dc414082910526068c02c89970696131428b878d16e201ba02cca3b07fa089410c89db070a022c02d80c900ba017c120807f04c201cc02c807c80e719b405c807301160b1c58e840d0b7101ce206840900ce08fc039825c8a6b14d44cc406f931a0ccc211808f033a01bc09945359322244c48787930f22238c13588ac87fb14d40d1c1a307fa21d229ac61f1475145e489890f0f261e444c8871d01cd13161a5820f13190d2e4878917098a1e443c9834b13221aec3cf899289fb26442ee89910d76254226ac6b113bd131626289970466245c52887930f2213544c8812b089a11e44c9826b11c620540af873f0a0513564c88913121e1e4c3c8871d01cd132646c87d4898b2b6451f8990884f264c27489048467263c0c987930b021e444c785d515b2244c48b890f14a2264c11987930f222b64110898f028a191c4c64233892e22fc31c823313d6237c2e4825f0f361e742f543fb8b92097a1d5cccf19ae2c220fec2c103f90e4e50a898e86ff0fa427e881c822b045443c412787b2049c1ea4095946236246d0896301290bb64cb83190502117200dc01b0a262632065c73d0ba502564cc8d851b1219e436584c9012a0a2205cc08b163a103417340a38aea15bc2af401b932a264447585170f56023c211801b132e02c4160833309aa0a04148819d13f20f744c9865312661f4c1118b1d0dda09cc17680a313220f7437688eb02160e4c29a40a38b362bcc41584c5084e18b42d3840b12a2218c4cc898f01ea202c25d83ab06ae0fec1ec824d019602e41bf80a901451f4e28b89970f5602c40ce842309aa2644475801b10ea1f4c211810517151f4e3e9810b1046202a3e9c423171514d629a854f132218c425a80a91026156a176c333132a3154176878d0fa62832409c213155d145e4c88971104621a2157c3dd0435006e157801b129a144c4c689970862145c3d580b1033a00aa28bc90314b61c744de8990855f2534289898d132e0ccc160871d011e10c42dc83b7144e145c28a8909120623dc4ca83dd0fe22bcc15782250f5602c40ce866d04e6018c10e800301491e2e02a821c8b6b2634047820f158e04ca213c93b13250da6213836886f72634107878a86eb16d407a88c106f50b5e16083fa846b2664498881312f2087c52082d682870dd411a406180c2050a562c98d011e0cf40618067112d2ae63d58361082525ee4ca878d11a912a61ff840311d612bc4bd448f850211241ea43a9867e0c3a167c48f095103fe4cd80ff07520b3a55bca8b01da086250fca1f0a5d05564c781551182) (q (ReplayFast.packedGroup 6 0xa7c5d645c782da171a460cdb70d95206e4cc881b153522a638e8aa486230c6413f83108c2f1c4430b489f8e22117a434c9471555218e49a856510830e2443446f98f96218a0cec19d0df120ee4b388408fef36241d987f70cf21f2c41d481d97c22072448c38f06d5223e4b388130972365243ccaf70d96362433c48739b121fda436cccf0e2223d2435c7ed1a4e253c3f1886992c22d543e58be110c70a2440ecdaf1039217e4a78b5512c22f84420c7cb1b5e20ee1b5881d8d960e3a40bc85f1b590ece1d98962902b0ecc6d048139462258a3fbca311b411fbe6958d3e8fdb34a449b47e39a5234fa2cdc59b11ad002e00588d68f9737844b447ad9bc222a21c7cde10f590036006838e87171f2c1c542e594260b92150c10905411f7e22589ce8ddb1bb44cb471b8e362652214c3d908511f662e7889e883b10744ca436d8a660db22fac5f513190a7e299829e834304940d044eb89d61762299c34d0a651f5646c8abe8fa71c7410f83ff13d9098e1318c6280d332ec03446f18f021bc23e8c7ff08811f3e05480c88cd3163c334473f89361cfa3d7c99705220ff23cfca1b143d038e4cb833308a211b437e8291015a038a042c98d010a0374064479d8016235c5f7832c8ac732ec66787110ac501a666180688da312dc4c845138a26040c368479b9a3e21b40fd8d2889db347c49b8d291a121ab20fdc61703f613b23cacb430aea2d020f9cc03199e347c24e8c45198607cc66b84ed1a5221b23c7c5e311c6295a260c5e309811d4e1638bd518b91cc61ff89cb043d1bb619988008bb3333c0cf86ec8b3f0b04162843a86871764578873085530824154842d0686167a39fc575143d1cc641782990b022c7a38fccc519ae2c2229fc7110a7d0b1e60c82c7182d0fce4ca83f30e351bb638882f2854b194c376422b854a08aa38dc4e10f1e2832331c7d912ee198a386c94d0f411b16499878d0f5d00d601a86c48ddb25c44ec46d1820e292224ecc0309391b3e62883668ce7316427645cd932a1e342e643679806302c339836689d7067c27546ad99860bba24ecc5109390bbe2f582ee834b0694003469d95b210ea349c997089202c2339cbef1889197e2b78a2e846b03f408181090469196606f81ca829326540a487ee8c6f20c45e283d1114110a646084288c4f23041ec85bc86772ecc4c883070d5a0cea30fc5bf00b224922facbb313222cb458c85690d5a10022f7c711111913ae1798ac909d5127660586c4818712745264083931a020c06145d1931a0ccc40b45cd8fa226520ecc98f154207622dbc98f117e06ba2bdc9970892273a061cb89018507f607584a113360d840fe450b9566263207bc98f0d3a21aa075c0eb01ee03e44a1850b0c59137e4c98653084d01560cc898d0056083c199805489430f744ca448f8ff215e222dc993139a1fda22cc535188a2cec2a544458cd61f244dd8530883b1fc41c64401931a2cb441d833a87af0f6c24742a59a3e0a921e1c41f111d0d6e22f81fb0a390d661a68a8117410c1e5d9861e85df0bcc27581fb93f6335a069c98d066e034a05dc0bb132d07964c6805305dd02ee4c98451051607944ca83bf15b6012c05d898f104604ac0fd832f0ca624cc46a830708a2012c41181e5132a0a2c56d82c102c10c1e183891b00ee1b220f2c4510176263c095828b0cb207944aa898d0a061ac44c9899515b60efc274846505cb264c4ca84e91266126c24a80a485a712543164219932a1e4c26f41e583ca26340cd80bb131e1964228812b0a061ac44c98451051626544ef893309d22b6c1df816f08ca126c5c841e5932602ec4c786590256114414585030d62079410c80530fc61284580846509d226520f2c28b12be25ca05dc1fb08a202ec0f2899505160f5403b8adb077e23544c941e593161144197828b08d902ee14580bb08a22b6c1ab8831132605844ca40bb86b20f0c3fe8ae108a20a2c025899506b61e8c1eb899111b61fe456d81e504260b4c05d857b13250b4e4c885cf05b502ee28180bb0d62012c4ca82d31322173c31342d3843e0b4c25087e30976264c4998149164617d42f783ee83cb26544c984e908a20d641e187fd15c207940cd899505162b6c4c9893307ae1fe428186b105ca0d6c0dd816f043e1ac405d83eb893211921ebc451051611da1e1c28b08a211dc05a835b0ff209cc22d849f08c90dce4c5846c86b70d6c228832f0516086416e846c85cf087c3a58499023e15d42684219865e26340478053135d07ee228832f051607ec4c5846c83f707ec025898d065e023c4d7805314ce0f644c7828b08a2265456d899312660d24228832f05161174263846d12be1d8c16e897310821a4c05689b683f70a2c1978451132a11b44c582c5098e11743fc895f07b2263c460804b1322236c0fd819b1516264c110893307ce08641ec898f132a012c4c884111266236c16288c109c2100410d841d05ce225433942e7931e26443ca89f2843306ec10c85030d6205bc4f9421993221aec2e585b683f71144197828b08da262c025899111b60b0c162845d0ff2257c1ec898f140e264c0f381fb07b22644145832f08a226544c9893307ae11b44c582c508ba1fe426388c109ce138410c899305160cbc228899508da012c16284c712e210ea10cc1e5042608641ec898f0096264420889951266) (ReplayFast.packedGroup 6 0x250c51f84e90fe201643ee80a4810b00ac6678711185a32ec58c8517012626342b48b2d1322028c54382630b3a166c24288f5012a266c08180fd084a0b1c2838d95089a36dc21a8085174236145d985f506da1b0c3898d450eb2330c0348bbf06b61e6c276838916aa25845f08daf014e36ac6cd8d890456295427240a3805602544cd8993132203ac250812b012626342838423058212dc4758995083a13a43f880591266266454e83d90d921c741488293061a28fc4118b85124a25244a2817713e21dcc12d892d176e0adc11280a3039d03ae4cd8093131a0b04475844d0ed617f4186871d147e208c2f385df0fba03ac27185610a62143c32086d50dee245c48488fd02fe23bc41f861281d71c7425b88eb09521cc412a8a6517fe14aa051c99509d21fc402c893307ba06ec2bc874d041502564c8844d1326028c4c9802b1322024c4c680eb03e60252051c98f0d52265427487f100b224cc50583e9141a15e44c6847302b604b40fa84c50146299a0f9c4cb0e3a28fc1bc86f5078d025604a8093131a18844c940958e3a347c0158ccf0e2230b465d8b190a2e024c4c68569165a26440758a8704c616742cd848511ea0b1c4c98db7086a203c5d089991b0a300c3238277097231ac24e89951a122fbc5d98bbf00d21764280834103e61fb46a2866104560e24132809488172664269866281d71c744c88093131a11344c98621101e238c51f899905ae03ac4ca894318de2e1427487f100b2184428789c70cb903ee07d840a8f3326343ff84b70eb601ec205c1070815116e271898d04ce212c33e880508b51886095844d132a13a43f880590fba13222ccc5990435187e4ca87f10b9914a64ca84e90fe201641728528899f1ac4264c2e508c911163bd83ff0b461e6220ec99509d210721c6c7950d85021638e84c8805700ac4c9899512660164318869f0fe213a41d686dd1322178c26f80a505ca046c293868b15e6057c310402b932e0e344c789951326282c4c6844d08e604b401586a90fe222fc2678991035e1732015c99713260e344ca898f1416263410784e90d520fa419e8085084600aa1c6c997071a26544c98093131a24cc02c84e9075a283436e89330f76264451f86f1170a187a1c6c997132626541c68999126601643f884e9088a0f64095828b14291116049898d132a264c5058059071a26643f88ae3078624cc27483ad03761b7422688230126263438e8991147e2cac3b58b850a1e2f143ee8444942b2a74364499d889a095c16489c1098d0f0e160842300b2266c025899d06a20f0c12b88d50592093c01e84b313822cc40248246871b01643f884e90719284e12d8c7694232c641ac833b18a2281e5a18b41167615bc2a549fb98160e0231cc639131d17f638e85fc8e2b1c544c749f98cbe1cfc10f497992e6360a4b4cbb30b6510764ca8059083924d65dc8a4690ef22fc3ea48718b4621dc43885a2820b331438f81048d4728f44b441d99b0a24d44cc41b5931e1fc438e86a3036a07624b4c25d12d117764e3821e83b3263c45f84cf03b106d62b781b4847308e45fb8b1918162eb42ee82c712f127b6546895e90cf1e345b1461b84de166a1c9c38b0c350dd60fd886710d50ca61ba8392859b0ca422e42cb859a0b2a06ec98d01ba2d9201fca3f007d276619b8257114d249e5b8878d15fd0ef649383bc9397254400a49ab977226e24c0cb1913b121f65d989911632263c5d085b313b50d0658c898d165a0d0233dcb190cf5185e0b6887c877736144cc8d9513360eec4ca40c5931a0cf412b8afd041e023c16180c4802712cc0098974874328fc155821a820b185c4e540c58856095c19789ab158a0794062857f143a260408283a0939f36544cd8d1f1b0a273c4cc478f8e3a1e3a4edcc4514de11624ecc98d165a15a409748cd9a4e23324eacd1f1a26349c57b893902da311c42d80750a7d273e3cd8d131a4e0eea4e6c71f1a25272e68f879b0fda217a4a8c431084616fa350cd951b0a2f844cd899918821a8457b8daf1b1236144cc899b1b2a1a844a8440b931a087c2788b4708f50abe4c888eb08160aba2e3cd1f199e21742e389be90fb311c03a48798bee12fa1ddc94f16aa2f844b3885f0f96369c6d4836b077621f41c78b1110f123363fb872d12691fde68f84ed10b6253c49c87f685b30b6446649bd931a083c4d549b79b1220544c287cb06d62b441c747c38d0e12ca0f6c0df03d9136e4cc8d850972136a22ccb1908b2311235fcdaf0f850d062b4834088b32a1c29a8459020e1afa37cc3b30df114fe667853e934326445fa898c930b204c4b385731b2d25e635f853492ef158429849138f5a36ac489497389722cfa42ccaf7127205b442c885a8b7725c42dd49699a8a217a49ac93515ee253c3fb43598a2e0d624b1c5d5038925666d78d8912a3366c3e1493f84d61daa3e1c8130f8524f65d0899104722cbc378c4cb147e0a621b4c7ff0de10cd619a844706d124ee11087fd130124de0cf889e9237333c65d8bbf00d2235a26dcd891b5e136c3d689138da60e3c22948f7851a0b72474cdb7107520761108ad88acb24d462c894f12c2344c3e58565103923764a588e0918701d446148d7998613b43cd885e903b0a245aa881c908332ec68f80691986185c1ad879b0fda2102469c38f0511230e4fe8c4a853f))) (q (q (ReplayFast.packedGroup 6 0x263c3618a3911da2eb20adcc2d163203b44c8801b09fe2e844c78bcf165a2f0c15a84b9014e351458c851709fe2e841a6859d0ad214cc3898c6b1a12158c3888ccf1976166c24288f5177e117c4c78db71a3e36145d98c0318160e0466180690f36344c5aa8d270fee076413384e481db056c4c7849f0d5203b44c888bf0b42293430f415b803603b45e7815b132105ee46d84111355056e4c68a3f0996265427487f112661e3423184f315ca0c6c48e8a0d12d603e43d887b9078e17342d1817b0956050c25140ed93220ad4076898f0176238c38e89b881db006c15a899101da30b465d8b190a2e0d642ce859b090a265c5e785f50e2631ac2f08bb30cf62cb44c680a71a8a34242808c0318160e040888db702560a2c4ca87f109d22f3c4c68adb0a061f740ad82e511cd044665d8cc30bd613b44ca8a0b174234246ca899b0ad2361458c8269139e369c6d481110bd103b66308257132e0cbc076812912ea0a1c4af40ed932a1fc42748bcf131a03b43ee8adb099109a665d84ed198617ac46b885f0bd215a468f8cbb163226546848a0b0d5a2e8451e82678c2e02aa101c5e917b613fc43e420189da330c2f58d1f1a8a1e6c1dd8d271a12344a02ec05d04060802132c99b1b2e12e4420418d9336365c25c896109b504b649884f30caa1f6a053c37f132e029c12e845113221c7440740a7814e1fc44ca40d58bbe0352053c18d132204b44c686390e3a04ac15a88e304ca1f740a182670caa195c05342678e3a22dc186898d096e24c416582670dca25ac402845b166d0636096899111c635146db80b909fe0df45e28ba1185a32ec58c8517069a16742cd8485131a15a459685330e2631ac2f08bc3003625ac51f871d061a12dc31c82b511c624c44b987dd02862ecc5f78085198617ac1ad84ed1806260404a85550f362d541f18267170a243436f818d05aa09a46cb8769107613941158c8284cf22dc16586e509c626b413388370b9209a2165c595109a196a076c28d050e0cbc12b80ed12e9029e498899509d2029c4ca42b5933220640da429f85e61592131c26308d909964cb832f051611b4131cb71055908d62ef8470825b2f3c4aa812d0e29073e4cc85530b1e2b620dec93515b106d64cc8931132a0ab427487f10aa61e4c2c78bb9014f0b4c5af401b814e25c400d4111877221ec17d40e591b21cc2053c01b1326029c4cb8911121e23e4072844f179e2634095890f02b61f7429440e58222263a053c0e50036244447c8993039e039407e81031326006c22788f91222242c4cb8bcf131a06d459c8569165a35146db82c71206243c6168cbb1632145c4ca8d09083a0eb427487f11416361436e8a0d17420d34299859d0e26166c2908c6b0bc214044c88bb3150e28fc36183c71986132c1c885eb1a3e13b46018091129e02ac2f4879b014e0b04211832f05460b841e1825b11b606f2053c4e516aa333c11588130e22362440a8679014e36ac5f789bf10c1073e4c786a9093e164445f84830cb506f62d2880a836b040c07e89990b2a22dc5ca840a81cb265c072898f1326006c488890f11f20446354899509d21fc450583e9094e15d453340e581ca006c488890f11f2113c4c9811107b204ac0da8995075a1b8c3f884e902b6168c0bf80d901ea2ac20dac0b7131904464cc841d13250396072898f09fe2642072c9930036243c072844f179e263408888f912d605ee4c88bc5061a265430f84e90fe2126c2558a0d08ca274c353821311a20e4a088c01b089e2f3c4c68993132203944878143131a187c0ad81bc81cb06d400d89970582108c4b589031216244448788f9089e264c5e7898d039e04444cb8bcf131a0b04211832f132a0eb427487f10dc6282c36e83c3133a08d45e28129024a264446d8225041611b4072828702f508d61d689950dba1fc45e7898d1322056c0bf84d916da236c11a411184c62f144c888e302222afa131cbcf131a26444718995075a056c3f886dd02fe136411a8b6c839f006c4858999039e2f1405c8990839f264c4cc801b089e242c4c880b90bbe1f740e741b5932a263c00d8997089e264c505898d14ce278c10781b4822322c438e830d132a0eb427487f1044a1cf4506846513e21ddc59b86a702221aba11ac26b044b1ccc3a684be839f006c2278997179e263425b871d116e0b04488890f11f2264c0e784e30ac214c432081430dbe0b5433587610eca212a0e7c71d116e265c37283ff0ff227c4400417f932a0eb427487f10dc617720adc9950fe213a451287dd05ca149a08dc4e312ed03ae0a1847a814705ac404409597b628e40554093932a1e3415a4085806a1e9451c8ba1053d00ae5058ba08037265c4c980850036194c4ca89330c99006e00d8991132600ac38e807b0c3d006e4c88993010a194c34f8add003602144c88993083e024a00dc99b003629ec22684fb13320d5c2118413132a250c27487f100b2277c08d8b9081272b74329896f00a902164c9844d132202144c786a901262634239812d03ea00ac4c88085131e264c04a899b086a024c4c6844d08e604b4165863913320d5c4c7849f0d5223ac4ca84e90fe2016449983e9141a06ec46a857902b61d2c262821f06520e1420386b68127282c4ca4085932202544cd844d1326024c4c682c10846028c07e8235010a04ac1ab8413132a) (ReplayFast.packedGroup 6 0x26440cb8195132e2a3405f8a3f13ce24cc27487f115b6037c44180a484d3263404789af03ca046c545825d139506d600d899713ce06544cd82bd0036065c0ca8993132a265c54689e709d21fc405f82b5185a2c6428b801b17de09bc4c98995132206640cb8195132e2a340da8359038a31ac6848cbb0c3612142f0850113362ecc5058ba10b662fdc6018c0b070213b466182ef009636dc25c8d971a8a347c14f8d8510be09a451e8b2d18820a844ec42bd931a07944ec42b58936119444180de817f006c4c98995132206544cb81b5030a02fa150c12900910a7e1978262836b266440c81b485172cc402442679a3e0dd20dec7f10f2606f2130cb19069a2f0c20040a797422cbc58c8bb310fa029c38b42239632263459685690a69046e02980de80cb0974228871d101d01766cd8db10f5a114c1c786d31b56205c1da885d0ada265200dc05d1326046c4cb801b1322053c4c6833312e229ec4cd85e30ca6023c215878f04660c0c27f88e313322bc414c898f085231841078a6708122e2c4d7886f0446137457580c9132a0194085861d0252007c499851f0301006e4c9801b00ba085e3298971132a24cc274863115561e342798a0d05322bc43dc89d6823701744b8811a84072dc440687e11071046e08d899100ba006c1018993042e265c19983030ca6265434e859f09fa20ac2df895100e208e6199820f137a2b1c3c540c98a26197c0644217929a2aac4ca411b80ba046c4c882030036264c4cd8217132e265427489330fe2023c19983030ca61a7c47184090e3a21bc21389df0c9a19fc1ff877304b617c457e846f16e21454091421780ba046c4c8801b1326238c38e8653132a1fc449984e915561e343268a9707ea1ec43174203932601744c6814f1321046e08d80bb133107b66018c0b0eb228e41b3411b80ba13ec4c8401980322ab415e410198062c645d0834d17ee302c4c78bad070208e413b81010cb1017602e899281f32d541f18c831076097437c40df932e0cbc5f540c584a612ca053cb2f131a005c0f64035963200d202ec991014e265c417882d018a01740628711199e0ad400d80a71046266c25c8d971032361452e89911a8a265c6168cbb1632145c06f86f1131a2cbc5e78437174224f42ce859b090a23d45d985b314221c4c6358bbf08be26544c68bcf08a236dc3888ccf185a32ec3968c0318160e046618cd71a120a7a02ec98f086e13fc02e898f0d52168445f849f0e3a238c320811b088a03e4303405d931a083c4aa805d03d5037e4c8899701be2e8421b8bcf131a282c4ca40df8036029c411899b1a3e03143888ccf056a12e46cb88191b0a29744c88d45132e30b465d8b190a2e0d342ce859b090a23d406f8bcf08a236dc5d985b30406265c06f8333011e083c0538823133610ac15a8c61105a20bc4c88a3f0c820a645c2822309ba2bac09481ef0d6214c429c88431329080e59789bd14221c4c6358bbf08be09944ca82031256253c4b087cb05120e3c3658daf17c22d5451e8d090ac5080e58c8d311a6605b462087e70a960e3206fc0c5185a2c641a682b50036029c41189911032361452e8d45131a2cb45e1840101be056c6db40df8e22333c65d8b190a2e0d342ce859b090a23d45e184010e2631ac5df898d0ad208ac13240c5932203141018997014e264406286f1131a0cdc06f86a9093e173c45f82a1132a13a43f8878d042e2e6206fc2b5132e029c00d882313220314378898d133620445978d97103229746a28c2d174224f406f4203931e1aa42e785a10b6e187a01ac085140e00d206fccbb1632145c2ce859b090a2ecc2d98a110e2631ac2f08db7097236144ca8d0909d21fc439689330f1a140418d84f5180614f424e8cc30d5a218c68985550156037c3ca81cb17de080a062c0a71046264415a804b04c2208c4cd899718c20614062426189fe263a0c2c99512661fc4274832f1046266c416882f106228fc3208299170a2b645158b790446283446a80911382093c12888971662012450740f9830a1dda053c9971322029c12e845111c61d9c2ef85e501f108ae6018b19069a2cb45e1853313f507664cb845104ba238c3b385df0bca03e2088c533181503e64ca84e90fe2118c13040ef893a10f2076ca3f099613a43f889330f1a13cc48c840f170a0e8436e87b50d8902fe51f84e90fe2118c040c45104ba098407780f911c631b202ec13f132e26341078a67137a0ccc4c5850b0102200402d80bf00b9029e07689910e3a029c03d8111014e03b438e8991179e26340f987988223263c35485a10c3d029e4cb811103b2029c4c78a0b132907664c6895506660f4c1b940a7845604444c880a7096e0762053c0ed16320ad40888359179e17d45d9867b165a26440538d450036056a115cbcf131907664ca87f109d228fc09581430fba03a42328ad905c9056e6cb8711199e32ec58c851706b216742cd87130a4223d46168c6b177e117c5d985691a3e36144ca8d091416158c6018ba10fda302c4a78381198601a43cd8d1316aa349c5f0818d04562bdc2728d311a66311c2d880aa8223264427f898f04ce03b43888ccf185a32ec58c85171322006c27f8ba1069a16742cd848511ea15a44c7815b179e2cb4299871318d62efc22f8db7014e351415a8bb303b2300c0884267979e26320eccba10a66)) (q (ReplayFast.packedGroup 6 0x2802064c991132a238c3c9879104d6206445640a7877e140c5d381bb0d621b8421389df048a03d44dd864101b102964ca879313221e4413588e3103222b2042c12b08a2088456c85030d620432033c98d132a26444cd804b12662064042814f0856001413d8257126613a4095899708a20cbc033836506c62edc1df8adb0a0608845d381bb0d621b845c28245120a277c32089bb0a5902164c786a90b2e22e42e789ff1346175c14b881b159e28b410f86250c522e14332814914e623cc10487eb0fea08344d3406784f62082023c8e306f9005e6018c0b093a2eb44c98017155a072a00ec01d057500d66678936804f176c301401b903227fc4b64011932a1fc4002829d052a23545b8830e800b006c0cc80111326085c002401f8e3a1dfc4678a44800b00444c98991000a263c2e5849f01ee0c0c34f801b0336265c4ca87f109d224cc505853715ca2634208858b0666023c4cd869b05f2182c5c8820302e5001600281990035001600889930d3e006c0cd8005132a13a4499816e800b021400889910bc625c447184fb133210a44cb8993002226440a7898d011e006c0cb819509f6266447185e30e3a07840eb81df03a6066c1998a670a16287400f802708c200d434589f9000a1dec52f8ba9008e096c03389d0810b266c4cb80111326264453e814f131a023c00d8197032a178c052871d03c2075c0cd833314ce21d44378461006a1a2c064873f01c900d64b8869f0d2a11b4578823e8023006c0cc80a5003600d4008825d1326066c4cb871d061a07544ca87f109d224cc3c6857109e62d4c539894b128e05dc0428993061a02942658641053212544ae879e810b26444718a450976142a034c50b0f7e240201ac01104ba006c4c9819b132a24cc01a83dd0ec61e4c39d893f132100d60528711199e30b465d8b190a2e006c5f7861b090a23d41378995002209744c9819b010a36dc4cb80691a8a029c6c2899109fe263c5d0834d038a2fdc6358bbf04ca00d40428db70036066c4c980a5002226544cb806904ba35140538d850e22333c6168cbb1632145c5f7861b090a23d4137899109fe2e841a681c518d62efc1328bf7126613a43f881d9147e20b4417864115b215e45158c030dc6302c5d74035965e00d2053c30d126613a43f8825d15060df453081bd11be17243344085802211444cb406993321ba454188b7103212240e74035806a25a2008c0a51326006c0cd899509d224cc4c880110f1a279c4cb830d0e3a238c539894b128e05dc52284bb096e142a008c993132a24cc27487f10036066c38e8127014a006c0cd8993132a26446168711199e32ec58c8517002236dc27f8ba1069a16742cd848511ea02144c68b2f13ce2fbc09c81c5133236146358bbf08be35146018101198601a4276815b1a8a32ec0528ccf1632145c5d0834d0b3a07146358bbf198601a43cd8b5503f61c442cd848511ea117c68f89930972029c2728d151a1223320adcd09139d049e4c786a907d2297c4548ade810b02943888ccf185a32ec58c85171322004427f8ba1069a16742cd848511ea36dc4c9801b033626544cb8d4513ce06540cb8bef038a2fdc6358bbf08be04e44cc8d8502b6300c0428c0b024e0ccc04780a507ba28fc25b88e30e3a264c49984e90fe2006c0cd8a1d110605bc232849b0e6218444be826b0a8a151c42a4127976616cc1c08069040102166c28999014a1c446678cbb1632145c1a6859d0b36121447a81c518d62efc22f85691a3e264c5968085198601a4276879b16aa14d4093856913262c6404a8bb282b702943888ccf185a32ec58c8517069a16742cd848511ea006c5f781c518d62efc22f8197032a279c6a285691a3e26444c98995126613a43f8819b1336365c25c891b010a023c1998a1d110605bc232849b0ada24ac42f8a3d1a12158a042cb19069a2fdc5968bc3010904e638e830d0fe2203c5308819017225ac5e285c909aa07a2093c4e51a2a349c1dd84b91a121fda008c71d13260c3400d819b132a265c49984e9025606540cb88750022006c0ca819b132626544cb819710ea04ac4c880a511c61c74186893309d21fc425b8a3f0a061ac40b7866b08ca126c0f2812707ba1cc4308897d0cfa09ac15786c10a8605dc3b841278036066c4c98995132e13a409585030d6224cc335816f032a065c43a80a517662c645058ba10b6635141ac8bef17ee26445968127096e0c343f88a6104c6310c2e4833f02721b0423d412782b62662008c98d05be140c53986b10cd608240f98333011e21d43f88579143a1bac374801100ee26641a7812683e7266c3b18949111605dc4f581e585be0b9207ccb5507c626dc4bc80f8836b238c38e81f306d102fe38e830d131a1ffc368899111c61e9c3b881f311ba18bc3bd85c90b46138c278850d09461ae424340a7965e21f45d98ba1131e2c640538795012901766c58815130a218402e8db11b2e15cc1d98912814b265c05f80a5131e10dc4c840bf814a264c4ca898f1416006c0cb819513ce079454589ed132d02964c980a50036265c0f081d71322053c0ca819703ca2a3406f40a5803626544c98199126613a43f8819b014a1e3453987bb0f51029600d8197032a066c4ca8997151a279c19781b5104609a400d8197032a264c4ca8997151a279c27487f1017e0ad400d8993132a) (ReplayFast.packedGroup 6 0x1c74471801a819302144ca80170f1a2d4c49984f318ae0d7c2c089910ae2039a042c035132a005c3c68b53131a132c3ff8581132223fc37a826b0a76086a01ac0051336005c01a8027132a1e34499899909d20206066808f0f860b0c1518a0c806b005c4c689910de226444ca801701da2632013c995002e00d43c688f3004e060c5c24027931e1aa40134035802e26543c6881911e6195c4c8803506be04b201ac017132a1e344798991169a251c4a5865703362d4c4c688190ffe060c2c0803517361904228812b115e22d450d814308cd00d63cb80e68043132c2cc401b85321c243a481be802f265c4c88017131e006c27f4017806a00144cd80171332006c0428971185a09742158c030d0e26544c9893309d212e46c28db71a3e365c58c85170666023c2be8707179e083c5d9835917de04a406682830042066c4418d0912c606245fb8a0d02de277c6358c0b0a82152443681c7162214045d6892b0bb21a8a01ac9910036266c00b8999010a25c46168d4504ba300c4ca8993097236146db8d971632145c4c68b2d0ad20d64323818917de31ac0538ba1045614d430680c9010a25c44c68993132a097400280d9003602144b88c2d1632145c596898d0ad20d643238c6b1322266c12e8017132600144cc8bef031235146018995097236146db8d97121a00d43c98b71133610ac12b8279065e2b6c170808d0f86088414c8080806b333c43680a5174208ac29a8035033e041404a8bb281b313a413c802f077e1ac417284648193333c01a819f020a02545d940a791c624cc27485cf0d52064c053819b0cae274c2c0887914d1029e2fd8427097e17e439083bf08c90296039819315b102164c88017132602140a7869f132a194c2f1899b0856001449980a5000a266c4c88993010a053c4c6808f066621bc34f89950ca6178c215808b02c2090c1a18af10c8a1a5435e834b13bd0296045816116a6090c57886950d7a193426f82a913bd022e4c6808f06662dc42be85b903c208e2042c0051336005c4cc8c2d180612e44c98d85003636dc4ca89911a3e365c58c8517010a023c1078bb306b22fbc2c1896303122fdc6358c0b0116333c0528991003613fa052c86d174216cc1c080351a8a34242ec87ed10d6253c68989610e3e1f2c144838f0d9636bc5f08b55147a34c4699816d188e1f84461408b819a2762042c9910036265400b8993010a2d4c6168c03126613a44cd8999097236146db8d971632145c4c68b2d0ad20d646a28647031231ac0458ba1178608ac3068bef08b202944c8808b0036005c4c9898d132a02144cc832f0e3a019400885bd007a20c44328184814b333c01a819f0fe228fc0528bdb182e3064163867f15ca143c0bf40a5998a0eac133408b9322006c27f4085932a1e4400d89910f2609ac5b88005133610ac47180850666023c4938b8310de096c38e88a50e921dca042c9910036238c4ca87910f26263451f8c6e80cb00143a783ac802f005c4cb40478c4a18a43274017802e0014023825d0afa0ab44c940478036011c4c8405d8f26315a029c333011e083c2c188a6802f26444c68017029e264a00bc01700ca264200bc993003626344ca8991010a006c4c6899500a635144c88ccf180630b42b48b2d1b6e347c6cb8b190a2e34245d98359067619ec4b18189002e07b430685d9033e00d43f68bef00ba276c5d08095198a1c7c3cd8d1301f2349c3a989d4810b01744c74053931a006c4ca8991011600144ca832f04f2266c4c984e900a600bc56d8705077e1ac40424053932a264c0298990811701744c7408585862e943e186e1106e08845c28b7c80bb264c47185cf0d8e01cc26b864880a7263449786e90fe208642748819125e1ba445b8a3f0ca218b2017c279005e140a003c18f000d00be094812501bd00b612b832f12e9006e4cb801b132a26444cd805d000a0a0400d833313362bfc047820f1316160c4ec8053005a00bc14d808a80bb023c2158333000a0a0422882df132624cc1df84e90f52150410785830e0a319c4c5828511060d244ef889502de2e442a48a1313dd006e4c98997131a265402e8995003626644cd8005050211441a7812b029a0a7423b405d9416263a00dc98d132212dc4ca89331032238c00d82ad1322265440c805d0cae1e4413588e3121a22b200dc98f0d52165c45c85cf13fe01cc36c82970c52006c32a8657170a160456986e10db611a4261860912ca25ac3ba401b8c5227fc2cb893309d2006c17c8a7312ca25ac4d98209036d019e382833f13410176095800507b626444ca898d132e0a04228814f126613a4053812b133626444ca8067131a265c22888e3029e12dc274800516e21e4c3c8826b010a01745ad81970e0a1f740a1833f13be0914425875e80bb34240338ccf1322266c4ca8b190a2e27fc5d0834d0c8e09845e181ed131a15a40a78c2d045613ac68f818910da067c44f87ed0f261e441358b71025600141ed8c03132e0a042288d4511c6206449984e9165a0f545d980770dd62fbc0978095198a0eac3cd8b5507c6032434382371b0628d4052888b113619443eb8ad90c82070c1678b2113fa15b429f89d510b6217402e40c9932a00141ed898d00ce265c228812b05020f5403b86eb09d226440a780850f221e4c5b884b712662a2c064889b077e1c140a1833f0ba6)))) (q (q (ReplayFast.packedGroup 6 0x252400480b9067e2dc43824033932a03c401987910f2628fc1e3403381e2008c5d38109132a24cc00b88db09d200141868a3f00ca05d43a8874108c6143c50f8a730ace21c44a28a91006506d64cb8005041e30fc5e782bf03362a2c441816e835f333c42c40f181e2143c4cb8995002e208c46d8005035e1e445b8826b0e0a1c7455f874913e106be078850f02eb005c411899500ca0f7413587d481e326543f88175000a265c078827915b503c64ca81750f261e44135801711b612dc00b800514561c740788b6d0e6105d64ca87f102e9064e21e818f9726349c57b809990e6223c090836b01320e3a05fca3d12c22d540908be1017d05fe0028bcf0cee0efa0bacba7000a265427489330376168c3a88a1e82b3001406c827f077d04760dd8b80817f052444840b9904625ac4a489228043265c00b80050a221c1419f832f004102660a481750972365455e4023804611344cb40858d32285c16d4023932a282c0114073802e280c379876f0eee1c841d44023931e008c0cc8017000a143c288899705821c1419f832f00e5008e4cb8023000a09e42634023932a01640028085132a12dc02c84e9002e001432b8843075a1fc439a87410ea2008c2014085813215841d687f1010902664ca8017147e0f741e3817e810b1d4450f408193fa171a010c021043501ce25b88db036e18f2017c01702b2087c50183c4805727f403a85c6803b333c0028b19005e007444640218b0231f200bc993132e008400b857b0042005c015898f132a02044c68073032607f4320407381022634015898f00e6008400b899b000a0a044ca8099010a008400b899111c602044c684b70056263c2e786a9132a24cc27480590f5622e42c98531141a20f40e085a2810b266434381fd0326021204cc081131a263c0398021002e266c1b08005050224cc27480590f560264375848f08ed02660a689991172165c40c8aa7131102164ad8ae08057265c4c98995002e01644cd8021000a0d8404c80770dd60eb2010c993132e26544998021083a005a010c9991b0a34240108d1f163202044c68569165a0d6428b8991010a178c61681890b3a071463585cf1742263c115860d002e11340cc899b06a20b042f380050f062ecc6018bef0446025409682f3020a1f740db84b9132a13a451b84211b2e12dc2d58d450e0a253c1978961199e00ac5c98d270fc62d545f08149023a36ac55e8af716220b4407f4085802e02142268996810b264404284ff131d029e1f584a6810b02044c6899b002e26444c98021132e02e44cc899500b213a40cc82d71286105c1a882c111c612dc0a78421000a02140db80a70e0a274c19f8331064e08142ad8a0902160e742c4803d11fe1bac24786148173264440c80b88043264c4c88021132a24cc2f285df09d202044c684cb0c5900864cb8017089a008400b8081131a26444c98997031e26640cc87ff096e00140a781af010a26444c98081036a2632042c99b07be0d442108183036e274c042820500fe042c0d383a3074a282420a80be804302044c6898f13261aa44c88995126613a40108005132e09e426380168043008432a858b0ccd00ae6018081131a15a45968b19183600ac04a41b784261aec4e941af820603ea088c51706b216740e28c0304ee04440cec6cf14721d620c7c37f132506363888672824f1604471898d096e16a459b411d823a049c1b541859b5605ca0c1c3f704220cd20bbcdb10f5905d66d888c082e736c4369415b9b5e1eb20a4cdaf118104e66c58d9a825f3624430412d998a17aa093cdb7185104866db87ca823b36dc43f410d8a3a1fb2082c5010fd9040622f892a81f30bc44cd40ed857214fa034c7c100d103ae11c898c81bb0b040ce400f831a2662006c00f001903660ca8c608193200c46e40c782ea21b2060c995128230da05fcb6f03f102ae08e8120813304ac1eb4081802e05140024017802e264a00dc58108d1005e00b82170035009e3d887b50915006e4c989971322266c04080ab131e009c00d825d002e001410780990caa0d24010808f0a16160c01284748133265400b801b14ba24cc274878d01321e82055c0810036097400b8a5d179e066c4ca878d09d224cc3d080998f762832040c993004e005c05f40358dfe110c2bb402f999e02ac2f74021899616040104027803609744cd8005006a26644c9899704f200bc04e8b71132a13a4499808100360974002899b006a265c13c802f132a005c4c98933018e02745b884e9141a1fe40dd88d512d6259435481931322173c023802707ea06ec19b820f133200145e780cd0e0e0f7c0cd8001013222042538585094a000c24c81150afe134410580dc810302044c7402f932203044c780351326265449984e9002e1e344c680050036266c4cc899704f2297412e832f005e1a1c23689dd141a0b0c3d987bb0f7a12cc3d0800f001a066c25d80ea818326544c68a0b132502164cb827906260b3201ac01706fe264a00dc9970036264a013c98f0d5224cc3c687f103ea030403281ae80430de437a80208037265400b801b131e24cc274878d0fe222fc24f84f50376181c4c8401b806a26444718017132a1e340648085041e009c4cc893309d20c3438e86f10036195c539894b128e005c0bb8a450976142a00dc7f11062001400d8451050204ac4bd814c8037) (q (ReplayFast.packedGroup 6 0x71430d83b10c1a3514475893309d200141ed8d1f199e02fc60d810d1a120084022819b032e279c69387630fde00545b8879116aa0f8c135802b1b2a030400e87a30442020c01d800d15b21fcc0c0888301aa169c01c80ab0d4100760178009132e26344c98991029e114458c8b2d0ad22ecc5d08d45180630b46678bef10fa02546848d1f00320114693801500563654088812d017e1fbc5aa8c1b0a2e09bc1ac81c50c360ec4306810d07c6320c4b38033002e0304499802103361d8c5b8812b000a0a0427483db0116053400e823b10b62a2c42e8083007611b418b8181066201ba03bc93309d20884316406593260ab44cc4011800a265c197800908a204ac14083db07aa004403b402b802e264c01789330042066c3b189e7032e00244cb845100560d3c5ad888313320884414402b9a8a2c644c88b2d176626342b48c03003234240228993022204b405f8d1f1a4e1fbc5aa8ccf1836145c5f7826f06b2071430d83b10c1a04341f18017005e24cc010819b0ec6065c004899708a204ac002828107b60f5401580771b06361411d84b301aa2072010cd1f16322644596898d0ad2264c0888bb3180600640968ccf1836145c5f7826f06b2071430d83b10c1a02fc0868009132e00bc0a78451025630b400b882300ba00146a2893309d20f6c68480451a4e1fbc5aa83e3002a01946ca8c8312ce00cc060802105860b1420780810f4608843164081802e264c01789330172208c1de8d090012265c4c68991029e11446168c03000a0a046a28bb30ad22cb45f78d1f1632022c0a6801d0dd6235411e885b09861fd40e6885d0c6a02046984021802e00bc4c8898d132600244cb84510256208c02e84b711d624cc274802081031f9c3f080808183320c4cc8d830ae62562032c009132e263401789931322114400b882300ba001414084b711d624cc274806505860b14491885301de0d3c0db83bf133203045b940ef9a8a2c644c88b2d176626342b48c03003234240228993022204b405f8d1f1a4e1fbc5aa8ccf1836145c5f7826f06b2071430d83b10c1a04341f18009132e1144095800505020f6c1ea802b00ee360c0ac88d480cb00244cb898d005e264c4c884510256005c411805d096e23ac49984e9004100565f78015132500ce09c817706d60e3c0b98dab00ca205a010c0050012265c1408991131a264c00b846d0fba06dc19f85ab01d20084093402b9a3e2c644c88b2d176626342b48c03003234240228d270012265c0178993029e11446168005050235145f7801707aa0e1c6d3808b00660074439885b0d7e04bc42e8d311a6605b462387e70fc200aa045c009132e1144002828107aa01dc01780171046017400883dd0e3a27c44e28b9a80e7005c2508b84802b2bdc30b801480cb25e46c2400b8baa002a017c005028a265c0048449011626644c9807300ca00ba039c08b13320014004899708920a044c7812b06ae26540a686eb132601641d6402f802e001400482811322236c4c683570892173c04286a9058212dc0cc84230826128420889951286190427486e700b204743f983a900e600bc2d1866b0cde124c5c2408b883a264a019cd09006500264c98009002e022c3c3899481570454055861c81db03f408a82e68117002407689971322053c00b8823000a25c432989950b7e10ec218808a81db00244c88005028a053c4c640eb8e22040205fcccf18360632051cb55031d02864a780be806300c44c84083932e0a0c184407181de2e4a032c997065e001413c82c108d90026004899080472f844098022802b347c57b89391a6234cc623885b0fc227f4076400980ca005400b800902f6265c4c6820f0a1612ec04789951266005c41186a90b9e236c27480050f26315c32b80b904ba25945398431128a020c3f583bf097a19dc0384083932e2634002825d002e25142188965041e142c25d808f0b9e236c4ca87a90376011c03881950cee277c253811b01e101c610781b313910196004898d028a0012019c033020606ba022cccf139900564c7899500ca01143f88997000a00244c680cd132a24cc00b882311b613a413c833702121154433808f14ce26bc25d80830f222dc43c98927165609ac00a8017120e19545c281630226043c29785750ade087c2d280a2802b248400a80a0808b01944c78009131a265c0228009131a26544cb80651266005c41188db08aa219c19989bd011e299c107811f0f222dc43c98b2b04d61ca42c08b8501aa0fc45608921133203d403888e501d608740e881dd00da055208fc017132a208c4cb845500ca315c0ba404582fe2634002857d131a2654499801711b613a400280b90f52083c5e7819b032a1d8c5398965128a06d41998c69011e2ad4437888313be2e44055811f01e2226444489e517520724423884f045e011430c4015802a2a2a050c45510462634560892100e203aa041c98d132a083c04789bd066e24cc274800511aa1ea45f1860f0862066c0418ac7043a092417b80a104e904264af870681e3047c055801711b618741f78849109e05e44f7876f110e07245514065801226340a28004804704840a488d28013008c00b8995132e002422a87910f2624fa011c997001211544ca8023002e208c62b8174806734244ca8af70e3206ba004c9950fe226540118933002e236c00280330d82) (ReplayFast.packedGroup 6 0x1c7400488231322263c2e7800b003621da005c0091046263c4c885cf10ee2644471800b132e003c160842300aa12dc4c785cf0db22654004800d067e095441e88050bda0bb41e988a903ce11e449988bf01ca0ce44c380590e163002006c991132e238c00686f3166e208c49985230fa61f64273891112ca25ac1fd401b932210440ca81970336265c4118875132a24cc291847711521fe445f87d90abe1c2c4b2896b07ce097c56c867d0cea125c27c400f8012208c4c789910b9e21dc0048995132e208c00e833f001e263c4c88411096e148c45483dd01ca041c27386a9093e1fc43208c14801f2634533800f003500764ca8009132e208c01080091322265c471800d0de62654411898f166e00940048991132e238c00686f304b6263c4ca80831b0a002c6848d1f173e09c45408bb312c6300c2e787a508622144423884f1b2a36a4098807f0a9e15b40c88143185a00744c5818918d62eb45f78b8310da00442ec8b2d147a18141c48c4512c22f6c0228d27079a2f840ad8453071e061455e8d4515ed009647085230fb21dfc4b285c90fa625944c888e3096e173c36c893309ce1dd4506890d04bd00864c68a670666003c00dc03f08da0a4c071400f858a262c0b08954801b2b5c3b6898d09760ccc1e0400b8012265c4c888e3131e1bec377898d0666023c107899510de01a43b6800b0582051412a88a90125002e4cb898d011e26541078a6710461c340b08349159600fc05680250dda0b6407c4009801200ec4c8898f09fe265c4cd8199084226442e788e305821c744ca893300160d8455c808307920a4414986cd1332105c20c81fd00ea015423c807f02160e741d18377134a0084246400b932213fc4ca80590e3a264447185cf0d2626444c68479096e20f434889828013263c4c884ff131e265c00483c9132a020c4cc801b1806263c5cf82711502265c4cd803b001226441488293151626540418bef13ea0f3c21583c9050222fc006856d1a12333c3888bb312c6002c65d852111ea351439088e30b9e1e940a1807f02162e2c1ca8b2d04b618141bc87770d9e347c3bd88070322003a00dc98d14ce26f4068801a80131c744c7803b132a24cc4c888e3132e00241a4833305be023c43788bf063e0f9c4f983ff10ae1dca004c98f0102347c4ca80831a122e7c1388a811766258c601800b13221e944c68b2d0c0a002445f800d0d9e15b41d8886d100e351455d84770ff21a34083819117de003a041c5230b19016e6cb899b1332361425c805a80ef1ca43938076801f36146cb898f0f4a2e7c3028c4503b6176451e838916aa2f840078af71a4e01140418bda80c313d41b4403b8076264427f898e80b72f844744025931a26f40478333041e0f042c1802500b601840a04085831625fa041c14f185900ee4c7899713160f2c1e983d11336264447185cf085611dc1c1803f08da00ec18e84b7067e0cc4220825b14320f8420d83950e56038453a89a5021627242a7862b034a26c2040c71d132201ec4718997132a1734499878d063e13d419f8a9280ef2e1444a4075932a016449984f507fe18bc52284af096a17341f9821b183a095201dc99708a22aec01d847680e70acc2e64071903e194410d40659096051c338403f931a04fc228898b14ce1ebc04786fd15c22a2c05487e8807723144ca893313320c8446489ff13521cdc1a284e115861ce201cc08f0666161c228813f007228740cb87fd01662b2a01cc4511316254a019c3070c0a347c4b18c6b177e0bcc082802f129e2d54011402f9a3e28f43f1816d188e349c03a80708047266c6cb84b9004500ae5458c5e8043023436b401d98062fbc4fa401b933615fc1a7843913860e6a00cc98d041e0cf41f68b04802f2cd412340159322173c46d8084801b030c4c74009860e2ecc4c8898f173e1e943028b0e800b264c00a8019132a006c0048005001a04fc09e8474801b003400b882306921c3200dc00908a2265a00cc997000a00241408015089602c200ac015132626344c8800d132a1e344998017129a29cc2658655007d005600a87df0011005600b800d131a264400486ef113626344ca8993001a005c499882314f2036c0394011999e067c075400d9322264c4ca893309d200344c786a9001200144cb828108a2004461f85af14d6262c3f981bb06920f9c25380a701da299a008c00d1326263c4ca8a0b131900364ca8011005e003412e8993126613a40048017000a208c4b8889d12ca25ac4cb828106660d7c0958a6b077e0ff4506891d128a023c0da85030e0e264435880cd10de19ac0788b908023265c0028009050204ac4c6800d04ba264c274897100222c042818adb099d0046006825d0012226c4b8898d132212dc4c984e90fe228fc23187f1001204ac4c68993126613a400b80050a061ac4232866b02de126c3a880e502ba2eea006c00d132600bc49989970012005c002828106be29ac3b1400d805e263400689931322005c411805d08221aa425b88eb126613a42e780a500361b6405c83bd0bfe22cc3f58464801b264c4cb802f0012005c411805d001a0cbc008801505860b1420780770f46019200ac009132e11443828004801b2c644c88b2d131a15a45d0899302222ecc601801917de21f4017814f185a02540968009132e114409580171046017428b826f06b2))) (q (q (ReplayFast.packedGroup 6 0x103411284568037023c211820f026500564c885e311c606640a881f1131a084c25b854f0ffe0de41478b491342051c37a884b0d1e1a1428c815f126619c2008c07901121f3a007c997001a00240cc8ad513c20fe438e8991016e26340db84b7133e068c47184bf0eaa003c47c8911005200444c888e3001a066400481b7133e12dc0b380608023005402d8999067e0d745a282c90922096c13981710ee5003e4c888e30eaa2dd431b88a1122a00a2006c99111c600240fb8997003600740cd8197032a00442f18971085200bc38e8a7d090208cc25f899b105a20bc01c842b132a24cc0068333011e21bc575822115f6133456c84dd01ea28343e48171074e1a0c3b981690ab606ac022400d801200444c885e311c6006c4b8800f005e1c7453e899b007226544998d091a3e12e425f88bb09022e846cb8d8517de2ecc3ce8c03131a2cb425b8b3d06161aec01d805b060e18146a28cbb100a258c4fa819d0a4218cc436800c80732644008802f0bc625c44cb801d13ce2654499878d10d213d40108025097612dc2e8402f932200442f188e3003600244b88429003a077c0ca81970336265c43a871d001e00bc4ca893300be00e416f8333011e10ec18f886f13362bac11088c7024613845068ba50a821bac0dc83ed043a299c1138c5b0d7616b201cc9971322238c00885e3003a06540cb88750e3a00bc4ca8971131a12dc35d803f067e201423682c50b3e011a017c991132e00442f1801d032a065c43a89710336238c4ca808112661e345558161110a00bc4b888690f1a24cc3ae871d0bc6238c34186b50d1605bc2708123037e12d4136846b0e8a1f32017c167096a048c38d84e10f7205bc3428556802300740ca8009132e2784008898d05ba299c05783ae802300244cb801b003a065c5ba8b310e3a26442f389e1032a066c25b8011005e00e44c888e3096e00245ba85e7005e059c0d1871d097e01ec3ff847f0b9900e616e8333018a26544cd80e907fa01ac014853b15b100be0088997001200745ba89910bce238c0d1871d097e22ec458800f1b0a1c444f08c2d17662fbc196819b0f3a300c66786b90d82154447f8781166e096c0c3877d138a11ac0c8848514a623d46358bbf005e347c02985c313363654684821505e600e2008c991096e006c4cb8009003a065c5ba85e711c6068c38e84bf117626e45d0800f1b0a1c444f08c2d17662fbc19681951806333c59683070c0a258c4fa8c6b018e0e0402a8d1f05ba00445f88167132a342449985d9020a016c19f8805062235143198cbb129e28f421e80a280b7264425b8b3708fe032c4c14011932e00740ca800913c2015416e8d1f165a0c1c5d981a300362dd438e899111c626e45d08605185a300c5f789f507020cb44b180c718d6179c25f88bb1162003c6c28711199e1ae436089951a121c3c2ec8011147a0e2402d89f11a8a1c145aa8cbb0325016e6c28711199e271421e8b931a4e0f3404c8d4515ed015600481a3003a2dd438e899111c612dc2f384bf117622c40cd87d10ffe29140c3877d0be600be31d87c11251007600481f7132e0074017865300aa00bc0a7899080ab26343e28333024a04a44ca82dd1266017c2da400d8ac60032023c995126625c4329899704fa2d4c53985c10866255c2168207141a09cc27087fd05320bac11082dc807f2654499854f132212dc329898313421a4428d868515b2057c032403b932e0c6438e899111c62aec23b897f010a0a0c5b3809705ba019a017c01d0e3a347c4c8899f0036238c667800903ee2ecc61681a3179e07ac25f898d165a084c53485f7096e01f41838ba102ce06244b1860518d621b401f8cbb0e22003c45d8d85132a34242b18105005e00ec1c4896b1a8a18cc5aa809900b62bdc07483dd1a4e2e4c21e849d0d6628fc3208b8504362b6426c4045856222844cd882f064900fe004899715aa278416e8991133e238c38e81a3097e1d244f88704807726444718a57056236141c4805b1a8a2d5200ec9971322267c00481f7003a263456587c5041e25c4095899512661e3443484f50042009425d850a8073351400640258e3a264447181670eb500864ca893312e21c7426088bb116208cc416875d11c61ad4449846b0e3606fc637401d9322267c471800903ee12dc3ff81b702ce2a5438e87d1148a1bd4010865312e200743e2812b046613044178b670e8e14140b288248043264447184b7133e00240db81670ffe2a545e780fa803b26544b8865312661e342798b5316ce04da00dc0091322266400ac4fb001e179c5ba400f9032238c27d81a30c7d003640380a0801326444c780090b9e265c00688db002a1e1434c821309761742006c991131e002431185cf001a066407b8a8f16d207ac4c6821317e100364c78991132a13fc4cb8009132203dc4c785cf151e140c53b899b0856188c025834f07a604fc1e5800d0072238c4c68a69006207ac0858a23151500364c789910012188c00684970b421a94355878d126615c403b8b85078e24a4539871b12961ec43da864a8013265c00489951322003c46d832f131e173c499801b0012003c4c789950176157200dc17b0ed626e43c984e112ca25ac3908a0d063e06ec5d28047044a0032007c98f001226544c884050b1a266402584fe801b263c45f83468017062c4b888268013) (ReplayFast.packedGroup 6 0x1c6c5068063053214943fe82210a1228842594015933222dc40788190dd21c94391805d00e100463928bb9170a1c6c3dd891e801f265c001845109fe2642005c78d16a624cc2658a3f0de20e8410d891902fa1ed445e40098012265c00184511322097438e89950f261e44073882f001628ec616400b8e22333c0058cbb001e2cbc001825d132e1134228899109fe2e84471837d1332361400489950f1a34246a28014801f26444cb8003001226543c988e304ba11443c88a3f18dd002e4c889970006266c00489950f26238c12e84510f2231bc25a82210e3a1c243c684ff131e0df44cc86870e9226d43b9825b002500264cb800308a2264427f898f03ee0974471837d1332266c223843f01b22654215800f0012179c2f18011132200242f18c2d0bce003c001825d132e113422884ff131e266c471837d133203640fb8d8517421c446678d090016010401b8cbb05ba351400a8b2d0666094c015400b8016265c0018451132213fc00485e7131e07dc12e88e306fa26640ab8995001e178c2f2899b085624cc38e8447087e083c047833303de01b40cd860f0532138450680d705c6096c47f854d0721002e5968997000611444c884ff131e111c21f80090bce07dc12e88e306fa26640ab806f001e178c6168d091a8a002a008c98d14ce083c047833301c207bc0cd81970c1e2bac41880370022055c03683ec802b2ecc3ce848511ea00ca005cd1f0e22333c4cb8003089a11444c884ff174209c4183818911ea201c5d9896318d61814601898f04ba238c1be8d851332253c0118b5517de28f44fa83810bb10026007899b0856265c001845104ba2644471837d133213fc4c7871d0c0210a400a89970006265400784e9132212dc38e8451089a238c25f88bb116209745a9800b105a266c215893309fe263c1be899901b228340b88b370ee626d43fd81ab095a1c0c27b85c10c761f9410386af14e60b741108008802b26344de8a67041e023c19980d10afe004410e80f3158e01b40ee81528023266c215824d05c6027c1cd400f932e000c2268995126609744c88571001e17941358b8509c2247c3dd8a0c801f26544cb8003089a15c438e89911266114412e88e3097e003c4c6808f066621bc52287430e7a004428484e10f6e1ecc41a8c6e80231c7447184bf141a05c40df8009004e247a007c8bb116224cc38e899111c612dc06487ff148a172423f877d0e7a190c1b4802502d61ae401a400d85fa0b8c028804f0179002e02e87008013195432b82990e01000e4cb8003058226440058003001a00243ef8a7c8013265c00680091336003c008832f0b8a095c1468287002500464ca899b001e00344cb800912661e34008400f932a000c02c8995001a27dc4cb89990dd222dc40c8a770ca2052a005c003001a0e644cb800915aa000c160800d13ee07fc05a87fc8007265c006832f000600244c8899514ee003c2f1897101761dac4cd825701b2005400d8997001a2654499800f0ca6017c0018a77017626442f189710ed6266c12b800901b20054005832f16e21e2433682e08017265c0068009132a000c53b800f017626442f189710ed6266c06c800b0d7624cc00882bf05860bfc16e8b31148612ec47181668037263452588a6802b00244cb800d132a000c53b800f017626442f189710ed6266c06c8653126627a455584f30f7620b438d83c704420b74008400f932e003400481f713c2140c09282dd0b8a002c54680b50ff9000e38e8002801727dc47b84768007003400489971322000c00785e312e2002c56d828d050e29fc3ab899b13320364016400b801e194c00189951266017c4b88997001a0cbc00481f71322090421d827d1332266c02588310306036459a8011057e0b0c16e8b3113820884525803708ba048c4c6831d119613840058091141a055c06b8896801f265c0048b75024a278416e800d01be27dc1438a8d151602d423e4003932a0034004899713d2003c3298971054a16ec13e824316a626644cd843101b2000c00a8a4b05b900564ca89331322263435d8b670ab2006a001c00d10622cd4004899b01b226544cb899100e6000c00a898d06f6083c04e8247151a0224067400f932e00245ba89e1024a0b740068009132e003c04e8287153d003e4cb800d132a24cc039899113d2003c4cc800916ea179c4c6801d11b6208c386819b036e04643bc401d8022266a00dc4e91419005641685e316ce09641914011865e17144e08197011a0dc423e400f8012265c5ba8125132a2784499800d13d222dc374868105ba27da006c997001a0b044cb871d1322003c2f1800d11c600240088229167a2634199808f0656006c4ca886f003e24cc0b3816902d612fc554875d0d6a00845148230802300342118199132e1c744c8800f0bc6238c00481f70022265c00481f7001a003c38e812b132a00544c885e311c60cac4c6854f021612dc0cc81f1042613ec01f893300b2266419f883d03420bac06e808d059204ec026825b0fce298a008c97112fe1dac4518755155220b447d899b1332007419981e3011e0544107886f025201d40628b83076e004412d82b7036e298a00ec9910bc6238c25f88bb116225fc417882d12e2194c4c684b7036e2d9c0308833007e1a5419f87fb04aa1a5c4d3801d012204d4153401d931a26544c888cb022e)) (q (ReplayFast.packedGroup 5 0x266c06c801d132e002400680d3001e263c4cd8991000609742268451132a0054215800711e20cbc12b8001132e002400680d31322000c12e844d00162652000c2e1011a2704000882f002228fc56c4011801e001c4cb8003132a114401e86eb0759000602e8c6d0ece00042f380490025003600388f11322000c12e8997089a11444ca80151266003c4c781f700120cbc4cd8257088e10fc21580d901fe00441808b71057e0b0c16e8b310442292c01b898d09d2055c50680d7001a24cc12e80170f7620b45c28a72801b003444b857f0122069c0d681b103de05845b38845024500464c8800304ba265c2268451132a00544cd842b0012095c07f800f131e036400388f1065e007c4cb8003087e111c4cd800904ae0cbc00383e5132209742268451132a005421580ff003223c4007898f03ee00444c8800304ba265c2268451132a001c4788017002a266c00d857e802310bc008401f80ae0ba410e809f01361e4c3c88251044231ba00cc98d14ce023c1f682f515090046499878d16a6264400b882d002200540648019132203243c689330336194c32b8b850e1212c445d899104d60cbc0188b7304261ae40f7838b141a09cc3fe89c116620c3c12787f90e5d0066494891f0f761c6c50682990e1209cc11084b111621ff45b984b30d72093c344872e802f017463680170f8e0aaa00bc7671232179411a4007800e1c7400c40079322000c12e8997089a11444ca80150012266c12b841b002e003c4c78447087e10ac06c839b072a001c4cb80031322097422689950012002c0694007803a038421581f7065e095c170808d035206c44e0830f062a001c395401d860a0afc161828b05b9005e00b871d0033265c001844d132a0974418805d13362644228801506aa24cc00c8b7105ba2d4c11084e90c59006641889970006114412e8991089a003c4c78995002a189c4cd8991000609744cb844d08a2265400a8355140a0d4c418800f131e07dc004832f04ae10ac1cb810b003200b4170822102522bec0d681b101ea07bc329822d09dd006641889330f1a13cc48c87bb0f8e2834155827312762e1200bc991000609744cb844d08a2265400a8009002e266c12b842b04960e6c07f8018802f000c4cb801d003e0c045b882bf0586005a00fc9970006113400e899104ba11444ca80150012266c12b832f003d005e4c8800304ba265c2268451132a0054499800f131e07dc004832f1336095c21584b3002e00dc0068042803f266c21580ff073d00764c8800304ba265c226800b1329006e4ca899700061134043878d1322097422880151266003c4c78009065e266c12b856b1156) (ReplayFast.packedGroup 2 0x132600144c88001132e000c226845104ba1dac2f2882311b6265402e83dd18dd00064cb8003089a114412e89911336002412b832f001e263c0fb8995002a001c478800110620d4c02e8c6d002e1e44391803d0c4e0dbc57d8012800300344c8800304ba265c2268451132a0054007898f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000002000000000000000009000000890400004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000002000000000000000009000000890400004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000002000000000000000009000000890400004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 46, 52, 55, 59, 84, 87, 157, 182, 205, 207, 218, 235, 243] 0x808000400a000004000002000000000000000009000000890400004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x101133) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1568fc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x117195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1131c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce19431823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x16a25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2022043c841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x10914b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bf)) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47c881)) (.fork (leaf 0x1622b454831) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10d1f7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa33462845)) (.fork (leaf 0xea1a432825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x118a2f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f42e83d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc21742a84d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1101b1) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bd)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2e45b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d855) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x105175) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1887092ac)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846f8d1)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1181c5)) (.fork (leaf 0xda19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x85)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15687c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x63e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(finish h)⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c460881)) (.fork (leaf 0x1822c456891) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1101f7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee19c2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0xee1bc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e434839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19a31461845)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7121c9cba7033a14b4147433f86220cfa1c2c19d09810dbe1368c0304cd0db61f283e103890dae0ee8ba686c720f44218bbc86c324d462f893886bf11542af435d8db22e821a7ca0b14262ef21a3c9ab068d0d364f389df17790d261c9839503690d1e4d781d2868b1b745d0433f861606d219bc14f02a2071219ac95f12c6070a199c391071e06d2197cbab043a2fe410c4329883a2e820c8cbaf132606444cb432587020df40da42a792ba0a9a191c35306b20712190d05720cd0a6e14d8e92863f0a6c748431d85363a3a18dc29b1d190c6614d8e8a842308446d94317842236c2189c2111b5d0c161088dac85fb08446d54235846a369217dc2351b450be611a8da085ef08d46cf42f5846a367211fc23f1b110bce11f8d8685e308fc6c242ef847e360a176c23f1b010b5e0058d7885ab096c69042c984b6347a160c25b1a390aee12d8d1a857308f467f4247848e33ba15bc24719d909261248ce084f3092466f423399a209e41198cc2856b09e465f42b3973e18a2158cb9b0c310abe16a889117610ab64e98c6713ad0aae2228140855325cc153ca1113a10a96358883085472e84021811685430e2c0da407380e606d214fc1d70cae25a4326429d828a2e8a14dce8700023a2214ccd8b0e7e3632147c1d9174d0a1e5d181410056051a140ca5314aa070a13ecbad067600d41a1427786ea0f8416c83d8849733dc67c82458cc62ea205ac67d016a2eaa11fcd7d03ca35fa11acd991b36067e0cf8ba6846336d46db822f837e2e9a108cda703fe36a209acd691ace34ec5f88d3c825335440948d528017002c6b18d511aa6083c005825104b6358c09a8d111a4234cc005825b047a358c09a8d651a92352c69d8d3d1a5e347c13e8d0e841f34945f68d26826b354c6a88d0717c23422005c281026a096c69182511a2a092c682824719ea08bc1088231046a08fc107800b20ca418c642400b8016324a107c20f194108fe11f8caa846b08d465c423184623322108c21119b108be1228ce6826b096c128823d048e092469b8d391a4a349c6908d111a26341c6848d0119de338409a8233045e33046618cbd1962043c657413599a2332c666813504ed0a0612d8251047a35346a78d3b1a7a09ec6998d211a2609f667f8cf717b633e213dcd3d1a7634945f48d2684f309e465681d5195d09e61178cb084ef1bbc5d1425b9a2e07f468c4251847a092c681423d84a2096c11e8233045e334c66a8ccd1982330c65e8cb1021a32ba12dc24919c509461238cf08497092c124824519c9092e1238cf28493336c0018cdc848f33a40eb8cea848b084411e8cd6842308c41088cc6846308d41188cb6846b08fc11a8ca8847f08fc122906320c2320a122c00b192108fe1078c9e847b08441198cc4842308c41088cb4846308d41188ca6846b08d411e906120be320211ec00b191d08d61078c9c846708441178cb2842308c41088ca4846308c4119905f20ba31fa119c00b191908c61078c9a845f0844651822f0462416c82c8c7a8463002c644422f841e325a108c211045e417482d8c7c845f002c64542119932083e5ce8c9480172e646434009801230ac005420d801230a400542098012309c00542078012309400542058012307c0054007801230240054005800a2f3400341ff800a2f2c00341fd800a2f240034003800a2f1c003400180022f1400141e580022f0c00141d780022f0400141d580022efc00141d3973e2e6c5dc41c5973a2e645db41c397362e7c5da41b597322e745d941b380162e4c00441b1971e002a0d7cb7b001506b6581800a83572c0400541a995fe002a0d3ca2d00150696514800a834722fc00341a1917a001a0c8c8b9000d062645b8006830f22cc003418590ce002a0c1c863001505ee430800a82f31d5c00341778eaa001a0bac68f000d05ce345800682bf1a1c003413f8cfe001a09ec645000504ee31f8006827318f400341338c72001a098c635000d04be3198006825b18c4003412b8c5e001a089c62d000d04462fb8002821f17d4001410d8be6000a085c0070be20012084c0070bde0012083c0070bd20012082c0030bc20002081c0030bbe0002080c0030bba000207fc0030bb6000207dc5c1001103ce2de800881c3166c00440dd8b32002206cc44f0011032617e8004818f0bec00240c585f20012061c2f7000903061798004817f0bc400240bd85de001205dc2ed000902e615c8000816f0adc000409f856a000204ec2b30001026e158800081330a9c004408b854a0022044c29d0011021e0d98004810b06c40024083835e0012040c1ad000901fe0d5800480f706a40024079834e001203bc1a3000901d60d0800480e705ec000407182ee0002037c0c9000901b6063800480d70314002406981860012033c0c10009019605f800480bb02f4002405181760012026c0b90009012e05b80048093021c000404781060002022c07b000900f603c8004807301dc002403580ea0012019c073000900c60388004805f01bc002402d80da0012015c06b000900a60348004804f00d4000402580660002011c031000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x171e36b8ba08b8707f434845c1932a2eba2dfc001057916f64cb8bae894b12945d845bb83ca05f21cdc39b175d0e7e1cf8bae87430e845d743a5874a2eba228c20508a10e8e1d18bae8b43075c0464115822a2e8208fc11f1741045e08b8ba0823304645d0411d823a2e8219dc33b175900de0ea803683bf077c5d3433986722eb217fc00505fd167e2568bb0895312a45d844a7894e2ec2255c4ab1761076e0ed8ba680fb000c03e4217842e2eaa10cc2191755085610a8baa8437086c5d5459d86862eb21a0c34117590cf619e8bac8b371e2c5d245998f0a2e922cbc20d170d00260048b908b2b1f445d4414382862e8a0a0c1411745154e0eb864c89bf1c045d144d98e122e8a178c70517450b0600485ca8493136426f8bba8087010c5d640d585e203546b88d731ad2359c09a82c101aa35c409a8d671ad235cc38a8ba31aa6355c6a082491a4a03b469342c19742055c5d18d511aae3504124820f9a4a1ad469340d58aa60b046a98d51041e0b046a885950aa603541248d431a520aec274824b056e09e428582b519762f4465e4595858235442a98ba11a7a350406a8248841f34ec6a0820f0491035669280d51a4d117e7a5845f1e9916065d48661167e1cfc3e8457f93d21a94156457d8b1e067411f457781d203940da4573974220dc330835c8ae32e8c14a805b0281159e00485af0b95051e0a38ba28a17142c66742c18582356a203c4072055158e20390288aa70b046ae424b849633ea274c4e91a1515465d580b1052a084a2a7cba9100e1f522a5cad115b2100a2a4cef906b63bea2a3ce31101638ca2a0cf4b13623d3229fc005038914de736827b1cd514d671f8e411c6238cc7128c051c3914c617484ca8a5f0674264432985a20e72151c3291742037c151452b85a22eba294cbab0b1e02a410945259756086c10984c900a2123a031c0630c4e2e8a291ca0d13a114865d78373082e0e9228fc0eb0b6e09ba0f0c1e1174d14660cc8ba68a2f2ce459a8bbc8a232ec459f8b43175e0b44252450f88062ef459a8b28897726b44d48bbc85af198433282c99742047c5e7811a85732eac05882938b1e084a144c7650ed6070a13dc28905262eac42d8ba284b7080c10081b484a31db43b781c2847f14ec25d423d83aa17f211ac96912ca070a0a5cba3053a2f7c0a5421187c60f7c5dd412993aa31ac4e8400b8a1e14441088235048e365c11f82c90572002c11e825104b635e46b38d7b1a4a09ec0948d271a4a35a46b38cf719f203d435d8ba0825333fc68981291a4e34946b48d671a0e342409186e1174504a66908d0f1a3e34d46a481291abd0ae615c8d2f05ae04d46a242c985ae04d41648d491ac2002c6bd451184623702287cdc31ba10bce1188dbe848f0bcc28782c11ac2091c1648d4a8a1f35dc1608d5b1aa2354c6ba8d6917e6359a160c2471a8e351413d8249846634aa123c233057234c2119c2c10a1e144412382490a1608ca288c24b19f9143e2748d0c8a17142c5d18ccb0c4e3332285cccb00c63332283ce79000e39ea282ceb3000a3ad2281cec111c63b0a280c50117463e1c2248f848a033e145138f8689f72e9427d8bb11ffa2ba47ff44fb9ffa11ec7ff4407880e409c2519024880f101c5d844f9a08e083482442d5a09e002482842c9857234d416a84e904a2344215cc2c909f2092c15c44f989d2343a125ccf7175233e41258097174113d675382eb1d49084e1098baa89e70ebc0e188d513a113c65d88453072913be5d48b3d09d71cf43e844e99a0e02cc68441dd9ace35a4392872303a507667798f071e123be477d8eed18323b9203bcba703b201dc0ee44e783a607f40e244e580020c2416282bc89c71f5c5d444dd8d2a18142fe44cd92de195432644c78d261a540e144bf8f9e2ea225ec37106ce0712110cbab0436084c05481c5044a08845dd42a1870e0a8210ec21d175512ee17484c0897328fc52081c289671e1c5d244a3969e2ea2063cbad068609f45d884ad094a031c04081c4893f02f40e2449d8336084a24ac8d711ba070a031c063174d124e5d88457094e123e26984d50389122606b80db036912164c98bae89032b5456f8bb105a20cea23fcfdb152a3f7223ec9bb137a074a22dc45b14862ec223dc51f175911e617084d308ef132c5fb84c488eb283450b8bbc88db25f435b89d088d71e643cf8bbc875f25f41d7403b80762eb2230c69f12fa274a203d025204e101c5a08bae88bf26e44da81d2889f2a5c54c8bbc889b293452581c2889737a46fd4443943227720a4c1491745100e5ab8402887f2e9c0f18bf706d5081e8088207202510d65d1828502950fee14183fa88673d2c1f38f4c828b052c5d140b597462f740a240b3816602d45d144319e3a3cca217cf93040a3e5220fd031083d10965d1828b0289108e4008baa880b101481d441f880a40e220ac415175d05de5d2878702ee1e1220cc6930c9910561d08c0f0745104e7ed84d71fb9101e812856f204d101681a8209206d0fde4bc83f688072d845de43fb83f2098a1fbc9770385078e0f18ba687eb1a6450c89d482e705cc0bc81d287e32d545af8bbc879f12a460784aa879725f43e1869f0c990f062638c1509910efe4b98a1113b50ebe4bd81c2873308242d04397860e0c040da4097812e19945d7439597621294256808109a6)) (q (ReplayFast.packedGroup 6 0x23e04785a08dcb3d647b646e39d2a086474b46e1851606f413146dd95a22b645de46db9f7e3f4c7f346d9a00e14f480446d78c8e181c202860b056a107c17d46d5899e2eea369c80703a51b1640385c28d870a345dd46c19c1e389235fcbbb02a609c408d46bd8e6e165235dc4cf0a4e1322353c6530aa51a6e33b85528d2b09c413f836e8aa32eac2c7819d0aa11a265d180eb050a0502251cb5109462eba169c3610d110abe41a868d1061086615782d3175d085e10b8bf504311a4e57b80088353294c14082510479069e0d381a917791a4605980ad09bd06b617589a507a106a60d481ad158505c65d782cf07c20e920b7c17102de2eea347c43d01a61042346c7670ec6070a345c45908ae06d2344c19d0b1e15f449c893505d614f42604687867a30341a046858e76175a341c8350d031da44184175975e197c2ec81750b7919fe2118c4d0ba519f62518569165119c60198039023907b60f381ed06d919b61228ba0843b2eac10d8be3043919a616185be8ccf0b9c2df4665906207e44298baa8cc70b1c2df4197832e16ea238c47108de06d22b7c0eb087a1042251c4a30ade2ec232ec03f038200da32cc6a90aa5193e47089d08c9b2eb44f5842b175d0abe1578bac8c973d647ad84331e7e3c84795464989a215e4265411f9742047c5ec81188c57163c0cd84c08c07025408d44e99fbe13a22fecfb71f950c6e7d38f7b063517ee7a88f64856f0adc7a045f99e4e3d022fbcf271e7517d677f8f148be73b5477445079daa3bba281c5070a0514de71b8e4a8a5738dc72845059c16388227ace0b1c4d0bf617e8dfa8633371c6ee42318462375a17bcdc71bad0ade15b86031e510ade15b85fd1e2d0ade15b85371e010ade15b85051dd50ade27a82b705ee0c6474e44f589ea3b5a15bc4fb056e17ec73144fb89f217e472644f989ce17dc71c44e7883217d47114419883217cc706441985fa14ac6fe42fd85ea0bf46f542f584620bd46ec423185da08c46e4408d83ae035c04981f701190d9e1b8894d12ae0d9c273440792f2194c0eb87b90cee106218bcb830c5508ce119831684f308cc6ab827909f635ba176c23305da13e46ac4207840e101a304c609080d1836103860c8c8f182430646459fb23fb2321cfd71fd919067ec8fea8c7f3f5c7f5463d9f5e3f1231dcfaf1f8518e67b8831e8c6f3d247af46359e8e3d7a319cf491eb918c67a38f5c8c5f3c7479a462d9e3e3cca314cef51e15189e77b8f0a8c473bd4786461b9dee3c3230cc3131dc10a6e72b829a8c2f396414d46159c5e390a309ce2f1c8918467018e168017002c6f943179aae0bb2119c317046634b218bcd291a850b5681f82d485f740f416a42f3a07e410a15ad03d2085035606a8dde801703540058de0848f0ad46e540d58c220bcc18b82fb01aa091c6ca4611856a373a307c2b51b990b5682082d4880b40cc2024407a046101a306d021080d158e80f85628c1740742b142079ff6081a304cff9040d142e7fb850a8c0f3fd428544e99fe613a2280cff109d10c7e7c1831e863b3e0418e442f9efe10bc2808f8c885f10bc7cd46039e2617f677e85379dce141627a8ed286273a8c18943059d420c1217cce9f05f1140e74d82f689eb0c6428185051d3213d475445058a0a3ada281c5031d890a6e734829a85df399c17742bb9cca0aea283ce61056d0c662fd83190a0e397c29b8e6e8a0f141c73e45fb9c9217e671a85f79c3e17d670485f39bf214ae6f382fd9baa0bd61188dc485db35b413c423189f608c417e82f51b1e35ac1764231846236e227dcd5509f334a469f424b997a092a190ccbb04950b5619082d509f2413216ac2d520a90c8619084fb09f2412a27dc2d520a5081e103900f09f64012103c2072031142e285900d09f6400a285c207202d13a6274900b09f64002274c20720290c7e18f85011f210c7e2178f9e863b0c742808f8e863b10bc7ce431b863614047c5431b885e3e62189c313063613d4758431b8a0a3afa189c5031d990c16182831309ea3aba189c5051d790c162818eca85f30be418284f51d590c162828eba85f3140c76442f785ee0be427a8eaa85f3141475c42f78a063b1a14dc29b05ee14dc73b42f78a0e3a12177c31f05de14dc73a42ef8a0e3a0a15dc31d057614dc73942bb8a0e3a0215bc31b056e14dc73842b78a0e39fa15ac2b5062603546c982f8856b08c46de427984f20c1417b82ef1b2109e61188dba84970aec274824b056e09e415a850a893f184c0218ba088933ddc7ba84491eea10ac7bb444993d62eba1a1ca2708922e8a15ec001175a0d0c13e849f0579137614484950386189426e44ad967a2ec45a18b3f0a5612b2298c5830a61144659e8510899b075c26645f183aa13722f7c1d7015e02322f6c001058a115c15e45eb83ae024c1bc808c82fb07940db819902f917a60eb84188bcf2d8c5b38b69070a2eaa1e5c1d7079517961eb8c1507b10f561ed8bdf07a9178e5d086d7186e0d122f0c9d3188a276a132c26517f609a22efcba90fb230e43eb40b5816a05221e7c3cf1761032e0fe80ca8bbb1ffc5d545db8ff62eaa2ecc7d51751175e3e98ba88bab1f645d445d38ffa2eaa2e8c7f91755173e00388688b9b1e345d2439d873a2eba2e2c20916fd083610685c48237046c5d045cb8daa2e822e4c6d31741) (q (ReplayFast.packedGroup 6 0x218e1548c41077d1c1e4ed8c4113a1121659f848488570cdc383438392ea19e42a942c387060b0c180842a90bb00fc42e4861807e0cea124c15302aa092419b45359c8214d470d8e2484d709ac5f3826290bf039c01b485d836a122401b47498c0a08f2388c7490e22074a42dc967109727a44e9449d9756163c24e484781c6211a3eace310faa38ca01ac035007a0452194c64d13d22eb41948bae8e7f1cfc5d24847815a1682421c0cd019e06d2399cb3f0e6520fe3f88fbe90730ba41ea482f98160e82416c52d098120a629684c8904f1ae435b81c2828705045f2814283032ea40c08ba5106a165210cc219175920965d783a517b20e7a411c2cf03891cce5d7882305a21ccc5d84823975e10a41d248218c9a274a02ac05501691f0641b86610b9519b63e0866c901f203c5d3481f80060fac0e2481d866e052a40dc199098120660c08ba5175220d43d98817967e165240ac0810989204e1548a1111b613ca0efcba703be2f4c0f0481197420104214811c901f014c406c295051d0a7614e804d02811e467728f051da217ca0fdc79103f62eaa08ccba3029e029c0a34117822e019408c480781620f42400c2d117611ffe5d682d10a2a0cea3fecba305e230ec26c459d975a0b2c2ce47fb82a605545dd418f831e16ea3fcc37505ce19a23c6c0c903891d4e5d2873d15aa1662381c8d908fd1b667e3863f0c8e10147e98fe70c0e182c20f878c8daf10a45d64645826a0bb43c38d508c732ebc1cd8c1b073911fe50c86b113a107fe0ff81d2864311fc190875288ff2ec41908fd50c8a11fc36b460f86421c0a304c3210dad140e19086088893112431c431b8db2112418d44e9864213a2280c3210a0110be224842e85330a6430744f98dc6140a17cc6e305f1092e14c824b09f23942182c6e3060918663718618848f0a6412340d585320352273c2990496139a118c24b053208c227dc299049613ea3fbc24b053213e472542fd8532092c17e42f58532092c17a42ed8532092c17641358532092c09a44198532092c20c8e268c23002c30842b785321b8c12582b68c8f0c8432342078642081a306c3210c19142e190850a8c0f0c84303463d8db218f231dc6d90c750c76224831c863f11247b9831e8fe71b647d547f18db23eb234ec69d0d420a020cdc19b0b7513de27b847b15851fb6355897d13a11fae17383d08fcf06dc0dd81b48fcb2ebc168841706e60e723f0cba101be046e5d0841d02351f765d881c5091e0b3425347db833a086a3ecc26b17de09b23ebc5351c0a383a3eac821103a074a3e9c96d12de070a3e7c52d03320a3a3e6cba301a6051a3e5cbaf06e60db420a43679df20d9c77d47c79742107401f8116890b27a424243ed975a00fc34343e987d20fb45dd47c5975a0d6402083408f83025c5d447bd86120c3c0da47bb8f7e2eaa3d6cbaf083610523d3c3ab075a084a38acd690e2a359a2ebcbaf1e4610cc2eb47a39756163c0ce821488ff3f9c7f4847f1f8e3f3a3d0cba50c0a21042cc479b84960a646e982fc86af27a435189d286ab0d541ab8bba8f33236c3cbca1113b9187e30f860104791e565d38283033a07823c9c4050c16107c3c647918f5a2ea233ac8351751002e14c8dc30cea002a36ccfa114ad0a665d2829917510c8636c8ba684972e94125849f06411b8e3718bac889311245d6478f82722e823c6d04505a919d612380d48a7b1aac33a855283e714f42968ac280b307cc02c843e8f171cac0b881c48f130b841f083d48f0f35a40ab8d668f0b016c50c8ba2827b106c208410f827a043c0e147838d561abc0e1478192e61cee5b38b28848b091433083a28d0b2d9c2c883da890b198424245c1848a198420a4189834206242e0404f8e7630d4342403b8076013c01b477d8a5a14322f4c6750bd11a165d488050d091cee5d488050e76138a3bcc47b17611dde23d8ba505122b0a3b8c2c708551d965d3805f174e14ec0ce81bb051d05e62ca81790bb11af65d488410d7910ae17285be827304e42158bac827328045d74133827204cc2e44761891e0f02051c0a3011d15d62ba87608ec7202c11947618ac2157a3afc28b17451d7626084c905c202140e2475b8b0a157a3acc0ab01191d5e59f85d88eab0eac1d484768ea73f5432286d708263f9a3a8c30f06121c223a7cfcf1fc51d366f181f31bc91d2e0c984d507811d2671888111c651d1e6e982f68e73147439c47458ad60e623a1cba9100e197c1194741975220f440185de8e7315b410645d79e5609e679f8f5484672ea42eb8c470bb104d6119813504f11cd624786f28e672cf45d447319db23bb2396cde30f2a379208dc11b0062045a395cbaf012a0f9420a47299e960fbc7a645938b2616145944727898a304c26447259f763f3a390cba30162050238cc5910b062ca238bce071c1d1c4e14582668e2338c44098e3288fb3d2c23e8f4c8e1f0b9c260470b8a7a2e9a384c1f503ee06d2383c0a501951c1639781c284eb2ea440282748e073f1c209863f1fa63f9c36b47018de21b5626886d480472bd40ce853d0982026c0da802700460a3a37fc27304e22eea375c8030dd51bf604b8661022d09d65d4827509c61cdc5d246f79ad2359c0b3816d03891bce17384768ddb1bb45d146f1851a1bbe29c82c08ddb0a2c0a046eb90122ef2373cf431eb1) (ReplayFast.packedGroup 6 0x1c0c46c89d508da237c4bd82510c4a08f402186d10229245e5d880d11746037c48d86b301a2037c48b8ba2923710541bd87029233066c054817f0389245e50c88d90251082e46c847e81ef010c08a40f581ea1acc06f80d117460dec43d40f581be03445d186b301ea259c43d40f5841603dc07a8415176228f2489c063051d1eee1bd89670745082e52b8ba512261eec03680d11746095c126825d0d662ea401c8bab12320ec4105802b122e131452449199756084c0ce8ba6922f032404381c48073214c3d28682805700ac01c843e92272e940688ba304ae09343598ba71222214c5d487b30d0524465d5819d04391eee5d280d117461acc2c787bb1756214c3418ba8921f259c45447bb8b1e1eea486c5fb1dc914d68168591205d07b6715853483d307b40f482108457202c1158baa8e0b181438241738b2a05cc2ec47d79bea07ec6fb46c79756387471487d685e30bc4363823c921700e40e24907907e3f4a46ac8d511b6070a430c42910c1241601f8480920717cc480c53709f1127e24f8ba48c8b02bc1bc808c85eb38c41138e3285db03b45d18d530f0e0bd2107c0ed05da1912076cd251a4e083c0768ba29187384471288c291ff1ddc77847b18f5e1ec40e142ed85da04d438a8d5291fb1dc421c862c903711c4174881a91f711c40be43ef814e0fba1e5c0b301620f2c5d548f7976207141678394900f163c403482390460db447b81c491f30f9405385e491ef123c17f48f59df212f477d48f3857638ec72748f19df207fc77d43fd8d6a19341fe82ac87df0fbc2f248ef86ea06d2476c083038923ae1bb88e491d31e0c43d43d387a2306c1e948e78bae220a472c36d0f120f5c05381c4890b12145d741798a9e05e2034c39d00d20e9215dc71b057513e638d84f885df1c6c17746178e36185a14dc71b0535237e06f86e290e31a6443848d7975e07141b682cb0745234e24e81f5175523465d8868b091e0f3a3c2c66d0aa61ee45d442d985b216fa1fac64d11b20fd42f08ba112ce10a45d7405f80c6017c3c28934919f0a0c13140e981d2016c01b407985d214c403c84c086f70dec4b58bae8db70f6c02e83d08c5b105c1b984108c133b6477981d90c363c6c3168f2f0c623d0c2248f590c7e228436d8608919b1a5c41b88308e2f38fc29a85470e2d232e5d1806102952326001848e918f1efc5b08b288f3b378c3ce8de4918b3be44ab8efa918738f4702850491833ec47dd473f8e7e2ea245fcba90cae1ee42ca4813820203fc35c8812917b00140e940818102167a45dc19d105920560ca88149173238445c47b78f6e1ee40e143bf91b20efa45cc6af0c2922de46c82a68e3b14ec1c2447b88f62ec456a8ba48e37397439c8e5a81ab03546e98dda8d5b3c44787837b12d62eba14fc69f053d02fe38d871d03a502ee05d80bf07450b6e16d85be870b16141c246a98d521ab40e148b5977a20245a285d891672ea459f87ab046522565d1843d050d212e11f853b05d230842614845975a105c168827c8fe700ac01c81da88c7096c23185ba8fe33f9c7a18fd31eb2228441f4235846a212a3e7c37710ea212c5d7400996da00220bcc17903a51b8e35a83af13a11a0642986970d0118f634b88308be33d547ab85411e6e17da0f8c37b12ce2eba081c1030be107a60f481f106d918564b98a1513a117c614485f08c2718543098e311c6638a470e8c051c3518ee35486ad050116662cc8bb0863f0c7c31e42f9863e18ea15dc2bb05f1035606a8df08c7b1fc431e442f8fe23f02189c42f1ea23daa182c3050dc60c4c77147b5860a3b7a3bbc3051db910be21787f2863b3dbc18e477181de225235ac0ed0d6a2e8a39ccba5108a2ea2359c0ed0d662e8a332c7b50ed220d4332442b803e10aa399c5150eed05d60ba8ba8862b0c541be87708d0f128c39941b983721f3a027c04f175106b62c881ac8cb31ec432b86588cbb0c4432e466388ae0b9c331452f8b0a14ba161c46f0585139618584690ff107fe4a684bd12ae07fa1c5c1f701de0e2c2f74427884e1ce21c3c457070e0b9c27246798d0e2eb218cc2990631195632a86790795180e3018ba091632e8c052814687071ea41c148af91c2237c0e148ad8a3a146c5dd48a9967e2ca2453cb6716512296397859491472ea4330884109dd22867b6831c913f017c01b489d974200fc08e489b91c20a0244cc49f0c0a047244bc961167e1cee3d5873a912b03c40da489381be04823a9cba50c0a1d4a2ccc4a70b3e1cfc23d85988eb707e43ad4891830e074a232c11d17ce0452231c46308ca06d225fcba9097e16521c1c6570705223e2208410911b0414080844c81cf038c07381b491172e8c0a38bd302911126224863a91133b4476c488793d22eba442cf5511071fcc7b4842e9103378c2358de490ff2e8c0308424878b0f1479b4217842e2eaa43ec8531061057600f801d1ad2359c37b815d17421c545d1487b91b228644e846e59e861b9418e487991b21c1a2fdcef918323bea18dc5fb06350ef61de8f3690ef1cb41b3487592d60ddc5d748738d721adc2264871943221be4f489dc8e47055c3918ba08947128c5d4486d8f5219e4353486b8d3e194c3d48382897f314425f41658daa05940b5848e90d303140e248679756386c2a388659c4a38ea322cba11a7a191236dc7f10db5)))) (q (q (ReplayFast.packedGroup 6 0x23142f987d512010c86776849b10423d0c19047579e8a3d62349c053091d1a0617584768aef02c444545718aee15c21e8cfe307a1158e5b7869288c7053c0a981510ac5004e009800f1035005600a801308c518be100801311f5185e41d8680820b03fc08243058c2e0c1214dc29b0609186630b8618880b0a6c30c42f3880a0bca15ac40505691246248862e893b1244798449b89223cba06ac0d509390bbe72a82ee832337bc24d4097975216842f580970eae2eba0bac19102e923f618188fc92db08cc5d240e581ca2e8a4b4c9670b9121864308bac820703fc081442b803a10aa4a4c969129117a632985e8862b115c18a41b983722e9a331c3750cc517c62f885d69187014c03e44f992da13e237bcba30ff61f3202acba302a2015205fcd691ace02fc37b46118c2213e207cc4491eb203e210dc21300a2086a15dce3b0a5503ce07988c28497092c15d47c18f822e82242c8ab090925c634f86a3038521e6508887892df112c27a496d9c0a1842127c24f04b2084a13cc2790639136678284d892bf018c21f4957866e222a208c5b708211b2641f86c890d30d0c094456382aa2ec422a85650729140676c895681e7257c71d40dd81e603745dd43db90d20f6a20fcd6902c2359a1e8c2070a0210142b182f3083e0b5211ac44507a10416082823492d7277c50689da92cb026c0da48b5916a2ea24afc5471c3902fe00280be92b7050c5d1492992522e8a4acce311c661e561138794828702c414a814292a310bc7e9441188720c0c20842b380c60aca3c8cef912a23bea356cef91df6231435641318262172a2fdc4d90bf61e424abceed10411e9e3d38ba292a71ddc29a494f82d20592190cf591e56228479f831f110a0c824a5ce5305dd03be07882a101dd1fae2c181b506661faa434c6db008a21a23b8cded093503be07787710ccf1ef433343d187220f424a4c6570f51208678184d886772464410833a846b1a7c11a47a98f5214f24a3c35305fd0f4605683d0928b112c7084943889614124a0c5011207158c20f45f5920617d229bc53709f224fe2f988f10be924de78184d91e5503de70880f6926700140ee40f79c36219c71280f6925f393c15d478d87b61b6c3c640f9914218fc41f8fd31fce181c07c46a9816215c227dc4fb09f1039607280ad0281182e41388b68be33cb479f85f10c163d5232ec0a71115033e02d80cf0cb9187635481c30c4a08f218bc3170c3924b639b85de88230e2420e80df082124a60588142924f209c4e94925942223644ed4923906a2ea2490cb4b168a2ef248fc1c30cef19dc32c491d8be617d248dc0df01a21ad443d8ba292332eb420e833a922f050c5d14793869a1e4a242c495090913ae5d48b4d09d51af6718822b1c6505d65d488410d7a05d40e948c1915e216a40fcb33165120561c4841d0d1d1fde1418baa8d031efc34047d783aa137210cc59f0952128c10c47cf87121f3a3d3c7fb02951e6e39e84be826304c41ae479793d2172a3cac22b03890fae7a583eb1e99066e4ae819a8f2711d44ee447d9e963d34394881f08f91c6e50a89dc8db307f40e945c991b221c2095c12b0b911b4e49b8c33127517a63d485e88d5b25340e9460f84fe099a305c4331e411826305841e8acb15842b28bba8a6b1ab429a8608864314d421783210c1e2302368c5350db103b63eb80ed0f351b2629a860e8beb1ab42fa424b81da1f5c125462f8d5a18ba218c6ad0861139e07687d709cd08c6076823089f703b43eb84fa8c2303b43eb87f685fb03b43eb82fc826b03b409a444b8fae112a20cc7d701da10622dfc7d70c21002e3eb800b1c06386215bc6ad0fae03b438d82b6880b14d4202441f8a6a107a26cc6ad1e3112763eb8e0089371f5c6ff44918d5a3c6a0cdc8d903351216510837b8c4a24c20b9c19102e50bc640286d2859b1a944e942198e7e16520c6c18d0b75066e4f486a50f2d0456352883081f314d43068792800f001c5dd40f79c7a381c2824001800228f207ac58f117500060688ba301be1acc000864d006b286446c89d480471f5c0768dc305f9000601a8bb10002037c33680d701b61a2c0688ba304ae2ea43d98ba702fa06043818b10800303d406f803501f2035c06d80d11746093412e86b309122eb43368bb10d162e9c173800114321c0c46c846d06f6259c12885bf17520cfc3d980f717622ea45d7872b11b22e9401c8bab0b1e008c3998a49067211e40228bb1038a123c40a83ce81ef10fc5d28063007220d45d5858f00462b0c58881a90efe165207acbb101ea2ea4359825d04ae036c0688ba31762035c34580350cda2e943d98bb100722eac0cd849b030212442568bac81eb12241628bac806b2ec401a80f70432035c06d868b01ea03445d18257049a090c12e86b312ce2eb416882c5059a12245d48ba5090a00e408a8bab093a010448c40f7976200d45d782d1175900d636884890002037c12b82611762245c07a80d117460934121825d0d66286438188d913aa0dec4b3897d073a2ebc12883e10ada0f7c07b82f110a62eac5d3819d0f4e084c37880b303d210fc3ca80630a4e07cc26c822108f61b2401a802906710bc63598ba90f661a0c5d240f791b22e8c50c858f17560a04429862505e203dc11e48df8a0a14ae29582ba8da3079407a80d11746037c12186b31432) (ReplayFast.packedGroup 6 0x8f219ecbad126224f411e835b0679136641084d9129a3be22b9c70b126104c65d78ba10d4a27a441b8661026215ca335cbad061a26b21a2c49f0689194613d885303c200b4294875c8aa719443358552859b0e94412864d082e0b345d0462f887a18b218bc0d51b86091a158cba100860ac204fc09f138d092e150831681e703cc12542fd84a21d32079c2fd01e517ce008889e8bdb0bf44e1448581fe12122eec91f174d005600780148aef214c2f940cd860217b2047c0cd011d035e04a878e81470e4410180d7014514f64be853c88472eac21185dc8a2309ec37c43dd92c619da1ebc00f0c5d089e00d801703b10326010801d03b1022e3368b3f0f561d8a043c27b10a6084a01cc58f149200e45d88a3c8073021c2078409081a2e9c4f28bad061e0c2404586b1033a10041fc8a5714a6295447686bb174a032435880af175200e4141821281931ef40648ba90ed21ac45d3819d0f6620d414181b702fa1bc41378227052614a40bf80890166071401583d7008209cc1ee866d023a194c26e43dd8f66060440c87750d0d0f5e5d0817309b9089e3d982a510a608ec10e417392fa1a9a064c8530f7e2e943418ba881170674467826505061f9c39c8ba503ae02bc2d08293043e19b45d4880b0f56025c2ea8ba10e5e13745294087975a0c244f28ba708021034204840f174605cc2bb80b1052a0504043840f08022e9c5d1829501620504031857702e62eb41818309061e279420488e3147a2ec42c789ed00d6022c524819d0526123c3df8a5711da0f0423b81c50e16074429c82eb044a01fc1138ba91262065c1eb81b501b21684456866d0a2225b2043c8cf0fce07440e685a1149201942c789b70192071404383c114ad032617084c301920f724f6cba3016226da4f2c9e5061e2eb24f2c70906122eb2354c6a917451b265d88fb30d9115de2bb8ba282e72e8c14a817291db163c23c4895974e0a0c01645878b22161c48740b98a2e2ca2039c0b9004e01ca0b9cba301622252098c13102e5212628a827c8eeb08445d747738ee61dd42e5459783c200b447642d99092165a15fc2bf05b1012e033804b04292786037805d04290cf624f833c929f2ec433680950a9f123c10c404f97522cf402741658a9e2ea20b1c165129e058c24749d997461104030829c9397053c30149c9975e106c049839c8a9f196c2a7448595ea12124e3c2c701360af2016c1e1005a0a3a4e2c6b1143204a24e0c48f08ed1f0e63b8ac287430f941d047798126211a30ec4030aa113ce34b861d0c0a13ca30ec9c111aa25ec30e467f975e10a402088d68bfb315c3f484e28bdb0b942f645e397561bac3d2867e8b8f2ba43bc44218bc60d142e3866d08420e722cec343087a275229ec7c30a7902f605e859c828f2e8c0aa8437028d0b7e16f81c489d317f427449c381e624ba1ebc34314220f5a2edc1c5091e176a441cf571105270646a847e937f135c23b4217975602c410b46758cda19d42ca49b983d2078a40bc8171751210e5d18843036a016c0a549b7833a0a5410f476f80c624c23b6c7030eda1dbc1d7457f92ce15fa03ac0750389023e050808e82932e8c0a78148936b01a406349b38856088c1148bba913f1f9c44f482f975e20bc1cf47179c1e1b1c71587168f372ea4420879a86bb2e8433089e906b926c650888d9115624c24d7cba10dfe047a1eac37505ce0f523c7c3e5014e053c06543a785a20e9a3a6c4950c391b6e21c82e90db503ce10782991bb61dc4708841901e62ea2234c2e708d203d232ecba3029e1972308ce1d0c211086210878e83b3378c6f28ba70e9a076237cc0b30df2050203ac07500f6077a4d6cbad082e1ffa4d5c36d104926a62d485b11775229628b88a485bf123c16f84ca85272eac0ce82928e37257438d40818102129228fc28b0a3d266e13d899a934f1ac401c49a5815e26624d1c4310c610d4e16f835306a11b0e13f86c282c30584247467b8cf62eaa4bfc6ff04dd1cde39b897e93431ecc59f88c48c7b20ec31e48a78f7e229a414c19d105122a60ea82808c6f06f42dc850c83b307ac0e2418b8f6622a207cced903b23bcc24d861b1e86124431b80f8802b05fc0c58014933f01ec255499d838a0c8c02b8350923f0a541c943838d6e0e0a3a7cfc708261d3a452c5c517791ebe3d788a4866b0cd448f499b833e0a3a494cdc30e8d01e62c180788c3f2e8c03082951251176e0c988288ba317442ed8c551755070e30f81c293332eac2c28997833a084a3edcbab0b0a1f6a432c865125d1d1e18c87470321004e2c18012932b064c26a872692532e8c222892885f7381470782fb175123165948c788e232e8c0a788b08ce719cc5d446239dca18a43118ef91df62314778894d0eee1c44333ce3b05dd0c5e33381b485670c5c15940e597460a2c072467f8cfe2eaa4c9c2ef12a50bb65d08d3d05d926467838490931b3c842fb498b9202151c5d44989800a0bc24c3ce0f10cd0bce776893685ab0bcc16a4985906e04520a4c0a70291110e358844293073d5418e45f18be20c724c0c7b51de1108e61e842292ff1e9417885de8ce7198441b84be85f713d407942b5856a0bea32fc867125d170e32f86730b8525de181888e91f704d417b481b9e0e126a190cef11e0e124431883208a3f096c28f45f38f4a233226cc82109b2)) (q (ReplayFast.packedGroup 6 0x94471826104ba095c12686b304862ea441b8443175e3c8c2138a491f8e104c02c84a30ad2406c70287b31c26184c0508f370866008c359825704ba098407788e3081e2e8c06880eb1752110c5d78a4900b215a405084331e6e406c7918ba11ec234ec6a98ed1049a013c0cc8ba6809f04d414c80d50016381470986130f66128c2098fc7106e16ec15c8ba51b861cfc24684a10e8e138c1e08fb3174e374c38b852d05ee18643418fef08961f8c07b80b880470e5c0da833f1dca026c05b8fef174e374c49485511c1e1c5c0b28619009e04d414c80d500163814709861312521c5c30c8e0f1ba62e9c7f784331e6e104c0ce819310ce0bbc3bb8a3d1f6614d42d080231ace057420f8123024e09dc0e2404f809e2e9c0928123024e0a3c0f183d90a7207a2027cd6700460bec27a82ef0c461ddc0278ba70b1e201c1ea8137088e26e2027c5a11db214d41908fb3009e1ab205cc5a11325028647182a880b30164359825704ba098407788e3175a103c5d180d101d62ea42218baf14922e8469d80e31aa63b4412681b1174a1ecc35986830ed220dc47180a1067e13fc0f28519057216ec33b884d10aa1cfc37183af174e078450689d313e602e43cf8ad10b3502866e187b30d661a0c80d84131f8e2ebc16888371ec204d44718fef147a3ecc252859f0e7e2e9c6e982f70896028425784b10552154407c87e301620f4c1a189d11622138a050cfc72036104c5d78f61026a238c3598dd305ee112c05082c1174e1ecc35986830ed206743f78895051e123c09b82a911f219dc0f886a705010b0615480f883631f3c1fe40f9826a0a6406a87471c2a38440f680f705de1ddc00586130c323cdc2d080f8814315445d340598d66095c07788e3175a103c5d180d101d62ea45d08837182e2e9423d87691586016439f87a10b3606ac05088370f662c4c14086530fa102863d98a5505021a0c1d784610362060c4f189f301722e9a02cc6b304c203bc0128ed1081e354c5d180e301a22e8469d80eb1ec22ea4121825d11c62eb42218baf1e46292460b8fef08f62e943b48ac30e1602841958327065a109c1688837049a28f452a84a709aa01645d780e3004a097412b824d09320d0c5d780e3004a098412e824d0a3212d425b81b5058202dc50883a50f1a2e9c0f4802b118512662dd81b5016e0e94016836c80b311b44e886e303e218141d284b303520db402c8ba68173187405c40a1882615a424c8483203638147d987b309e604d414c80d50016370c3a38e150c261c5c30c8e0f174a3f1c4b98f3708660f045d38dd3033a0bdc433844b05de02844a944f38cfa164426484cb0a322592221c85b1741103e077840f11c600045d08ba508fe25ec50c87ed0d1a13cc52a43fd8ad20d7a077ca4908263b445d680ef1aa604d414c80d50016110c5d783fd1c0a384c309856917521ecc5d180d1174220dc80d84a301d63d8469d826104ba095c12686b31f8e23644318f370cc6039c5d286831b8614643a385bb0572383c38b873f094218642718fb3174e374c3f1865105ee219c7f7844b05de16843bb80f8831f05fc0c743fd949203bc6a981350532035400586b304ae09745d180eb0a5603445d088d910c6110c5d7866301ce2eb45d2883b1b861d1c70a86130ed2104c7e382d11da23cdc80d8f611a7609845d38dd30aa205f417b87bf0e7e38144188717147a18647d986511fde112c17d82ef0eee03e42d087e309c61754336863907fa2c42225c0ed08961a6e0ae872d12660762328c5150ef914ae2218baf04c2095c1bb835e868300cc1a043f794aa0a041fb869a81df23640778769174903be5d28443175e00045d0824d04ae097429580f1175a2954529876d0f92292416886170c7a2eac5d3819d01de163c4768529031a19440e281f308f621123b6c4dd174914ae5d087030eda28644be8a5509e62e921f9cbaf0ad60fcc1cd452185a214820b8cbaf06e605c2079c0ed1c0a1414107874705f62ea429580f30d7a1f5400281d88f5f1ebc5d4468189461c62221c6811742110c5d180eb0afd110e3408967174227a446c8442854b213c152493997560674292468181be03445d184e191b227120c6c17f0319136e470823c8493092426d84e10ff50e865d7809507410d8649c83610d0126964d28baa930f0a2c0de80d104e609ba400cbaf09462cf4400863892db3bb426cc82109b23bea2e1c6bd0b85258e471830d08fd17765d381c100b6177207ccbaf1e4610cc07c494d81a61acc4e8435f8b060d7a485c1990781170e2a387d51756000c17a81c4868f0bc41a385c303a517ce042890a81b7036c01f85f2923f2e9c0f08bd703c508563b487c2809b0134035c06b04291b6639686d903b1244e5d38539033a1fca43ec7bf10f9237e12d855e91b71fb4140426d845e1da45d3828304d908360fc8ba91c0a261a07dc273041903865d48b3f0cc21762044c08901c203ec5dd48a78b2e064c0e2489f975e106c3e5481997620b3c26982188b432ea470280a19756386c2a388de8123024405085a08f1f128c2b488a68eeb2bbc57b86ea8ec7114c296874b174611e42ed83370ec3014c0a546858cfa0b843424637861a18da3a6c4470acd1cbe229876087f71f9c1fd46018c021be6310823c8cf703241b344df974609ec141867b09bd19de46d86051226) (q (ReplayFast.packedGroup 6 0x20f6484891513a920ee429821a81972eac054822b009a032a1d2cbaf05a215a41d2439f975e0b442b4839c848b20dc1cf824509461762419c0b30dd920be288805b174d065642a884d1241051626a8455032a161426240a5974602940a781448beb193420d89da8a6f2eac14a899686ff0dfc20b8976818b3d2c7a68729018a26f44dd85368b97170c2fa424d82ae09321adc35b0cf10e7e1d28825073e2e843368139106e172a416cb29118a16443b1481f95ea26c240ac45508f120364718343080227421fcc8e30c9a0fe44e94807854a381c38b46cd97460a2c46546118cda1b34308418f831e11e40e24801833220b2328cba3087a255a27cc1bd0ef90c46480804f09f1070618881c10ca11f8e21486e48fb715a446f47d79e5a247476847d586f223ba389c0d10e2516362c6829089df13bc10c43538a760184220835285b706d419282da8fa323d45d6449193221f0424847cf975a071419187a1883a1e823e4c2d1061e218224dc81b09361f064868eec80ab2e8c22080548f7f00cc01481da8e8b036c0da44ed8ec22922112c22509da1d123b0c58f06ea2e9a2f0c9eb083a1782107c5d3133617420afcba302a21d8209fc13f02be17420c8c20f0322374c17b47b581d60a2c13147b19c0a2ea447986f90a8e38744a145378b8614da3d0c0410cf11e7e5d38061051601da3cbcba31aa21c5411847799b8604d233bc8510ced09b6384826c8eef370c282437b975e0dcc3c542358b060ba411a40ff81fe23541bd47718d561b1a3b6c34314221292155c06105550dae0f481e106d6064c029836c8ebb28444ba89d08eb70c943ac474d895630342534747833a0f0217aced1175a206c24d83671dda032417a8ed9128a219209ac1350322374c47d45bf9b860c62297c5bf0a5d0a6e27a86ab0c260a9414d42cd859a2eba24dcf0909351276784849c89233c24248473d9e0e1272257c7b5095d1c8e3da8ef28e3b1ddc25742ef9c7a0bba37cce3d125d0c5e18b8e1480170c5c00540d581aa384a355c0d51c2913d606a800a81db03b427a450581da141218cc0ed1c21083e10783188533083c14c4135826a0c6204fc8a7174d027604e809e824f03fc093465188a61942028c0511755030635580c0864f0dcc19346e5967e20021fec37707f9087620e821c89bf272c5d0429185221d32183c28b09bd036e18380da88cb0de43bc42178b22085a16ec4651741079616e81e485b32b644f982d8802b06dc00a46e38c7621f2242c4851da1050e21e81428dbf128c2c946d992f221b2297c6130a5d0a6e4a5829a8a5f14bc14d4485974a0c5c0058e051c26184c2028619090a1c5a081c8dd02051af601f81bb01d30c3c07444859c8e2ea46e989290ed20a942428e1d1c5238fc02787711bb6370c1234577826a0a62242c135041e354c2bb8d3c820718940814375833a212a152cbab1c36151c152404f8d7a089c3ce804e82630dd4098444d890a1132364cba90cc2205a35ac8a317611ace35d86fe8bc7139c2f146939f6618cc22486e50d910a5e0b18ba717560a5c0ce8913009a123a308c2c9175904ae089812a8bc7262c308453f909a178a20fc065111507760ae841f0a7e0772193c41b064d1a3e25e833889d313a44814677907a173a028cba7050607e40de805084ef1e9441982768247048c49845fb8bf62082331c8d910ea0ddc44389dc886b2e8c0688337086918f635a86a504c5189e10382b48c470b9438e461d974a1cfc49185cc8c3719b411945b3861a16cc28645ff8bfe1be22eacba10d4a1f022d5cc79121d168e0ca84d5098901465d38bab0a5a01422d0cd691ace057439188f08b3729545298abb124d007600e8017175e105c3e5421f974610f406f865c81bb02bc045c08b043d03661ce83a301b20372035cba311620294035418b92c2062a2cac139082e00d22b1c06f00ce0e8a2a9ca53050229543eb453596ae207a0e5c1cb1ba6378c1ea452f8e2e252a165cba10d4a0b2a295c7e7119d13fe01c881482332e8c26984d5066e10f40a581190d2513ce37583210ac512de50c87ec870b0d0c50c8916818325f42a94051974e14bc1c280c100a112d61bb81b504b61de2257c61b0c4e243477844a58b0623aa250ce050e2d0bde10782f68933168c2d58bba88970cdc12482e108ed110e0a780a70299109e5d3819d1019103e010801b13562eba106ce47041a24ba1ecc95d10dd0f566ed8770865b0834177432b91c2040a0c7c459031d0c9e01c868e8643215437540c3975e07141b682e1074a030c23b42fb805a1d740f041e58042006c0f242e388aa1d6a165c79717410b064248bac8553209c15440138a76004a152ce291c7d09de426883084bb10a45d642578f3a1b62126c9e90cc21b7a121c6530a7908762148baf0c9a259c4eb41e586da0b2c4a341b192ce27a44eb413790660a92098c2e30cd104be0118bb11479049e41d8ba90f621cf4329859480a32eac0ce802d0fb6266402888a6824b008c5d88a3c81f320ec07c4123825e24ea07cc769022903de5d3806101df2e9c0cc853b051d02e65d487b309c502de031870b051d02862cb821c81371da431e40238046295a02ccba9175e259c59f8130809f0bd429f87d4804b2ebc1b6882e8047103c6a98135053203540058ba301d63d840688d3b1742038c7688bad01de) (ReplayFast.packedGroup 6 0x14e40f9828b0b8e052c5d682d108c504f65d18a3d17621ecc1308b3f14ae069438c8545102a0a2c0a5815f175a053c19b848f0e9a01ec12f843e82132ebc16787890d02103a010c021003e1f42039c10902161ab200bc01700321f42013ca491742073c5d180d300c610f40a4814317561ecc51e8bb1174a1da437680ad051604640af8565004e02b43d98b3f14ae1c6437987e6804f2ebc1b9841b027a2364287802700e60714250870b09ee2eb429188d08acb2e8c069806302862eac145815f176204643b4843d0f661bb405681490aca2e8c145815f0ed2018c3d9814917622cfc52b871908f207143a588d9037207cc56c8a5514a616744138535118e09dc3c94565975e0dcc20d813d11b2143c0e28193016e2b0c22d8bad08f60f3c291c17f0f79143e5d7837307c21a140b841cf8e0629240318ba1147a143c5d281cf175e2e8c5d8852302221adc140452380462364145825507fa109a117c455102a12820e7c7b31762008c1178ba311b22cfc0d28a570e322054250870b0a4e14e40e784f702962eb40aa815308c60cdc2b282c5002a06ec19988de8a1f1c0c51e8bb10b662e945d188d900460a2c21381110d6e0a02213c76903721ecc03189d10a4624ac50b842715862eac56c82770a1d06965d188d90f66008c3b48b3f121e295452b871914a611e441384a1051627444e981f3034a109c5d582770a9516ce51e8ba1174a29242cecbb100461da45d1806311b2160c52b88150942149c29c81f308f60a2c0a5815f02aa053c0a98337091e10fc2b2899e8adf1cac39745179da20262158c8bd03b1044e08982b089432e8c3a583370a2d0cb635584a106590e862c8847681870e8406142b38fa22472158c10d05660ac2256c4ad1c49153e35b875c8a3314b428a85b28a2f2e8c14580230295050e0a18ba289df25bc3d844ad9b860c6224dcbad06060d643d040778aee1dc45d28dc3063201da20fc0a7083d11461088450868301141a044278686286439044039aa223ec702894286eb1ecc005433591b2218a16fc99505bd0cc6184866886533b641074317976209f42a742f585a215a403442ef8cda0ca2027c8f3009e1ec214fc73f0e99019670e80651755083e768820e81333b6404c424d9c3a2eac76888ff05ea126c39687b11db109164a2869b0631083e107896d0e5a250a107ced1175a3bb44b688210cf6250a0c0c625066904b609681130965050600281788273163c1ba40cd8d1606d428c81810b7502e65d1843d01621a2204cc7230935019670286c100c9002e46c800a80ef38747128bab0cce0bbc0278e05128501963d8804f11e500967028e0e80172e94352800b0dea05cc2a9400b9492002c6e18d53026a0c5c3098ba3174a1a945d6824d175e009403b8a3d17620b440118fef203610cc791827b00c60cc40f889731e6e019412f81bb04aa06dc2a8854701722e8c5d286a500ca09542a88855109a06ec0128063175a01dc198897d03e209345d78a3d17620b44011876904f604e44f989e3019a278c4f9813910aa21345d286a5175a09345d78077147a2ec416887690372100c1908a570502043412283e701321d52066c141015a06e43f3868b08060c841738281021a09141f3829f137e229205cc59d0e42050470d82a5015a1f9c345824b019a3d8441e8ee51df63b4430c862908621a4c40d88ff0cce38947028e0e8133135c4524065804a018c5d288370d4a2eb403b833112f625f451e8bb1004609ec0a58ba3049a2ebc16880b900c620dc5d2802500ee28f45d8802304f6052c21f809900561a945d6833112fa07c45d1824d175e0b443b4813913e6278c107814b005625ec4be8ba305a21c84213870b08b61ccc032420f9756213442a820f05a210dc22381b9177a082452b88ad00c9083e288829d091e06e42018321041e295c1408539021a1664122856d03d102e62ce872102820a745d580ad14ae02e43998281016e24ac0ea81990496275205cc27b00562ec42478063087e0b4425684a90e7e01ec14080b9038a18844c4406580ca0f941afc48f0ea90cc65d18a3d1762008c3b486a504f6049c3908bab109a21540dc82ff13ba2834287851705b10bfe4f989e30a1d06e65778ad1158501de13d8063037a28f45d8807710a60e4c5d54077974a2eb41268baf04f6018c52488370046052c28a82d117461a940de845309ca14b40dc802b00ee18dc1b6886306be07c403281390b3a050414e88e5015a123c0e28c15109206d417f833110bd0d7e5d18127147a0a7447b81c509460d7a032c1f10f761704032848f09dd0d7e38c8478859b15b45dd4127868610f43834025849a018c5d680250b5a169412f8a3d176209ec5d782d10ad20ddc21f81e9059a2c82012cba50d4a2eb41268baf04f6018c0128ba50ed220dc3a984b9147e2cf409340259762009433283fc804b008c51e8ba50ed22e8c0a58a49175e0b442b48377106e160c22a835f102a095421f802b004a1bcc2cc874d0fb6127c03d80e916421db4383402589aa17cc0328024861b0c3420b856e89d73b445d68d53026a2e8c24d881b1db2168418c865e853f0eac1da8140849b1a944f4824d0df6259c4ee424d849a2e94330883709d509365d8827b0d4a27a45d1859d00c6008c0a58511053e09340868280849b27a43528837049a1752424c1b9067d))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc05780a90cb21f9c14082fd03aa010c38481b5019a063c336802b0239020e20e828305261e8c11d870904aa1d4401f803b0dfa1e54119406b80022e8c14a8ba1147a2ec4011815f11b2163c0ce812901060d0c2a8806b0e6a1c2212fc8d912d5094635b86b9050104be5d1829502be23b4058858f014a0e140e285a30e960bac2b9400194922e945d589a704a22e940008027025e2e8c22280610ed21ecc3528023106605cc0d2412f97460004030828b088a2e8448b80ad014e04bc011815f091e2eb45d180610a76036c0f2868b0941094651e8bb084131164485412f974a1da40008bab004e1ecc5d782090c2e09445d1843900c21a74341812f0a2213340d2420984c22eac4d38ba1175e0ba429d87b317460184222828b122e029c097815f091e082412f4261947a2ec212fc90f14ae0e82128c57f175d082622a8530800329245d580270f66000441b8ba50ed2185c51e8ba317620a2c52b869d0d0609dc0118855034a073c3298baf11b206e410481d700462e8c3d98b21027e049c3538155016620bc25280150fd508260f48bad17460dcc21e88f903ae2ec41c382d10fce055424782190b8e07cc3a5836d079617920f4c46112fa0bfa0e7cb3f0f661a743418a5314aa1da441b867301c21f7c2668281092a1c1411e41a594aa0a0424a874882ab2e8c0a0c0530056052a09fc25f04aa0ff2096c901026d00065d58001134e2e92072c3c7098500065d68ba31742000421e80d3051628f45d88387023204b43f380e503a2073452b83c0825b2e845d1800101a60a2c5d5843d0cba28f45d88119070e104c7d9815f0d7a121469e82991aa61de435582a50f0e3b942a38e1b0f663fbc79b8ba5106a04b45d1800117422eac51e8ba517620e1c35e8027021904b65d78f23086638147078e250cce370c28282bb095e145c2188f430c623d6417c813f025a129209fd01b0da220fc18e85d7026e04f42518ba1176238145d187871aa634f46e984fb019207643ce889f0cda050209ecbb1175e0b441b98387083a0dec4e4868b036a05fc3a641379db63bb42fd412d802a12d2086cb3f1746034c145811902be10f432e87b311b2259c52b871908f211dc0e282eb03261d2c35d870b0a7224c452a8a53142e073c10485350a3e005413981b5015a1bda000cba11756020c5d7842908663c8c0008ba30516057c7b084851a7a0a646a987790d560a943c385471c361ecc7f78f37147a2ec47d9841305a238147078e250cce2e9452b8dc30a0a0aec257851708623d0c3188f590892228441f86d120360ddc2b48b130e560e74247829f0ce9020e46c896712d61ecc59f8719174200045d1828b02be009c51e8bb114ae11e45d288350ed206e452a8a53104e0ab409482771062279c1a18a17064219740e2874b03e622d42ef86570efe06a2013c02701061ecc005809b174903ce1b9843d11c9020e0418a48811b2ebc20d83730e561f3a041cbad00c602345d28769147a2ec43d98ba1106a037c013841d070e1894079819d0b1e0a0c0968273048208ec147843f0a72295c52a863b05021b8c23c883103ae14a448886f5010604340e28baf008a19c41b981e90f4219b4343830f019904b65d28769004e03cc141819d00c602343128a3d17620e1c5d087b3106a037c52a863b050220c40eb86f50fce0a3c21f8539021a2ebc1b9812d0b5207a43d683af0f0904b6141841d04de23643a88709120a07ca086c7d30cb103ce0138ba5134e2eaa06cc2e109a6130a046c0270e0625f404640b78f6604da046c6250501009e52487b3174a1da408a8063011a2e9451e8bb1174610f40138ba101a61bb414580ad02be04645d688350f66259c5d88baf05a210744e6838712f625f43f386bd0d1606d40cc80b70e660f3c4a7817f0f95023601381f11746018c3d9896712f625f446c8baf04a204545d08ba5147a2ec4011813f0f66009c4bd897d04a204545d18a3d1762008c5d08967175e07c4031828b0296057c0a7848f14ae0a040ea80d90162163c04686f30e121f9c0c781b481b31ecc013897b12fa094408a8ba5106a151c6e98281021a2c645888a57174628f45d88ba100460a2c0af80630296053c2478d530aee34f43bc86ab0f0e370c18c81ed1642406c27a861312ce3d840f88e1b1c4a199c18280d90e162abc25083c1025a05dc002819f05e204f40e940d982a6053c46c8a3d17621e1c5d784331e463fbc79b8ac3175a3b442e3842905a21c74310894f086203cc46b809901b21a4a09fcbab052a02c42c7819d014a057c3d18789091e071403f8a57079e0b3c1e0413d827e08ca08ac00b1309009e52487b3174a20d43b4802700160452013cba5106a2e8c3d98ba1004e04f41458a3d1762103c5d180631742050c5d5828b0f66098421e86ed147a2ec408c814b02aa054c59f871914ae11e423b83370762064c3a586bb175a069452a8535118e294c0e7440f975e0dcc20d8109175e2ec420782d11759103e5d188d900c61da4130814b066e2ec40a9815f01b21c2c2508a56859f171c0f940d9975e2ec422d8ac30e96171c2938539129e03620e7c76911b2209c0f981b904ee2b643c941a59762151424c874d029301fc1cc413d97422e8c5d2828b00c6009c09e8baf0292236413084270d721adc14041499746236451e8bb10ed209842c1822f0a4e) (ReplayFast.packedGroup 6 0x18e40da8209091a05f2002c8d90a1a2eb421482d109ca00144a78639101a15b414f80a682b300045d88515175900164bd897d0d1a07c45d7836d0e5610543c581c50cda128c00287af02f218041d7400b800206f45d8802314921ecc5d1828b02aa14b40f48baf174205645d08001037a2ec40118a490f662e8c145815503d22ebc2dc85af0b4e06a45d682d109ca002c5d182ad0c9a029c46c812682b323640ac80010a2a2eb20acc50d175a0b44272800b024e0fe414f80a70ada0a42005c7b312fa2e944bd82af00161a340d240a797462ec4296874b175e0a4433e859108f223942ed8379014e0a74445805b02b6056412881b485232e8c14884f0853f16242b34291883e18e2147c7670e9109be22280610885098605682aa849f20640e2423f84b60ff20f4c7b31762008c000896703d216ac4878591047e093c55d847f17460a2c3b1865d068611b409486b90501093e4b38ba113d2166a11fcbb1000214b45d682198a2a18da0f4c9671762008c00081bd0b6a23640f4823f049e11fc5d1828b130e09bc10c8271175a0c2c296858314920a443a587630896028c32e8843086e094636a8208849f00045d881bd0a322eb211fc0010402080c10c833f1759086600085b5176206f43be8515175907a60008bb111b21ecc5d088370cc22e84165849f0d4a216c02c866a83c31b0c4bf41cf975e210c163882507560ed444541a98a2a2eb20a9c04d0c0504665d1829502310536058815100a6034c21e814c827f16442c1890e825f0da436a410d833208fa085c0630725041e3ca87a281cb0aac5d140d98e5a1e7415840c59e6e192c0548f4281733cdc31a86311e8610cc790809881531cf43e0849c80f301e44ce40a181ae123a043ced1175a3b947a58f4d07d603144dd8ef90b9501ae5d180b1087a15c2019c343070a016c3f540298ed22b643e1401d906a041c08587368003292400e800102722ec451e401d803a2922013cba301a6194200ecbad00d602a4000858f033a009c3d98ba5106a1da451e8bb1050602e430b88cd021a0e1c043802907ca012c06580e1003900a60358027000202a45d280b90ed2043430b8a3d1762028401485c711b207ca014c769000228f45d88617021a028434b859505a220d43d9802914ae154c0eb8653062e0864471848f0066054a014c00105061a5c2ca8a3d17620b4441a87b3087e295c2a98653043200a4247408784aa1f9c05780868143008c141858f033a0364050802d0b2e1d4412c848f0f4603943164029805200bc19c410d8206236450c88da817328f45d88ba1085202e41b9810d01061caa05cc645085228f45d882d10506163c0ce84e10e061ac450c81f112f625f439580b911b228f45d8870b1262116c49a873303520bac02185a30d1d02e605c82fb14ad020e4b38082821b1da43228a3d17620e1c3f382830b1e067408685c714ae0bec46c81f2821b04bc3b48a3d17620b44322810d070e1f9c21482830b1e067446c81cf05a211cc345813e839f0bec0a9c3870fce0b442c781f309020ce43a887bd008a063a09fc7bd10c104be3b48a3d17620b4432283870fce10a4141819d025e171c0f088d903e504be51e8bb1021a0e1c3f38283087e0e1c3f3858f12320ce43a887bd005e295c0c7410d870e1f9c2c7803f00821a2c1258709031d02e60dd87e70d161c3a035cbad004e00040548ba3174a28f45d8806b017202c42c7819d0f66008c01c86a501f218bc12787ef02e6043205cc0a900d62e8c21e800101620dcc2f283e307be0a545d081430f9a016c0a98327147a2ec42c7819d017211cc3ad868a817328f45d886bb135102265d8874b059e167a035cbad174a1da446c81b9147a2ec40008ba3052a02a40ce80270f6601ac04486a501f204fc12a82b904ee21540f4810c811301ac46c8a3d1762008c0008027174202240e8845b025d02260548ba1000228f45d8802300d62364013808908ae19143f34089974210a45d182950162051c0af858f033a1aec264874b025e123c1b6805b09be1c4406b8095088e02e4044406b81522e9451e8bb105a223643b4883500022e8c058858f004e1ecc03586a5013e07cc22d81a50b8e11b43298343043212c41e9406b8f662e9441a8a3d1762008c0008ba3052a055405482d111b21da405880271742051c21481cf0a72149c0f9845b14aa294c2e3812f104e253c02d806b0c7215ac2b686be839f2e845d1829501622ec401181470b1e0674147805b039e02e452b8447174210a435d84c105f60ea426f80d7012a02220e7cba3052a06742c7871105f6295a04fc02317460a540aa80b10b1e067406c828f00b6073c22b84730d161c243ea89b70122027a0e7cba3052a0674147805b0f6603e4352858f0e1e1c2415c87ef02e60432044c089074d02e61bc87d507761a2c31540a9975e2e940548969017102a65d78967015102e65d68ba30afe000405c805b147a2ec40138387039e0332086c7690d3a0692066c7090aa102a65d28baf000202a40418bac81532e840008ba5175e009c5d680a9028628f45d88a57174602c406f88ed0ca21d2c0e8805b070e0a540ce8709021a0ae2054cba3147a2ec45d78a5717420004013802311b204bc02d825100d5020e51e8bb11742138420e83870ed20a0c0118a5711da20d459f858f0f66295452986e30106)) (q (ReplayFast.packedGroup 6 0x135c01684e30e7e0f5c1a485430a9a11dc17383cd012e06d2016c1310e7e177a011cba51492295c01e853b0002014c35887b312e62ebc51e8bb1134e008c3418bab04f606743b2805d0ada19f42c785e70e4e0a5c12e82e5091a1c24292817d0f7e00b40da824100cd017602989a717561ecc358868304f628f45d88023007a14ec0008a1512e62ebc02e87b300a6269c5d58a3d17621ac4341827b007a1d945d783150e1214ec0ce849b0b1e149202ec8b90c2a275c5d688e30c9a0b443e28747091e02541cd805d00de01b4197823b0c220fda01eca5700ea06741418053000225cc5d78a3d176200f40de852d005a0aec105403d80ea06743d98835050600040298a15175e25cc36b86b1147a2ec43b489a70e06008c46c8683016e277442b8bad00fe15b42b5867d0b1e2d5412c8bb1033a1aec5d78bad05a20204020827d06721034200875106120da401e86f103c21f9c37f8093112502065d8819d0d762ebc5d682d111b2253c040870b0a7207cc56c86dd034e08144f186d30dfe0bac0a989c081032ebc5d682d107821494247875103ea27844308325074501fe51e8bb1175e00043d980530d6223643b4807512e61c0c5d682d1142a277401189a7033a0a0c36b808108f607cc1e084d5090e01fc3ee80410fe600b41208611023e040c1fb4081947a014c00089730e060a0c5d786d70102010413e833908120c24017804513921f9c21f408181020dec5d8407f975e0254034839b06fa0174037806d065e08ec384803f024101d602989a71755014e5248a5703c606743b48bad0f6600044b98835147a2ec450888d9023201d425185930552294c52a882704b22eb45d186bd175e0a7c5d8867d033a008c168842900a60a2c5d88bad05a206dc12a87e7064a1ef410b821b04fa0af403f88d080a702740a88052813b2eb435e8baf053e06741458bb105a210a44a7809d03ea05f40c6821b091a071426280bd081202ea04ec8d917622ebc5d682d108520c940da87bd0f5a0b2419d89e105d6027402188d1021607ac30e407582321da446c81e3033a2e8c1458a3d1762008c5d78bad08521ecc41a8075023209540ef407585520a7c35e80b508f607cc407807503ea163c49c425988f6125c24181f304b101d65d88baf05a20c940da829100d201d424942a991b200042a78813050102d65d18bb1175e2eb4168859f09a6020419b842900a62ebc4a78395073a0ffc388405380a609f420080b483bf15445d141198ed2236400081e3147a2ec40118baf175a0b444b9878f14a6295415481190112077a0f1ca570ed223640008bab12e62ebc51e8bb10f1e2e8c1458023175a10a40f1847b14a607cc52a83590551078e51e8bb1175e2eb4168800112e62eac3c784290f6620d40f1894f0c71078e5d1828b147a2ec401181e286e31d2c3c5435b97460f141de83c308f21d2c4ab43598e96057c1bd43198c7e0c6218bc2f1062d0d4e3a5815f0f150cc65d78429073d0c9e020835906710c866e18134845f160c11742b58c860ad2189c90706250c76373831c85ff3b4438e42fd85fe3cfc22482fd063b18fc450831985e2241c18bc2d506273f9c18942b585e23f9c15a83138c0e0532185cf5506250c06217864085ff3d0c31a42fd9e863d6a17ac4f50c250bc680d86468367406c306414da0361822002c3970009042e48f810a81f706cc07d4025826a0092035c29502990046008806a85bf14845d742db85ea2eba122c1350489002642a800880cb01945d441738d3e05ca080c7a1175903fe08080fe859f0c0c1a942cb858e1062147c6a1051d007600e8ba885930df419841318e9a2ec2076c2c701d903063dc80c081b70c04098400d801a036a163c19106310aee20d83730add0ac62648939091e08ec08b42af86e22eb2155ca3d1762114c5d180d30002062c2c8811910510a7e1c0875885231ef416d42599762132436f874c84a300040c58a570b2206a2124c45303d314b410c418194960f7424a8a21175a0bf40c0804306b624f20f1cba302a2014c0a541df974602c44768026835314ec16f415b870622ba0acc27b107505562378622822b2d9c0c5410b83be078c385876e820f09240a540fb8a7e2eaa067cee51aa62e8c41084d90b42139a000c00114ad019e049812080b32eac5d1815f0162041a000c001147900160988744800300141418bb10046000402c86b10d4a2e8c5d080b1022a057c0a38bad019e292423488ed0b1e067438485db10521aec4db814f09a2019c37f82c880b32ec4000800509da0a0c0de80591432236452480f502160bac4988ab4813f259c4384059800a0a0c3d98bb10046000402c809f175e161c46c8a490ec620a4388811910d1029e3f488b2813f00040028ba3022a0a0c0588bb1004601640a3815f014e292407d809e822b14cc2c640fb8a2615b421680fa814f01640008bb1000a2e8c141802302be02c40a385af0b4e292404fc8ed0b1e06742ed86bb012a0f944d940598f6601645d08005176200043d981bd149214b45d28769022a027a005c4370da9001600286b70d720a02002cba51756269c5d288350f662eac5248bb1000214b43a581e9175e008c0de8ba3051605540058159000a05640058001037a2ec40118a49174a20d43d98ba30516055429681e9175e09642328bad08520b4427280cf129e) (q (ReplayFast.packedGroup 6 0x11540fc8bab1806160c00a80a11292259c2ae854d14a6295414088e903aa0e1c46f40a98f7a2172050ca3d176211540fc8bab0406080400a8baf06ee0b445908a5314aa0cc4474866d049614f4454409d86c601d203dca1911b22ec426a847702620bac03d895f1261023e6e18246810f370c0c840839fde181a040c327175901e64288859177901be357864e80db28843578625060d00f63c181c2806722e4140401594922eb400a800d0a762e8c14580d1088a09bc07282e9002602b4199874508e20e5c15f8078802b2eb40378ba318061544524800917460a2c068806d06de1ce434a815f00de16dc2d285ad180600545d28583147a2ec422a8815167e259c2ab85450f5609d43a18033002a00245d18ba5167e0a2c068806d06de1eac3a182750d5a01bc2a28967147a2ec420984551f663f1c6a985771b8604d43558e471c0a14bc38b894b05fe1ce42a3815f0b6a16dc46c8f611fde16b46018ee50f0e15045088879077e3b4469e88ff01da26444798ed91dda20840338633089218fc04084550b062e8c14580d1007a02c40ce89b70452051c35940819c361414480891d0fae1d5c45089071fce181c10382d512821d3c7dd88850bf23c844c782d1097e22cc39f880b0142129a019c0810e7e205c45f85df0cda202c4238083068619740c7848f038a00cc37984770e9606d41d8852700b60e643d3408391b225ac5d2812913b6279c3ba8a5514a60a04087828902221734498893502762242040c5831762205422a8ba3051603440af85a50b5a0f5c098848f09aa028c005406d80de23642d285ad18062e9451e8a49176206dc0dd8333037e2e8c14580d102be160c22a806d102a023c05681c5091e1d2c23b852703a207cc3d389170b8e15841d48149095501be0378a4880ff22144418433010e263203ac805125901be0048ba3051601d41c7855d072201ba03ac07500122e8c068828b0b0600a400a8b3f08aa205403f8583102a11545d1828b005203440af81bb00a61f9c12d808f015a09a42ba81c5028e064c359407f8d2a0dbc135873904e60804101854d0016135437981b503aa28f414088bf0e7e04c45d64075976228f2037c7e704d5002e0af8ba308960714421865d00161bca029cba305ce1bcc02984d5103901b65d1828b01a21f9c17386f300a6041a033c889015101762488888802b00545d88a3c80ab3b441944053839a07442604029888e1bba00aca490029007656a85c7136900565d78ba3003a300c2d685a508ca2eb45d7837717460a2c068815f0b0611542b48429074a0b6c061837107c6123c00a85270ff61bcc4214023826a383c5d58e1b0cbe151c282812c803b2eb422a8baf0ad200245d1828b01a210a416886390b06057c1bb80950126123c1d283710de60f8c1ef85270a721f9c37f87128013008c000802907ba2854358800912ba28f45d88053147a2ec40048029004600742704053822a295c5d589a103162eb42c8851512c6087445d82eb11b20a0455e8ab50c4a0cf200ec45d003900b6224831c80532924011800111b200a445b854f0d720a02014c009004628f45d88a5700522eac155801c805300240118001147a2ec452b8897003b06f428c8bac8013008c00484e1005a28f45d88023000200245d68303003a10744558af5149a060200ec7b30046000400483dd003a2384140401d974a1da441a80df00121ac400e8283147a2ec4011802d0002126c52b80530a7606745d68303134e107450a871b07b200a45688ac3035612cc0218117056219e413982710b1615ec1aa405384a216140d4402d8046000400483dd005a2934226402d974a00740118009000225742e48083175900a63588683109e215c1a680290b1e19940ac402996aa062a00ec0091756269c5d240098046002400088d9054e1ae42a782808013087c000802312ba28f45d88009112e268452a8a53175600a4128801d0c1500a6011800112ba23640048a5314aa209c50889dd13ce277c4f58bad1746253445b819b1342062c2c88a57167e1ecc44b8a3d17622e9441a876903721a0c35e83f102f6060c014848f02a2010430d811c80532e945d68bab033a2e8c5d884c908ee1c2c0f982eb1262171c08985cd0e7e12a405882c50e1214da004c0090c3e00b45d1800900c22e94011800117561e945b8888d024a056c014821515a2014c02a83431416284c37686eb016617442e980fb032a0d3c25d85c514dd0156094887280a700242088bac805b002429d8a3d17622e8c030822e803b2e8c069805480132e943b480010046284446c81b9003a00a440f88ab15ea21cc0318123054e00240a18baa803b2e8c000802311b22574508894d147a2ec452b803d00460004016895d124a279c45b88d904be28f45d88a57174628444a68ba50ed206e45d587a509e604fc415828b0846057c0cf848f078211dc38582eb079a0f2449880630dd90026011800112ba284446c89dd13be1da45d1828b15ea25345b884f3001209dc0a5834d124212ec0ab85c5003a113c1a3403d97460a54476815f038a05143a582eb07921c2c3b7895a805b00b45d68ba30b6e13fa016c00100462eac1c1802d0d720a02016cba30002008c5d68bab0f4a28f45d8895d14ae2364508894d174a1da40dc88350d06277413b86bd10aa277c4f384bb069a13cc0ca8b5b0b8a) (ReplayFast.packedGroup 6 0x2763c8809d0d5902a638582fa81432ebc1b9872a812f3cac2778500811b1a8c1ec407d815206d203cc167113101d614580f680a7370c5d28191014204d2024c50b0299011e138860e800b023400a8005167e2eb42428ed1001206f47f781bb17f606fc6e18247174a391c4b38a55149228f45298fc71f66104c023858f0afa23b40ce8ee511b2246c0dc80791ec225ac47480491746354c03e87e70e120ae409a81d70c8a1eac44b85350d560a04790890f1e6e38143a1835716c21c5c70782ed06c6252c27780750e3a3b6428b86ad086202fa023c015090a3b440048e471b86091c0028ba51756011c4b38a5500a61f9c0eb88af05020d5c69e81910d560a944a5871d036e12247b088971492104c51e8fb31f8e294c0de8fef17f623a45d18d530f0e02b416380e50cbe3b9476c88ff092202e4224863f05e20b540a686071fce241c45080c51c0a008a046cbb1147901e60dd8bfb070e022c3f340539492259c59f87ab0e32294c52a804988f22fec48d88e900a5011e5248a53175a0e1c3f381d7050200544b38a5517f62cfc3d5871908f20e1c3f380bb0f06075c45781b703760a8406f890f16c214d40df81bd037201e452a83870fce075c4578bfb037e08dc0248047011a25a43c180b480f3286431289dd13be279c1b186eb00f21a4404b40bb974602b404640b58c4a0a8c11e408d9746009c21e874b03a2245a045c0af0716163c0ce87090116084a01ec4491dda18fc41082f1018a02d2002c0bb001206f40db8bad175e02345248fc7002a3d8406e842903761f542198f23090a3fbc723872b082600140eb864501262eac20a87e3073a1eac1f083e307be1e0479b80330a760ba43a581c5064619fc04080570906132c1e08589038e00f44564005802a2e9400481bd036e2eb45d7808d149228f47d98a5514a6104c6e182471c0a035421481bb0faa1cac7e38f6101ba10cc79184851da23fbc5fd81bf1c8e1f9c00282e70ff23b9447180bd12e625f479b80330b1e06742d1870f0fa2072c31487170862252c31888ff0892206c18e40bd8e562ebc474891b02be123c37985910b1e2eac3d5867d01121e2a05dcbb1147900ce51e8fb31b86091c70280d51da22e94152894b0e3a10c405e86310aa6112469e863f03220bc470782d50cbe00cc0a6408d81f602340048ba5175a2ebc06e8429037606dc3ea872b1492294c52a824b03ae272404982810ad615b43d680bb139e030c04981d701be06ec5fd81bf046e0124069874b0a4e14e40e887a709ba189415184da81870f7c2b680df0bd60ec41da8477020e1034061410784ca09c438040fb976228f2069c3e106da009c26e87e0817706ec0db8baf0faa024c3d684290e56037c07d408d82122e945d68baf01ba06ec0db87d51492092c32289c901262eac25187ad0f561c641f080bb0606265404640bb975e03740dd81b71492092c0eb8a55115e19145d587ab0faa2724251871901261eb41408a5301a6037c21481bf020e00540dd81b7175e1f5406e8a4904962724251864517561eac594871901261eb42b6856b03ae0a0406980df17f6094c11b804901761d2c26a870b0a4e07443aa83850de206b407f87a681772ebc214872b113e02ec2a9811a820f11942f58ba3075a0ec43c18625143211dc3fe823d09aa041c3c64109976228f2083c16d113103ee21d83ad0eaa17ac26a8163046e19fc44940dd85a22ec451e40d3837606dc5d787d5002a092c5d7864513922eac251873a8187123c2418844817f0bcc17e40bd9b86091c70280d5054a252c70d8ee51da22e946a981351c1e197c28b8ed905fa3cac1078dd311f502de3d58baf12e628445b380b7123617d433e835281772e8c0af8109038902de3c18614805b18c401640b585aa228418940a5974a1de40438d5309ba34f2051cdc3174a23ec17b80a19aa634f4047c4070aa501f66f181d90392029200ac015174901be4838fe70c0e18cc44284491f760c047e783d0808721442e74015802a292201ec16900f900ce30385170fe1005600a8033002602d40508009050615f40aa8555091202ec1fd4015975600cc05a80151292259c50c8bad082201bc14040338066028405a800912ce246c14180bb002a28f45d88a5314aa23a45d685b7070e0fea019ca57016a00545d5894912ce2864019838900de0a02019c0b5002a2eac4a48967143200cc2db806f050100ce5d58a3d1762104c7d980b5002a25243d585471c3600244b3891b12d234f47728b3f0142160c7e3808f1c8e09942af83fd04ea38143a18f211b861ab406a8bad03220a942428e0f129618a432f84310a2e00f429686e104321d2c6a88f61006602fc23e80230a0a3b4479b86331e5624043738f3f08922474450807f0c7e17dc4838fbb06363f9c05b403d816a005446c8967167e00245d587ab1236028413282750e862eb42f0827104e61ce45d883fd0b0620544a489691432294c58d8a5505020a243c1803d11d2075431281b913ba074c26d89df13ce010c05e84d50906123424583d704960cec19c80a308020714378812e817b1eac59f847706c20bac0d181a1031224c43368af70eea0b742ef88a50ef61c7c33b40bb833a160c4d2839101ba17ba05bc74f0a1613a431340b5975e028451e8bb107fa16dc00a8a1911b21fb4590806f050102865d68a3d1762)))) (q (q (ReplayFast.packedGroup 6 0x53416a402797562ebc2198f231dca104c7e38015001a3d846e18247174a002472384850852381406a82a512960bfc21880270f023cdc318803703e225f43958a3d05023ecc224863f1da200cc47f8fef0a5a1d2c3e8881b0dce22844838fe703660b540a6850b0e9e3eec4428f3f1e5620847768ed90cbe383c0c880bf026900de7918015090a002472382471c0a0354152894b05fe10c45d7843317561e0479b86310852104c7e38f610e32246c51e8a5314aa11e47d988e908922e8c6a9828b004a057c32f85170dce228448382b51fde07042ed872b0cba1f541dd8800804f2c440028baf01ba10a43728b3d09460024006891b004e2ebc04a809317460a2c389826b02be03f4247814b094e016c03881b50faa073c379402794a62954474401180962784065400d801a2eb2007c28b02bd003600a8a49004e2cfc0078439001a0c0c2be82e90a762eac3a587ab112e004400a857d17561eac23c8591121d00464ce808b0db6259c38c400f804e00541c3841d0012037c0028ba500860a0c2c7819d11b201b4007821b0096013403d8709013e2272007c009002a29241c3828300da00e446c858f14a6003c0fd87b7052615440ea80af174628640da862505a601f40c7400f802a29240048283033a163c054838701be01b401c88d9083a01e40ea800f007e0fb401b805f0502004406081fe80f3002414183870e1201e4135408b871a0a8438c810c80fb0abc080406d8f5601b44874079801216a42d8858f033a1aec06f8283167e0e1c20e808b0e1206d43ec8911031e065c39c827100821cfc2c0881709c619b4116811d02d62eea036c283167e1fa4459866d0cae0e2c056828080a71eac59f876b05121f4c32b80a71651010e013801503d22954529841d01be2e945d587ab12ce2364487853516c2014c03d878312922864140828913ba18940dc89df13ce0d3426d86eb06c61d04459877b0cda01e40214053802a294c52a8bab004e259c0368dc300a501b652487ab167e1c6423c890f16c214d446c88971e6e151c70d8ee5001207a47f78413147a3ecc7e384851b86091c5d28e4703b23b44702874300d6035431482a5129623fc4c88e0f0cbe3b6405c8eed1042031417c863f05e20b540a686071fce241c2f8891d1202250c6e9806c80f72e8c21e865c80db23ec17b8d53013e34f2035cef91df6255404e4053826a02f435e8d50807b3b9447f8bab0f562cfc70287431c1e23c432f89911db202e401e4027949210745d780a1004e10e418180b4804f10740508a4914a6001401382830b1e067405488d90072014c4be87330149014e5d28005002a292451e8387001207a420e80a1004e23b42c7819d0d76014c01c88d90506163c0ce80a9175e0dcc06e841d09460074561806d0a720bea029c03911b20a0c05481d91b86091c70280d5175e10cc7918fef08263ecc7e38a53090a391c05285c70e662b0c3dc8b291ba60bec1ea85390e2e383c03d894b1c3a01ac7918015090a00247238e051b86091c06a80530e2e252c17f84311c1e38747128a111da2009c01c88d9000a2924141841d0142163c0ce80a911da07645d786451dca2e9406e843303d23fbc2098a3d1f663f1c6e980a309de250c1268ed912da18cc795875705f218fc17882d5029a181c7f38907130617e403e806305a624c40c382eb0b86168c48082b280fb163c1418387083a01f421f81f50682063a035c2ff1c4a3cdc2188631018623cc37c895900d6100a061ced11dca370c5d28ed90a2e3bb437382f90c7e0bc416a814d0c0e3f9c48389831e7e3cac410820f11e223ec0608d52814b2ebc322858f083a02841c387c9108a1c240c781b480f72ebc1b980df0fd21fd411981730cda1f943d6856b07be1bfc3e3826c80db00e400482830b1e0674054837301be128c34383e307be1bfc3ec826d03ea004401d807b0389009e6e182471c0a03545d784331e46002400a8a4903d23fbc2098a3d1f663f1c52a8a53090a391c152894b05fe10c4013897312fa0ebc79b86311ba607547688dc3048e0354152894b1c363b945d280a51c1e197c28b8ed90dce0be431f82f105aa05343038fe7120e260c79f8f2b0186083a013c0091c8e370c1238e0501aa0a944a58f23002a121417f843117561eac5d78433083a028452481e91fde104c51e8fb31f8e01b47688ba5149207a47f78fc7147a00146e184a3004e3cdc6e98f23002a12140048e47048e381406a82a512960bfc2188baf086618c420e80a102e2076470d8ee508263ecc1ea8e0f0cbe145c76c86e71dda0be431f82f105aa05343038fe7120e260c79f8f2b1042136400b8403091e1af409e406d8f022ca438c8f3716c22d5c23c863103b2374c03640c391f60bdc05fcd53020634f205ecdc3174a064409a8d3d1aa617a426e406d9da2370c1238e0501aa0a944a58bab0f56386c7728ba507aa383c32f85171db21b9c77682f90c7e0bc416a814d0c0e3f9c48389831e7e3cac410820f1df23bec3c888f105ee25541b181651a79009e5d783730d0e0f7c1f1841d0dca19b406e84a3139205c45d587ab014229241c38a5514a6037c1d983b9076e11dc26a84cf091e009c0208783011e0fdc0ea806d036a066401584c10a7226ba05dc2e1104502d6174853b0e96267426981e4815b075438481b50fb2065c39c873f0bf9) (q (ReplayFast.packedGroup 6 0x2ec45d08a53174629542638a57174e092455d8ab5157a01c401a887b14322c441d7862501fe17fc11e893505d61b3c365818701ea05e45d540719f8e104c2198f371a760a6404386ab05ea391c76884051aa22e845d187150b7e07b44a5871d1e4610c43188f611f66112431f87610cbe026476c805d1142241c00f88e71c0a2e9c5d68549027220845d58e1b0a0e151c020890080df0dac5d3406d974605045d3406b974e07d40fb85dd08d206d202fc1fd0cb6093a029c66f00a5017679b84330dcd01065d08ba30e2a010200ccf2d1e6e026437385f10bee17e418f801880b702c42c789b680330c2c4a880188087370c5d280991036010c2f6404b9e560be4025831880132ebc791881b1f8e104c00440598d321d7c31e405785d214ec26140538cb61c34362404d9e5600e602388a11e6e10cc01c404b9e6e10cc13c4049974602ac048828711ed011e2198756808b10cc31940438e5a1ab2020cd3b1aa21dda01fcbab033a0a0c2c2821a807b2cdc16c4031806219e201ccf3f00dd00de5d1828b01c60982019ca5505021a8c460402f92ce2aec0828357050100b6075837e805734ec3cb8ba0805323645088655011a0a02012cee5026e20842d085e280470adc4c1401f97623ecc209803680370dcc2dc830c80330c0418b4015975e105c205840d003900464b98878801b3c8c5d782ff0019003e05d81c4801b145c218800880172e8c14589d880133cdc219802c800b001452b400793020172002c005176228f2002ca49001a001c2be853b17561d2c3d58005167e259c38c8a5514a611e4474800a800b001c0068005174a2eb446c8baf0a761d2c2148009003e1cac00581f110f612dc007400981ba10a406d853b0e960ba4324857d17560c8c411801b00ae00244be897b0016286452a82810f0618943e280810696004428d851d08520a2c146827f0ffa22b40b78450802303bc244853b0e960ba419188230036002c4be805701b6154c01580ef1022024c3a2400f8d5e0a02005cba301a20cdc36640099236294c52a88e9001e2e8a003cbad001a005400c80230506259c52a8ba514a623a45d180b1004e243c48d81470b1e067435d8b3f000e1c442238009029e19b416b827304e20fa44d94009802208ca003c015090a0024723800d0032259c48d800500460a0c7028dc3048e035452a8ba511da294c4748d53026a1c5c4a582ff174602c4013815f147a3ecc768819d0b1e2cfc77284131f8e07643b1848f1fde1bcc014858f002a259c48d828314aa23a40af848f0de623b40e28ba30162009c4878147033a097c59f88d90852037400580250e9614e42c7819d0d76014c0f980890a9615b42b58006804b084c02c802480533c8421880291c0a370c12380d51aa604d438b894b11fe243c7078b3f1ec22e9444b87430fd23cdc47888b31036198417e82ed012d00a610980590e1208cc0ea802880231fa400840298cae0a02012c2390e1208cc01f86fc80472eb40048e471b86091c00a800d0032259c52a8bab14a623a46a9813505361aac152894b05fe2e8c3c387ab121e2d8451e8fb3112e3cdc29a85471c36097c48d88d91dca104c7e38f61174a3b4447f802317462eac4b38f61004a197406b83430456276c4c788b2804b00245d1828b1f6600545d587ab167e104c7e38e47105a3fbc01e40239e4210c401281fd0e5219743188343024e11244ed8d3d05da18fc4f384eb1c0a01ac44086e71286008c45089010fae241c79f8fe700fe06cc7dd82d50e9e0122012c00917460a2c7d9801517561eac59f84131f8e391c4168fef007900660028025147a294c52a802903e225f41d78bad03aa2ebc322819d0b1e23b414188d90852037439580a90e6600cc00c8041067200bc25e803912b610d45ef8ba28053295452980250b1e067435d8283175e003448d88e9174602c40a38bad08520374014809507ca0fcc388842b044618e422382cc805300545d78bad1da200240128283001a246c52a8a5311d2381451e8fb30b1e23b42198f2311b2104c7e38dc31c8e07643b18fef1ba600a201cca190c4a0b4a019c1c5091e2344379817f036900a612380d51aa604d4297871712960bfc2188e0f1dca3d8447d84ef0a2e3b643198eed089218fc17882d5029a181c7f3890711421b9c3ab8f371e56218c69e80ce804f07ec3d58292804b2eb40138baf08663c8c2098fc7002a00347b080091c8e121421480dd004a07c44b9897d0e563cdc14081d500663fbc27e850909ca1ffc3a582c10cfe123c04982090369009679184850012391c6e182471c0a0354152894b05fe10c470d8bab004e2ebc219800d1dca104c7e38f61174a246c51e8a5314aa3ecc4748d53004a197c28b8633089218fc0148f2b1da23b641078dd311f500a65d1828b175e10cc46c84131f8e00547b087571142241c7f381b305aa0534303850b1fde1d3c27e8fbb110a3cfc79b835b016d009e0028009004e07ec3d587f704d5009e0068005004e2eb4004828304d607d45d78645033a163c46c842901ba002c0f8897d12f61cac0548733050207540da86f3091e010419c802f008a10fa013c0271759002e004828304d607d446c891b008e099c005887b096e1abc140400b84e6163c0ce86bb0c8a23b41418ba3016200a40a3800b0422089437f40379f763f9c3a781b30a16) (ReplayFast.packedGroup 6 0x80400f8f611a76370c0c88299065a00541068e470ad22e841bb82e3053612bc0038ee51302381470d845508263ecc5d28fc7174e374c00582f71fde003c7918020803f03ac00f40198012155c0018bad1742008c2db85a50b5a004400c4023804602c40048ba90ab22e845d382950aa2016c0138a3d101616dc5d88ba51082155c2a28a5314aa2c4c59089710bb20bbc156402380122e8401185b70021008e69d8299174e374c04386ab100e2ea470d8ee5001216d47f780031f8e2e840008e470b6e252c14d8f6105fe28f45d88fb308262e946e182f71c0a003c7078f230cbe10c44c0802180aa019c026401f8f7a18ba00ec3770b0608041018ba705160b0c29d8061088a0ba41cb87e70f3e10fc1ed835080372e9c14582c30fce098c03a80e68033160c5d3828b058614ec11a88390fce01ba001cbaf00122e8400185b7001f236408280328017145419f84f880072e845d78ba90cc2002c0048bad12ce1eac59f800f13d223642de8127000615742a6855b07de2e943cd88410b0205d45d888c90261000e007800900162ea400a8ba1175e259c46c81270cc22cfc4f485bd0b061eac5d38019036e06ec0df81bd174a0ccc0dc8a570f3600f442088b302ea0fbc5d888091006000c099812b091e11d40d4836080331ed402c82ac802b00045d3400f975e002c0148ba080172eac00481f90aa22e9a004cba91742002419a8ba1174e002c5d28009002a00745d68a3d1762006400d800e803b2e9c5d28ba10012002c5d580158f661a9400a837501f1005600a86d911360a3a00dcba1174a00240474019974a2e845d1800900162e9c20387b301360dd4195828080172e84004801117522e9c00c800b0012225c5d08ba5175628f45d88bad001e023a00cc009174a2e845d1808e802b21ac140400b974200240088ba5174e005451e8bb1175a002c5d4801900122e84047800f81d610f43548387001d005651e8ba90f5600245b3800b175e2ec400c8ba112e621ac3c0867d05022e945d0897314aa294c4b8879913c62ea459a8b3914ae23645d3819d17622eb41248285175e0b4407584171082023c1448605034a166403184d5003a11ec00a801b061210242008751009214aa00ecba703e612cc56181db15ee11aa005cba51c8e00640758a3d17623ecc5d48bad00122e9c1248ba1011e354c4208a5514a6295c7918d3b0532374c04386ab100e252c14d8e051c1e197c25784311fde0a2c5d585470f562d9c70d8baf05a2104c20b8fc712e62364508886b0f0225c433e828105122ce459a8ed10c0206944ee86051db2026403189e30b32011426a800b1dca028c1078f2b008e0be431f82f105aa05343038fe7120e007400d8409080201a42108161084900766e18bad1a762e84561817715ee117c0ee83671102008a00dc47b003a031c1ff829c8017135407583030882002c191887f0062123a00ccba9174600245d0808f174900367688098801300245d38001175100260048ba8800f3b940034009974e00243d581fb0f7215445d08ba3174a154a004cba5174e00240068ba11082236436480e114aa294c5d088410cc227a44b3890f007a25c43b989dd035e0d740dc818508e9003e0668baa801b2eb45d0802f04921ad2004cba50032003c46c8f61006a3b947918bad1a760a646e980870d560bd47238ed1080a3f1c5d0801b082628f402b8fb31aa600245d08bad174e006400788d900ae354c51e8fb314ae006c2098f61006a3b945d784331e4634ec14c8dd3010e1aac17a8e471da2101479b8fc70a5a139401b874b0a8e370c70282f71c1e1c5c4a5871d11fe10c431884490c7e009402087d10b1e206c70d865f00ba3b64450820f001900267f78008801b241c473801e8013370c17b824503da252c38e88ff001a10c4004865f009e008403985a104ae0b2a012cee511fe370c7d98f23175e391c79b8fc7175a34ec0fe815d01da010c479805d1db222847768907003e239c4108877004901065d3845308f206f4296828b05f6176c0cc80e700d900de5d38bab00d6154200dcbb11479003e5d28baf08663cdc7918d3b05322e9c6e980870d560bd47238ed1080a2eb45d080190036037451e8e050e2e252c38e84310c62383c5d8838708263ecc4208fef087a0dcc47c80351f8e295c0078ba114a629544b88a5710820a2c5d681030aa60ebc0eb865302e60f2c3d487e70dd2234c1a280e90495003e6a98dc3006e378c6f28227019203640ec81ef001e03cc02f83650b1215e445640379a760bdc7028ee5175a25bc3d88ed901323bb402e8025009500d65d28ba100322ebc5d6803500822e9c46c844500c20a2c52b80db00ae00dc3f3807501ce0e5c14e80b480af12dc2a94041976228f201ac445174e018429d82e90516105c1b980eb06060b3c44788f906a216a42d8899d0326076c04281e700ae15e41aa401997422e8c00c8969175d00665d18ba112d22e845298ba314aa131c03c8ba5174e2eb451e8373082e00d47f78bb105a2104c2198ba117463b442a9865300e23b946e18ba10ca6381479b8d3b05322e9c6e980870d560bd472384051aa200ac5d187150b7e07b44a5871d1e4610c43188fc7175a030429e81731756387403280b30506010476c87a3062225b42b1893f003101e643d897d0aa62e92038c1390a7a2eaa01acbad147a))) (q (ReplayFast.packedGroup 4 0x240098ba10b6e0042009cba100062e8c0078bab001207e44b48baf07fa2ec451e400d88663cdc34c8f6103623c8c768800d0025006619084ac801f2e840018ba3001e1a64004887b1641004e398805d126e228479f8907110a007439280191fc6006c16a400f974e003c00f8a3c801f2eb40108009001e16dc0098ba680432ebc5d0800312d22e8a00fcbad04922ec2009c2c3002623f200ecfe70105006e7f7894080333fbc2814015864201da007c00317462e845d4800f174a101c0818280801f2ea42a38d3b0532000c6a88ba117461c5419086ab1ba608c42df81ed174e3fbc77282f500123f1c5d680010b06391c4a5800b001e3d841fa869912d228643318ed1175e3c8c47f8431002a000c5d08ba31752090c0038ba4802b2ec47d98413102a0e9416d83e703b2014c478881b00723cac4108eed1db223cc702896e801f2e840018ba3174e00245d685b7071228f45d88455070e003c20b8569047e06ec078830f007618b44b482df05b60d7a007c00317422e8c4b48bae80170c1417f4007820612e2001c009175a000c00c800700162e84016801080172ea40038019000600245d68235002a007400d40079742001c008800300122eb451e80190016080c100801e80170ff45d84007975a000c00c8009175228f45d883fd0406) (q (ReplayFast.packedGroup 2 0x387400c8bab033a00242c2829906421aac36382f51f8e2eb400985550ab2155c0088f37000215f47238ee5001616dc141803f0b5a169450c89691ec20fd45d78f230866268c0068ba100062e8c00480130b6e236425b8007174900365d88fb308261aec47683a5089218fc0ec83df0f62088400b800c8023) (ReplayFast.packedGroup 1 0x2ea40008005174d000652480090002119c007805080032e9c0078ba100062e8c38a8d511a76374c0158ba9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408080808009000000040000000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408080808009000000040000000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408080808009000000040000000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 174, 204, 207, 219, 227, 235, 243, 250] 0x408080808009000000040000000000000000080008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)

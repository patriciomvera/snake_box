import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1762d459893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224447889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee19c23827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca38c62865)) (.fork (leaf 0x11419b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1141bf)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xda1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a29451825) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a2544681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239452865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x102131) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2d452895)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x110a1f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5b036)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xee1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac71863)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023c460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc59897)) (.fork (leaf 0x1021842f821) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda19416825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c6588f)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44a835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5602c)) (.fork (leaf 0x1722a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea35462895)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10316d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bd)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x19a2344580d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239471865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x105147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c470881)) (.fork (leaf 0x10e1a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c159) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1141df)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d452835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1b434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1622a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1b43584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1762dc59833)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16228448889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c668c9)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44680d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1be17c2781f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x1a626c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10f1bd)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1a432825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6704e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e29c4b837)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10614b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xee1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11318f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021e42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c64859)) (.fork (leaf 0x16625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62f45d89b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b23544a855)) (.fork (leaf 0x10e18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x10c15f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1161bd)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xda19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1722844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10f1d3)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39471865)) (.fork (leaf 0x10f19b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a1a5cb6104620d2a183c30716b90d2e2a1852e868f2d6c1a38bc506e90d1e1bc8b5a868b07e42b4434388222d6a05dc0bb16b2193c5af43418a562d8205fcb5916be193c05f40b1816218dc5ae433f88d211c4040849303b1069e4fb81a713f90cf60cd848286771f943f583148673157429343278ac22c545ac4315940e0c52190c3fd07c60c761d083a303a90c1e18389df062b282c0ed431396ae2a9c3e043118aba157c422430f823e0c360a7815103b10c2e5868afd0a5d0c264d589af03ad0c1e5ae89db035a277a182c399072a0752181c7490aba2d62180c37f070a076217fcfff201d089e1138e4c85eb089c72542ef844e3922174c2271c8d0b9e1138e44826f04dc6b142d9826e358216ac1371abd0b4e09b8d5c85a304dc6ad419f833e3552167c19f1aa50b360cf8d508597067c6a742c7833e3532101c2031a6d0b161018d348587080c69942c1840634c215fc2031a5d0ac61278cce853f093c666429d849e332a13bc24f199109d610c8cac845708ac64e42738456326a117c22f191d098e1178c8c841731fc131820b18e109c61318c6c84df2d3c4804269969e17c2133cb4b0b9902fe5a680be80eb2d3403a42658f961cd43cd42538e0a1c1c5b6406980d2018c03386e711722d5a11fc14716a5089e72080011c850876426884f10a2214c0ed820f933e268c5b64207945210041f341fd83fa2d5a102c64d16bd080e69581e11a59067e6a48d4b033b06743a5819f16b106760ce8b56840334e45d38d3a826f355c0f58d58824f33fc0938d008017002c6888cff1a020804005824b049e344409b8cbf199e33840058d1319ee33aa100ccd3173a335209bcd0119fe32d45c98cb68017099409b824f19a2092c661823f196608ac65182050406081c107821d0402002c806900b1865002e0058c4084030804627421d843a3162107c20f18cd081e1038c768407080c6434205844e325209bc24f04960864115822f19ca339c6698cd5199e32fc6608cb5196e32bc64e8c8f026e082c1028c6f18e231ac62f80db18b904de63f8c7918f604dc129426599f633aa131c26318b6077462e4263840a317a129c6d916a5093e66281e3198d092e10c823f19610866125824f0432082c1028c81190631ec6378c7118d6317c06b8c5c849f08bc648424b8456327a11fc23f045e089c649423f84563282117cc890006322a115cc9703be3262113c20304323212101c207040631d2103c20f040e3192107c21d041e315a10ec21d044e402c8048c30844f002c61f421d8402313210cc203041631ca101c2070406318a103c20f040e3152107c20f043240248038c2e8433002c61e420f8402312a105c203040a3182101c2070406314a103c2070416401c8028c2c8417002c61d420784023122102c20318a208141039003200230a2103c00b186d08161008c448407080c1029005200630aa102c00b1871080e6238201969a310a005cb49186900260048be3001507ee0048be1001507e60048bdf001507de0048bdd001507b60048bd30015001e0048bbf001500160028b7d000d07ae0028b7b000d078e0028b79000d000e0028b77000d00060008b75000507860008b730005077e0008b71000507760008b6f0005076e5a78b4b16d107665a68b4916cd075e5a58b4f16c907565a48b4d16c5074e0058b45001107460058b390011073e597800a839b2bb400541cb95d6002a0e3cae900150716534800a8377245c00341b1922a001a0d7c913000d06b648880068357243c00341a9921a001a0d3c90b000d069648480068347241c00341a191b2000a0c8c8d700050636468800282f3232c0054177918e002a0bac8c5001505ce3b0800682c31d7c003415f8eba001a0aec75b000d056e3ac8006828b1d5c00341418eaa001a09fc753000d04f638f80028277198c00341398cc2001a09ac65f000d04ce32e80068263196c003412f8caa001a096c651000d04ae30d80028253185400141258c1e001a090c60d000d044e305800682231824003410d8c0e001a085c605000d041e3018006820b180400340ff8bfe001a07ec5fd000d03e62d6800281eb16ac00140db8b52000a06bc5a70005035600385a50009034e00385a30009034600385a10009033e003859f00090336003859d0009032e003859b0009032600185950001031e00185930001031600185910001030e001858f000102d6001858d000102ce001858b000102ae0048589001502a62bf8008814b145400440a38626001204fc30f00090276186800481370c2c00240998612001204bc30700090256182800481270b540004091859e0002047c2cd0001022e163800881130b0c004408785820022042c1b10009020e0d78004810306b4002407f8356001203ec1a7000901ee0d2800480e705e4000406d82ea0002032c1730001015606b8004809f0354002404981a60012021c0d1000901060678004807f033400240398196001201bc0c9000900d606280048067025c0004031812a0002017c08b000900b604280048057020c002402981020012013c031000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9c623f8d6a84c709dc23c848104e6098c13884b28837014c5a8438b87162d4c20d8b5a8687249c495834307c105ee0f081c1032a05ea270c3f909c116260ef86230c3910c60f08431030205ea1d7cb610a820eba1dac1e107690b5e00082e1085e0b5a132c26516a914be3ec821b1a2e345438184c702ce2d420d9c1eb092a064c1048187036514ae5b0852f17a214aa0a3c1470295069e0d38b5e81b3078c06c45878f822d5a2c2c7c716ad160e2978b608a4f149c5b045318a622d822c0c84716b115fe4218b588afb21145ac457990822d622b8c7c516ad15be3ce8b54875b0eb45ae4569800223822b3c1f715dd07e60fc8b1c83f707ec2c0456582362d422b0c9e116b9157e4ff8b5e8aa327e45af454d93ba2d7205ec0bb169a02f22a5c00105ad15264ef8b5c8a8b000c308442983c205ea1d8c3b116b907b60f684288a7b07ac3b1411f823e2d4208bc11716a1046608c8b50823b04745a8403b83ba00ea29bc1eb036507fe0ff8b5683df07bc5aa41e983d22d52046c003011907960f28b54859307843934007800e0b221b9c37316b514d63cc8b548a5b1e4c5aa45298f362d52292c79516a90dee1bd8b5a86e30dc45ad452193fa2d7a28ec9f716bd050e0a18b528a2f14a45b045158dda2d4a289c1df0c3913e63788b52893f1b9c5a944998dde2d4a161c6e916a50a763758b52801300242c3422f8932127c5b5405380a6172c5aa40e18586038468f8d211a2e34546758b5102ae33fc6828cef045e334c0738cd481c30a7467f84f916a233ac677822f19a6038466a45119e0e0f4c78441e783ce2d52195c32b06660752074c0eb01d20752286c401146a0f92283cd9b0fa6367221bc43703a905260a48b52896712cc63e429d853a34221abc3571fad14061ab8fd489f30a746854481890232a223cc479197113ce5ae88f3148a276a277cfb10a163eca276cb5b05fa142420e44eb84ba2ea413044e98a0a13d45b544e196ba100447989e2870f3acc1c38eb489b737ac42a8dec89a33c1c5068f08899737ac42d8dec89932d5c45985d90f8d131e3f0822103b600140ec44c59c4e0adc71244c39bf237ec6f58ded1bbe2ef46eb44c1907e2d6225fc3e1172e0faa08acb51022e2e5408a44bd8336122a25dc199032e2d644568b56897328245028b6c86730ce45b044b796a2047c5c0811a896b140c0dc84cc882724a42dd8942877b1dbc3ba81d686ef2cac2e742b786ee0adc45a8b5686ef22dc5a9436d8822104c5a9829f8c961b9a13ac36d16c1093e0c783f48497042c090894084330ef45068b5c8407179c100c37716b5067e3c2878703ad04de0ee85b0824f1e043bc81d682473acc1c98eb48017080425a8137033e08ac6a38203053e09d400582190496093c6938d151a52334c675812319a6345465280ed16a1048e6568cc1024e33546698d171a2a32d465b81230d962d4a093cccf197a33346718cf7024e343213ac27519ba33ac679429f99d60a7c67b8d0f001634a225ac47f1ae108066c28d83096a35cc1008d74896b08ac6a182cf05b20b1623f8d6e84570b1425a829d1a1e08ac14f8cf8896b349414e8d0919fe34046918d171742345214ec22b19e633aa117c20b19b108ae105827519bd082e14e84b5096e08ac11784b3041512de2408caa896b11e465d44b396b612d42598b5318f6179c63c44b596ae31ec0388c78896731e40378c7a895b38cc0038e34895739b40028e6e89532d6c73d83311cf9105e2548b531e82105c7a144a99e820e2c7a144a39f4e2b4c7d4435786ae3f4c2a28fd086af0d5c5b0449d9fde07ec7f842b19fee00247fc429f84ea338c1588479049632fa13ac29f093a120413a449d88f232f2240cca516a202bc653447f9aca1e246b3447d96b6398417e8e5e88f737ac1498dec88f332d405d8cb688ef25144a585c30346076a23aca4114762db2238c1b103b511b65648abe88cf27645ae422384462daa231cb5707e204fc3e0445d8a5a2d8222dcb530cf6114e45986e6889329c453981d6884f1e5c5aa442580c60dc20c2c27b030a0982211c2a302351086249849503b1107e225844903a910765ad837706f62e241c58b52882b26744d381da881b2d744ef8c1713c101ee03d80850911100e4ed8b5c84fb09f40ec43fb815a045a1fbca23144a076a1fac25b1716097a1f8c7bd16ad0fbe2468bad090d01be0378b5a87b71fbc3f58b6c86af3f447e9835715fe2d721ebc85d10ae2db21e9ca1d142e076a01ec03d16a10f464fd8b5e86eb0dd45ad43c79b4236da1e1cdeb050237b21e0ca0117ea27ea0a5c14b16a502263b38880810f021c04482568777278c5ae436f885a0dba1dcca0117ee27fa1dbc749107d0ed6397872687673eec0fb8fbc875f10cc298414d829a2d4a102c1db11da278a0a3cb531722051a05dc0bb040a2d4a1d5ced71dd90ea67a781ed1ea10e3e7ee838e874f21245ac439d886614a21ccc9b513760f821a8c3511fcd0e3e1a88fe4871729745af4379885a0d8a1b7c5410a610db62988bb90a4d0da63768beb0ddd056e5aa879702b61e521b3cb5b09f60dda1b2c5470a590d8e5b0855d06950d7e3e687c486b71f343e88b6c86b33e2c24b8f8c86af3f442a88fd286a33f840fc8fe2818304ec0ed4019803203021a7c13502ba076a09cc13903b50d365aa8795180a)) (q (ReplayFast.packedGroup 6 0xbfe32284c0841733ac105426385fe014c13146939d223a9a348cd9b0fd23672016c565005a045a347cd9b0422367209dcb5f02762d62346cd3b031e34e21e0c3c116bd121e2438bc5091516d62e185b50c351a2e50586410a411a267b88f8085db2d7447a8b4905d91a1e31685348d0b366c3f08d9c8d0718ac5a946819b82372233acb5716b21d1c2b8815f074d19ce5ab8b590e8e16040af85708ce3062c12c466f9bd6218c6f643f79e0e0fdc784466d831611ba0a0c57d02821302335c3bb0266100a334c32f06520752333cd9b0fb23672313cf7d06b216f47c18f930c4d199672782eb1ca1198e79884071e65198672788f51ca104ee3218521027615f2247c491091d197e4798a928ca72134329465d97d2252232dc62903ad19660bb81cf16d902c605881168caf345c68a865582ce05b40ec465390a62db2328cee90c9f3bfc78a464d824a041c2c2463d9e2a3ca231dc0670be50bee17d854a8c73042c07e82c28c6f0c54290463587f20f8a319c525021a14a2317cac5159e2db2316cbff084d18ae20884be843308640ec46278b2a11e41a88501058a0e3c158448f891e2daa312c10702420b0a311c85103b518861f38bc907c5187e3b2876903ad18766e48dde8c37170c5688619928a304c4a346178c52144a0ddc1bb0abd04e65af8b530c9614840d381390a291856428857c8c2716ec0eb44f7891e13dc245461190a2190c2be460f91de266c4a345b5824a109a09bc5b5026d18365ac8747109e1602305c173028a160214ec4f917ea0a72304cac9060f23cc088c9430222252a102cb5d060e0c5431882048c0f0c540ed88ed0ac118162a385168c07135c25a44f189e21332279cb5d161613ca300c889011117fe07180e503a917f607181ef81ca17a20f4c1d70bfa04da0b8cb5503d22e940f7416f82e205bc5b545fd8ef61ddc0eb45fb837a07522fbc7710eda075a2f5c5bb026d176e02282ae888f29e42238b608b1305fc0cb8428826b2d4407185ea825f04bc09a8514886f18e42c44435864603942ed43fb886a10da157cb5105360fea153c2a7055e2daa2f9c04501ca06dc01d436f86de2d822f8cb610a8e08dc22e45ef847608e40ea45ed96c2150c11a85168bd72d4414d80a1022d06560ca84288bd3111422181d48bcb2d54273818b0bc707945d881e68413082410681d88bc302b41d645dd8a8214ca2edc047038600ea2ebc6770a25101e2038a4516b90cd619a833703a91756148825685df3d8c79b82ee8ba33c3479045cf9dc23bf22e6cee11ded172e75c8ece84ef09dc75145c99d1a3a8a256ce8d1d5112a625684a88b8f37c470245939be2382a2c8c4b31bb5163e6e28dda898b37146f0447f88fe36da15fc2bf1b2512ae6bc8d9288fb0afc6c642e79af23632166c2cd098a3aea166c27709563a9213bc47d04ee0b341738e5688fb11f474742778b1e09dc2c98e1c8b1f16342c88e068b1b162c2c78df28b1712cc2c68ddc896712cc2c58dc6896711fc2598db888ff0b4423f8da285a30afc1688d8e857f0b1c15f8d7a8b8b0e2c52f44c78fb2086c263457b94ca1742287cae70bf5128e58b8904893b2cb453043b3965a240a138cb2d0bed01e62878078845315ec114420b8416341413884a31a390b1e10582c7093a341a1abc3b306ad16562ca83568b833e1c7cc45bf9f123e5a2decf871f2d16e67b58f7a8b6f3dac7bc45b39e5a105a2d8cf051e3516be7818f1a8b5b3c1478c45ab9e063c622d4ced71ddd169e7578ec48b4b3ac476245a39d623b1a2d0c2e91d31089e70882268b3f384c113459d9bd237f22cdcde71bf916666f48dfe85b336fc6e8400b801636ba167c00b1b59082e167820b19b50b3e66b8cf085633fa415842c59fd23fb2070c0e11b2d09ce0708d94801703840058d98845709cc6be40e18b320b1416c82cf01c208ac6a2459984e636022cbc2731afd0ac67f582b086a33f7c1a843579f9a0d5a280cfc90a010ece7d283b28b2b3e8c1d944819f42120223ccf9f0901105e79f847885eb3cf417a43a99e760ea420b8f4887530ea47ab44c59d4212ae23e8e8a85d3397417442d59cb60b52169ce5905a512a672a82cc88fb0b9c25484ab1ca611f473144ab895639c2254c4a91cfd089e71182268597388416542c19c3e0b02256ce1b04ed0b9e2c982e7095a38642628e28895b12b471b45939c0616466f7858f9bb216366e1858b9b6a12ce6cf847f9b160b4615f8d76858f346c13842bf894611fc16882c71a7a346415f447f88fe35a2251cd03093b335c676426398d6098a17fcc6904c50ac617f82b1093a3fd2158c2b11ff90bfe17f84a3093a3fca251c2b11ff50ece1d98fb909463eba1d9c3b31f8512062408fb709463eb2240c3b31f8111e623c84171e9911e61d48f5a85eb0bd420b8f4a85eb0ea47ac42ef85de105c7a342ef87523d52174c2e905de11f473542ef895639e2174c4a91d0d0b5616a82e908fa39a2174c4ab1ced0b562548e8485a70b4c16a847d1ccd0b562558e7485a712a474142cd859a0b4c23e8e6485a712ac73942cd89523a02113c227059a131471842cd895a38fa165c2f50596131471742cb895a38f2160c2ef0582131471642c1895a38ea13bc2e904ee13147154277895a38e2139c27305aa03846a082cc84e711fc6b6427184e20b4c16582c11a7d) (q (ReplayFast.packedGroup 6 0x2e2410047899d66105475a478396b614240358370867b142419e46619c2e0a8c70a40e18cc203843818d9081c303846d447039b3636746c48bb51b0d18d61cb863484b71c0c38481da81170964045825a8f03192c39e477f8c961ada332cb551112199219ec55d06791b0e0df86c28ef719dc33c81d68eb32d6c035841106e1010e5af851d1842154201fc03f00861d6406c47779aea12ac5aa8da51b4e1a3c6c382e6824f2d5c09383f08eeb3c4478984d11de617323b0cb550f961cdc294471394a201c61c583e480df01c40378b528b7326ec5af459d9bd60a346f645998b3a16646f58ded1bc6375c5de8dd48b6f3acc4d28eb48b2f165c2dc4417882e16e2169c4170b6d0b0616082d284e709cc6d4466181c236aa2dcc7130b710ea63898f7685d30ea47868f2685ab0b5433082e91d351c5616a8e968d630b5474a43a987521c5217acf2b05e9158e5af8b150ac62d62285c50b16b50a8e1518b508bc300543b045d1818e17421cac329072a1ac22a7cb5d0a9e1782361c0dd0d851dc621786b08edf200431485d68b1306d42c444bd8aba12f22a4c54916b90bfe17f8b5889571634255414996a602dc0a446e78dce2d623b6c8f31592250a3b4cb61083e145a1dcc3b916bd1d9679482f48ec72d44023811c8ec317a4356475f935a2d823aec733059110e621c843b03a90fb620883ec81cf039c5a8475b96a605245c3814a8723165c2db438d871a0e445b545e785a211fc1e3868f1b0d0efe1df8b5f09a22d72038c0710bce2d5a0a6cb5302922e240a64759806a00dc12e475796a2029c25b40559e22012638a8f250751010e021805504b900fe01f804904b91a7e3e7869e842b08540034755900e20140eb475382c2076a1dfcf07077e3c223a8c0230042195c5a8474f915e2d4a31eceff0c7a0bd21c8ceb307223ad22e8c44911d615a21c6ceb51d660e345ad439187222d6a177c5d105dd1d365ac864310c60cc62be8c030afd05ae1988b5a82cb123c0b2816b0841010612c804104bd1d2e5ac8dd509b614ce6ef8df4858f2d4467582c684fb09ec13e448b872e151c29940998906026424545db96a20fe45a880e50bb51d0e5ab87cb0e8e15c23a0cadb15c212e239fcb610aba08c4295473d96b21adc0a081388e6326cc4db81d6845f37ac6f684cb10ca2db20a9c15302aa08bc18646a189a61a82261cdfb098637546ef436986d22d4a397c6990cde076a0f8c17f03e103060a0857d01820f4238fc71f06891ca67948f8305ea1c9e3898f748e432d540de872089fb13f42454725915e1302057c0af16a11c865aa84dd0e411c8e365800303b11c8602881e68e3f28345af405d80ba052a38ec17f0e370a6c12c471991fa120a351c2a304b1013602681d889e3252c08881af03b5088626784f08437366c6ce821b0442076203fc25900fe0972346c15302aa2daa332cb550e762b2c292439d96c215041ce407180e22d6a331c049007e095a17ec2fd16b50b1e10582c70d9233fa313c5430d450c1618286348b67151c1d644ef89de189a2cbc6630b650bbe332866305dd0ea633183a88b1b1a342cb44a98cc212a2169c66105a5098e34682630b1a382a16ac66105a9168633085a084e71a34139422b8d1a08aa15fc2630d1a0afa070c68d01c109de131868d0cc209da2c8c68d04c616422c5c68d04c6162a166c2630d1a19841668ece88fb098c346847c8e2f098c346858d1c0911fe346826308fd0b46346826305a10b1e3468263058d082e3468263041512ce34682630966378216cc00b05b11656277859486af13bc1ab448189de120223cc4ef08f116e633285b88b6f19942db42f58cc60bd220bc6631e5e105a38ac6651ecd1c4e3328f688e232d4406f83f30ac90bae47a82eb16b91c3e5a881510096047a383c3c31bf11c0637a81ed16d515262a68c130a911bfe5aa856f1802109a2f2cb5500a20a6c2f246fd96a20ff402381168df737ac1488dec8df30c7c19281d48def098c34682d1078e11fc2838d888deb0e041c18b6a8de30c0417b837a8ddf2d4408c8b8b02391a2e3458b5e8d3b153c34e46ed9d3e2d6c7608ec30dd70e1c374cea71d123a42373c5791816130217fc8af100e0bfa36dc3eb0c420ca42ff42cf8aee2c945b0406980d200ea005c68d059e1b9c6c386e10db6002a373c27300151b863478d728ccb3d742238f5e89df13bc5ad426384c62d42330c6610cca2d72331c66316a11b6e11580e08c0f181c5ae41ab8b76104c0d589448db313ec26646d78bbe17aa36ac415068d1b462838d748d9f13ec24146cd8316079a02cc1a5035e157a01ec059007a00ea365caa31542076a364cd1702ae3452363c12901b6075a362c1af034a1542308c61116b11b0e03186be8d832c4458a85308d7f011401d46bd934e0d1a35dc10502260b0a35cc0db01ae127a35bc51501fe127a0ddc1a9037518565ac863f0c29015e01e805700751ad627e84cc815311ac23480a9091d1ace5aa8ad50e760d32358c2e30d591abe4a281ab12851ab617c854a8d5706bc0d283d08d531c0437f8b6c8d4f2d5c3e587470b09197632e894a8d4b0e240ec46a38aba14ca132cb550f961cd41328be90add1a862678b6a8d3f1f2c0ed469d815a19c234dcf811f1d085e6cd82171b391a666f5885f1bd91a5e2838d8905cd1a567728efb1e21) (ReplayFast.packedGroup 6 0x369c40d429385262d4208dc2a30235155e2ab8b608ba303543c745c7818617422b6c0110bc106e621581b909ae1ad2217c2a3113107ee2b681fa872b1fec3bc42c1885e0e52134c06f04d109be17e826e841b0b043fb408d8f2a1fda02dc04b02a2083402d808c8953171c25448e9872e1eba11ccb530d1a08e45b54711846e028412c42ad9a2e3454156865685270a4c144868d0e2123961cb83f90c411d3e06f874f119d1c965ac864b0e49238e5b08231032a2352470c5430a2d237e78a8ef11dfd0bce179854a91bb0c3411f48db915e1ada30bc6490c2d06de0db81b503a91c5e38b84a88fb70c641fe87db11b32f443e144af895e3e2a0cac3a3063a10e40ca48a59bea164a0a4c14916a50b06452879484c7098c16048d7929230744a0489d8a1e227246ac5430872145a338c5430ce1234e17d804291a30f1c26248c98b1e1f641e345c78b220f0c2e346478bb20b0a1b4c64706d1194640686510ec91dde3bb881a903f3afc40f48c781ce17fc4408073118d172e39385ca917f3a4445f48a5919237d234ac3fd06a514ee180835289df3c5475387651d7a105c34a84ee8a5f176427c44e5878e14bc6ce42a59a2e3454452865683f7139429d83ff054a07ea467cc091101233657e8b60919707ac2c248c989b6375a297cd750a5e2d52462c8c509510ab6002825a832b06d40ca4143855a050a34ac81f0d2a0122463c2a30fe90ea61d48f82918b221c2e348c386322d6a460cd7516aa2d5c6c4868f114522fe75388a88e231c445b548bd8fee0f0c6fa416982d20592297c3c70bce14bc6cd48bb9c1a0b2a252cf8b094a3e32405c42d0842202a3e3c18b0f8d22de6d2881a916b1a1439748ab898e3672454cebd103d22960f5825a91470b9c1e34897846a08dc0ea489580a601444a14893846e19a2447cc09157d12be2578f8c91170f1c6e54887878e163a43eceb31d6a16dc4d08b6c90f71fdc6fa83c70df6086a43cce931d4d21be2c787c890db3bec435cebd103e3b92434ceb307123ad2433c7b9000a1cba3eccd9b1b3a086c0f187d88fef372c3fb485b8582372c70487f79baa1d2c6ef87f690933bec02a48479c120b02258c3c71b96377a03ac06f00e912be25784b103b11b2e7c586cb1f191ce64798ac90e7108e6155823e832b08e40ca4215842a14d2422c2a1081214fa421c8390b99210618e83e089e70ff45648b0b09e6138431487ad0265001e14b80068edf075c1cdc6470edd09de13b82cd073620fe1c38e88907b181c5f982048aaf155c41dc5390b051ce639c8a92907317241cd482b8ff61ff40eb4829941615221cecb61072e0e72141cdeb050637b2214c18308510b263a482c890472d543b58acb0ec11fc61c58a51097d1f8e47984668fc3361c3f08b568ef31de43a486808fc311f41e386d10bcd1f663ec87e103b51ee66f5828d1bd9044e0bf842881ff03fc08985868c0b2d841cb86048a03078c0ed438f8a020e3a277c7f1075213ba2f3c7e30f72179a37bc7e30f721bda2e5c7f109dd0e6e1cd85ca84c71ee43f182628b530e6c2d443ab87360eaa15fc7b9057d09de3dc87e304ed16463dc87e30b21162e3dc87e30b1511f63dc847c8e2f1ee43f1871688ff1ee43f1847e85a31ee4168420b8f72082a1e3c7e3078d12ce3f187b909650b663f182d880171f8c0058dbf1ba50d463f88350871f1fc41c7481f87363b4a40ec7e31b79206e3f18dba901b0e6c76a480b8316150c239462396c214c45dd8516824f177c09342a9909e188a0acc18b0a8611a20a4c2a902b20522404c0e907c10b363f1839b0f723a7c166480187863752365c4a503c61b2a3d4c7a90c011fde6fb8dc10b1d174e1448b6a826f174c09b45938b260b023facb5500a22d540c084e703cd1fce2e181da8fe33f642b18fda87373b241cd8ec916be26c4765439b96ba0e6c76547ef9bca130a3f6c2fd034209ba3f5c19d0ac6121a141c85505062d62146c291051a07620cac18103291f8e6d882331b651c1e5ac8dd71bc61c1a3eecb610a820e5c28b4233901608cc5ac47ab96c21eac29347db87fa0fa23e6c7271f0517ee0df85fa8f93171c25447c78a86097a3e2cd171a2a1c343858b6c8f87104406f83e487d3104406f83e88f831ee45a98d010d920b423dfc3a507c105ee0c1817a8f7b2d6c281832d06e10b1e16387b999a6039c66a47959b96377c3ca47b38d623aaa1cec54108660e745dd85308cdb135c33647af87f2037c1f347ad924a24a40eb47ab97ae11723d4c7ff1002075a143c301050e1bd23d3c31513d227c435b47a18f0a0b223cec1c103860c723cdc40b07e60f923ccc1bf037a0c72330c2c11bea38222cfc0491ee10b0633082c08953198425442cb8cc20b2a1fdc6610b3d089e330822684ef198413b42cd8cc20b32075c3fb09aa1332030c0eb00c200ea376cead0dd91a06539875c8ceb062424a846e894f37e426184db0d0104ce09989cd138e13c2252c4a5094e0762339cb590cea2fdc33947979b361fc46ce4795878637d213cc4a704f11d4e31987530a5114fe29f81fa8f272d7c505812d0a4116167598eb502461a9227fc5850ae201bc27f83708adf15bc5f485288f1f033c06986068e4722144488b6c84ff00140ed4279894a1c8a03ec6cf09f601f4246414d84fe09e45b540b7816e05323c5cb5b06f6)))) (q (q (ReplayFast.packedGroup 6 0xf6c0ad841b0f7a07041ea80690639070e3ce83a10a860cb43018ad103820c742ff8067007a00ec286841b12861864292815b11e61b540c7846b03c6108209dc79d16be0cb428181c1063a019c01e803b08361864213815b00b204940ed831503c604ec2af8421064e05ee17e848c829b0304587872281f7140c196879d099a134c11083a10a86180c0bd82310696155c2ad831d0bfe019c01d879b0836053415386a108aa093c07d8214827b3bec2408f110b3e0bc2084cb5f065a24b406c84bf04ea188c28b838b064e2d641198725115e192c0a0837d108a148433b867910ee239c18a81d7027a18ca043c3a5065a24b400c85030bda09d42a18b510c46145c25f8b59046608dc5af838b0816103c45786c10e4a192c0ce80430afa0bf417d85ff03aa070c31081dd00ce10d401d84cd15762c7c5558b2108020ffc184841b02121abc1818619091207f410e8451010e123a24cc4bf06420e2c46985fe845b09f401f81d882f708b40bd42c389322fec16144bd85fa010a109c21303b1017e02f837487b7281418a85c307b50126024886d1e2111565b5814d052e097200cc019164a2d821bec38b08221cf2178cf7d06b21a6a176c205062a1fda170c45509190a3e184876e85171fe445788808387070c49b4019865a15d400c40bf833a1ec40fe4091851e0a2c0ec408d8fce12e200cc54308662c942818019178213340e182e1046e1e7428b4019964e02345928b510a062d4c035841106fa10cc06c88e90f8602443ce82ed04421334178844f00320fcc1ff879d07462d4c06f854308661cfc0e0831d00c2040411f875b056a02fc01b8039047215541a241ed846a16220aac15503d9117e4d28b6c87b70f6c21342918af215fc6068b58821f029c08f40d9865a18aa046c08d16a102561198880811b140c1968575086602343ce84cd089e0364593808d164a22bc04a40d9897a2d6205ec28d07e90256196857516be192c28184330f3a133422f844f09a624cc56882210742150c17584bd03820c742ff806700761e6c20d86ed0f3a10cc0e0831d00ce0cb41d085ff007600f42818575099a113c25e845f074a0e8c1cb89330a860bac119851f09fa123449a819d05fa02540ec83a705da029c14882f1003224ec5af832d140e283438f80bd065a1e6c0b181010b621a8205ec0d9017a10443e1850d021e250412b86bd055124ee1dc838b07ca143408783bb0ac22fcc12b46ed8a7214ac193855916d61bb40ce848905fa010c1c5850d1576250a376c5790dce0a241fa45b1881e0f92046c54308662c9c2ba8b5f164a3f1c13a85ed0c46145c1938233046e3804281832d12663a242ba84330c0635cc25f841119fe082c2148b591baa08ac0708dcf1bc6129c45d86b1001616641a8838b16be192c02182fd0e4a0674457814109a23bc478e8f7d09120d6404f8459092a113c7b68657099a070c0ea82e31db633ac37b808d108e3a443768ead0d6a168c77f83ab0b623c541c887650b7a1c9c7c18f9306ae0ac41c784811f1e3e047b880491e223bec772890f11523a9c74f493988261122422c52116be1cf40a080e7062a18842e186250802250201fc0a7007d1a5e0a281730af1127e037806b093d14ce6e48533108d12d626e84b489b313644224429895622dc34b85e0853f22bc14f41c1838208d40cb842886fb025404d837c816f2d4c0a780b6926b064c24a848684f709ec49a480988222022170c2e101d624de0e081d4926b06241fa443580ce10d2499c57508662f0426681c303820b842ff8320925f170c4cf894c925b15dc5928b60925737d4165492390be09fc14649218716010a48bc2c7122d04ae09580db0891046602883fd0231247e5a88ceb0f81247676085a892371f2426d87fa8b231fec2c884db0f9124664798158922f12ac45b491591e6250a489c66f0df61e52488c895023d243e2c281e30f1124361f9848e92170b9c163487b9b8237545ac85e10c3a21ea484c64b0a4111b63d6846c8fbf0c543ef84b88d5b0ca435646cd85361b32483c72f00061ee2482c63f074d13965a98cff09c9240e5ac88ad0ff21f5a480c645093d122e118848a91ff2c2c414469580a21a52414c631105123f633584f1077523ee78882f487db037c1f648f98e2a3aaa328cec10ca1232e46587888faf2d643a3884f0fad23d60af81da91df2fdc1d3480d9d3e2d6c749880d1d4e3a241c388a890430a8c47542c58ff20aa441042b1858a0ac2475c7f9115a22023ebc3a717ee18323a5c74b108d096e68b825b1a291f563ea87d716d914be5a98b5701fe14ba1b2c60517b60d92463cbdb0a2d045614d824d022922fe10582e6917b3b0435a48ab863a0ce21b2c39706c921ee45e887b1bea0f1c00288b4913322fc772483b80a20ff408b481d9a2e05bc68a47458aaa20ea395ca73100a1cac3a287a0903737046e484c51179087e6cd821f1b392036256881f1d3e172239fc42d0a861cfa3fdcdc10b161f2440087168fef2fcc2b046f59416157a29cc5550a7214aa143c287050a1bd22e9cdeb1bda11ec2e947959156366a13ccf8b04f23e323c7c5d90b0d1ab61d086ac87f708cc46342d587f60b52113c22705a916861fd85a086a3089c2d042c586a20b122d4c80d0b511de64068eea8d6b2034774427384e62072070c0e110390b2e70782ca8bc3) (q (ReplayFast.packedGroup 6 0x112c18e46f7946a24521a0cb610a8210b41a0454d8a9a02bc08b46f18de20762376c0df0ddd0fb62ba832d07d911765b088c708b91b9e0ce819b098117de5aa85f70a491b3645680888d870bac48c46bd80322d521f6c39707d91a7614d869c80af015c0ea44d9858e136235bc6f70bce2d52357c8e116c11ab606980d10d92096c5a946a5878619bc5ac467d910611d20f4c1d70bbe07a2139c2731b3603841158d751ae62ecc6ce422596ae2d543e982248c4f039c33e426796a2014c13344cf87fa133a030c06116a913ce2798b5c86eb0dd45ad42ed85da2d72293c2310c4d11fe2938b50841b11fc10640a981522d6a01ec03d16c11a8661289388d3723545b04115822a2d4232dc0e70e9d1966585873882470514091411982322d4214fc29f16a5070622281c0896b0c6c25a4617935e185a1b2c36516c118ee3a28b608c6f20a45ae453991fe2d72281c53916c10cc61988b58862f05ac28142d7862e0b5a2c0cb5911de160211fc38b047d0b0e1618b528c170cbc31d460590c6248a199c3330d85178e39f8b608bab110c356439b935e0e6a10cc2191e0d172e00f801b0425169601280210425167e7b685ca8b27014c08b458986f600ac1b8456b8bc62d520b2c16516b90bd63ba82f48ab72c045838b6c89b31f8426c434d831e05fc1a6455796c2225c3024453891a2ebc24443ad8866180a16fc19f03ae1eb43bd85ea84333c241df821882d32d4c2ef867908a5059616f83ac82c705940b481630841068e0d181a5128d117e037837083ff2d5414d818b08be2ec40f240bf817e2ec40ff45278bfe1bf40ea450385fa0dc216bc2f905ad13f617b833c89b3361c5ab8b551ae6141c45140c18a4203041e840dd81ba2c44293434f869e0762259c1d905ca0cfa106c20d108d129e37d821284bb0a5c144825c888302bc03f429596b222bc373425f852a097a1a0c34116c10f6e0bf809104bd08761ed89990439098e6e487071bca129a106c2c70b1a364445b8dcb09660834131443f888210fc2ff426596aa1d9c13243ed87f20fb2269cb610a8610b428b44cf948a0fe447e44c38e66196a0a1cdd70e2d02e65a980b90285127e05082aa88032d4c68086c908f9086e2008b50842f2d7c52889088427366c6ce821b16aa141c5ab8217042512665068b5e88bf1b345aa445599d62d445a98d010d921fea131c2c70b1a364445b82e7078e206c6e0858b04c620042c9445196a62d7c06e855d16b2192c09d443585fa120a214c7ad0b8e075a211c5c30dfd106e2ce82ac881f17ec26e84cc88172d7c0a0863687b7194c4cd821c87272b5448a4375829e0c3415382f706e50d062ae8340869f108417b848c864f062424a846a85f7268422f42ab83161c6a06cc57501b10a9e1c986a4812f0dd404b8370850f0be444b423f85fa0dc205fc2b7017d03761938b5e8077037401d4221814e175210aca51027507f65a8829b107507361188dd483870eac2d5414d90c2076a09ec56b09b102461bf8385012104ee35b8138824705cc477860a821317fc1f140fb91121cec294409181220a1a075c6310589030617e841c815322a4406886902461ee43e44095914212e2043cd170e163452033c7cf0a69006600c8b2516c10066593801880c328241ed403d912e238200ccb2508662d44033808716a61f6c4968abb01d6019c0438b530fb60cb449687c301be1e6c1ff84110a1a2aec281879d099a0e94555877316be01ac00c82a3111221c443a803d0fb60cb420880df0a1a1e744798943083601840e0831c807b133c0e080fb0a860c7401e8061083604044a286af0eb608fc35e875901760aac15a82fd05ee030411c80a9091e0c9c0488189012a0d12075c0190ee62d4c20881c2812b00e40ec408780ce2d4c496832d00321ab42f6880880cf2c94219806716a101a65ac87550e49019e0338435065a24b428180690f3a0e8c075406980ce10d45af832d125a006413a83270a8617b431184990c962d62033cb51065a24b43018ad1010e1dcc00c854302122aec04a892d065a1dcc0438ad10c06150c0848b21163e2aec6b98b5f1f8e0a8c444888510ee21c443a8dc11c020b1c2148dc901f62d64034864b071629345ac879d07422d7c281832d15a2070418e85ff00ce00ec286834706e2106c17e86190d5e1af44d2814c80d33a2419686031ae608ac0708dc11b9a379426188bb0d62002c2cc83510a061e7426684d307422aec11083971db62d7c2688ef115a23c745ac8dd50c96377c24f81c106b20c742ff80690f36106c30c813b11e63db40e68b0f10fa169474f83ab1d5616ac76083910d6a3bfc78a87650e4e04f434c866f0ba6103c36a413d8b7e37d47be88471f063a447c98ea706ae22a41588ee5027a0e3a0e6cb5f16b2192c345837d02821b5209dc3a1038217fc1968b5f16b2192c3ce831d00d2106c01e82a31576140c266854315a204ec2498451092a0764053866312862914211413b96be2d64325832d07422aec3ce860315a2070418e85ff00d2106c30c894300b2291451d850d0f860df428a86b7161e1fac32c83a7039a0d3c29a40958e7e02541c581c2812b0cb44968b21163e1e742a1860316be2b443b98b59115e192c04a8b5f16b2192c457832d125a2aec3018ad10ee6039c43f813a812b025424f852b064e010c29082fd1412) (ReplayFast.packedGroup 6 0x36442f084bb1aea22fa09acb2516c22d6c3ed8cff0f261c2c4008d871b122c945b08b5b0fb633fc3c9870b125a0c645a987ff0c1630240e48b2516c22d6c3ed8cff0f261c2c6c487ff07fa014409a8d870c1624b447141c9830e2d64190831d0ff2039c2fe81c89003364445b85e1117e35cc6ba868f09751ffe5aa8d730a0e245a3d8cb250bc51726255888b1aea141c2e48d72889f0b6422747798d6e1c2c2cc87770f610afe3c982be8d6b3b0c35a47159d861de22d4cec30b5103be38a80ee8ffb1c5475646b18d6203ba3fbc6b11d590b2e6fb82ca8fe737dc42347e99bc637ea139c2731b991f9e1398dce801709cc00540e181c23732385c0e11b9d1ade070800a898b1adc262458f8d6e163a255c6b71b950b1e16384aa8b1b0b1c2c6420b841612aa279c3f909e5085610a8b5e8de31bc45ad42e785ce2d82164c82b0591152e3ff870a83d31dec0f441bd8a962d72089c1bd022508260cb8208820304045b04527885a149a218cb2516c106d60da84308c8b191440385d68083003c020412382462d6230bc7fd0c2d1f8e5b0819505cd1f865af8a0711ee0ee23dec5c3127e24f4176471b8ece1a7c38d452d96aa2224296444f8b32113a3d8c8bb044d113e22782268f27082c2c6477796b2375426d876a8eb70f943a2c36d16bd1cb61398dc1001637342cc42bb85762d522c5c023004a007c2b1834e83db10ac0f643b7915a0eda218c1970861050e2c581428b3f345c3868d148adf3db42d683910c7a167a2b2c56f16a9101e5a884070ac902e65a98411017102fe5ab82b7033a02fa266c4d70bf6133238ec7930ac109ee118827a8ddb0e2c51786bd87fa0c8c1f246038c061af2372c0ad0a8e1b0e11a871c8287246c0a146a386460c8205ccb5300d602e224fc015001a225c24f46998c160752042c08507e911a610d8a2b07cd04b609681310af9027e04f84688d0b063c05788190d4517de5a9877b11b5152e58587e282e705140b983a68a4b014c028852485c30b842a545cb8dda2d422e4c68f16ad16e62dc8b608593075c39682c88a0b207c74f85c88833106428280088aa31f2429ac5cb0f2e219a19ec2f90679112e325855085770aec29a41138896044a1b4c36916a5179e5aa80c301662b542dd85f68503217c1408b588b473a7c5ad80ef0b4e20fc358458385ca07622b5c6e30dca0fc229bc3fd023513961fe83190f8513665ad84110e8912ee5ab8d870a0e1e7a227c26311750ce610d862085cf17bc19c409596b21604458809485bb07843d6424389b2163a104c19d09760fc20f6c2f70926114a0c3c44503d9040e1fc81088203150c216858281df168c74f8eaa807735d401d8b5319fe082c3bb875b16a208243d8803b19fe082c3bb875b11822d446ba8b5519d613941738d8716b6182c5ad87bd112e0054334803b19fe082c3bb889701de0e8401d8cff04161ddc3ad8b511aea2d5467585e71a2a040408140ef9aea2d543ad8b5119d6179c5ad81871a2a2c9c2bb862101de040a104cdc1046237247008b591baa377c4238df50d32167415686b719d5061e1d08896820700ec67f820b0eee1d6c460877d16aa2d44081882116b635d467584e505ce361c2f381870ad9040e5ad803b19fe082c6ba87770eb623045aa87bd16a233ac27282e71b0e179c68a8b5301ce19ec3058897063a0ca410481010206061c2b642098aee18820c3c75116aa0b7432b8209030e05c42b581f3089e090c29b45238e9201a20e6cdf9039a378a047c41101be023a01dc03b16b50f1e16382e683932c94475827510222d7c2b1864b066100ee11b803b00e62c9c334841104623804423842d1aea2d545a880df058e1ddc255875b11820f1c2918397074a1f0c0478b5d16be086c6c382e703910f1e5a8823700e619a42088577097d07261e3887b1b36199c34281c90d860bb23dec00f002e225a047c6690c16210201dc03b0f7a225c04785d516b51ef601d8b2716b6104444b83a116a215dc25f426d8ac609b201dc03b00c62d6a01dcb5516a2011401d832f16b50dbe1cb836e8f6308c45ac462b82d6249c3158b5a8f3f364445b479d96a61dec48081d68f17380445d475b8462380442d4207925a081a2a6cb5d077629142a6415396a6054c3ad477587fe2432044c8b301111dbe5928b608e2f22bc467431b86361c5a3b5cde31bf11d6626c886e8a031e5c280474f81da34523a2cb5b05f21e0a136c19d04da1c9239fcb2516c108565a988af0c96085239ecb59115e192c0a042f391562d8216dc2db05e5084610887e916a9017e5ad83010a12017c378473986020bdc100416596ba02b42a381648e3f2d6c74f85850b4d1c6e39d879e853b0a745a9471789aa1b6237fc2dd05e50cee4d689b10d5d023619d808c8d671df45ab84b50ee62d52346c43d0dfd12865aa88890d65126e5ad81d9054e0bdc20e415382a6126c250868c8c3f04840ed42c98c3e0b22296c73b0bed0aee603852c8083060c00b88970a86010215cc023004a2d6c18d830105ee13ec3c540ab857202ac15b82ba85730adc15c448f885a123c237464781fe191a2eec3970bb90e4e2dd83928d0f2d543f986868a031a4428082128b630c642d8470b96b21d2445682a90b011c1e585885314422a6c0fc468796aa1dac34f86868a23144400182188dff137418d86d88dfb))) (q (ReplayFast.packedGroup 6 0x38043a54031828a08c404a8b5b16a200c45aa87730cca014c06b8acb11121cec2948633028a08cc5ac88af164e0bcc4728b5d161623cc5af842d0c960e6c59284490cbe058418a824d048e045c2a6821b1362119c13a8815062102560a28231028a00c45a88b5316b62d543b9866500a6035c444873b159614a43198b59164e2c9420880df11d22d7458588f316be0b14224865f02c20c5421682470c460e942a64031828a2d445ad860b006208ec4144031828a2c9c5af8b5b04662d445ac88a1115e192c0188b5d11ca0bcc59285da80632d644508145164e2d7c32580311d1222bc2c686b71baa136c2cd8b5b1d3e3c741198b51164a025470082f306a222246ba803b04aa041c77885db16b20bcc4468883164a3f1c2688e890a1201bc76d8b21017e13bc0748f9a812b22840a28b2716be0e6c01888f316b222bc26d8b5116b6182c284868f0466163447280f902ca188419c812311e62c2c5648b5904662d4401d873b0d4210b45498095092e1a040ce848905f2225a091c123020e095445b8d751b221a846c483950129048e593803111e62d6c0b28339159203f40748b2716b6059419c8621028a08cc5af8b59114222bc018839b16a2239407c88f31616192c5648509039a35d439d86a1085a2a4c04a8123092e1a040ce87eb091218442be82fd03b606c43ae41cd9f3605945a88b5b164e239476d814516be2d645928fc709a222840188e89115e163435b8dd509b6166c3058e9f1e3a08cc12a870b039a168411b8bb90bd21b04778873d0c221e24277419f889211b205fcb591d6a21f410e80be820f1c2c0e6878a81fb041c07e894082cb05145a88b5b0c160e8444b40f991e62b2407c8785033e112418487ad0b8e14e40cd806d91ee076c0918658806305940378b2716b62d445ac88a10c16051403682f305462224018406d96a20c6411a832080632d6c45788b100622d6c18c8051074217cc1ea81b700da0d1c1a481e691630b5c1fd416596a22d6c450860b028a03e40b28b5f0f0a0a3c000889691432d445ad860b028a2d4c00a88968df32c7c590821c8bb70e5c2ed8811062117ce1d1831d0df217ca2edc2750bb6110c420486990a2241205fcb0f017d20a62f4833d0bdd149e1fe831d0a4d1dfe6758b51117e0b446c487d705590946128831d08b917763bf8b52880b1694156416596ba0e5c5a88405030e02b40b28b510bfe07f2223c16b0a190bce3fc865a8337041c414414596a205145ac855d033617745858447085a21a45ac82f316b521a65aa873b0cbe125c2438b5a85e706d4216860b164a0bca223c14516b215742238a6f069517760a28b590aba2d7421685dc828b2d7c5648b510ff210b40a28b0b11e62c943ee88a107460e9429c88b1085a2d7c0a28b250fba2c2c5648a8310d222845a881b5063a182c5ad486996aa22243b988690c5122c645881b5063a182c5ad48b196aa22243b9873b0cbe21a432d85290bce1d4c0b08a0703520bb446983b908520e2c0f0850d0cd22d6a314c5e708920b1631488d3140e0b12450cb2509a51d765a887f91112196c3b988f315922c9c310833907fa02544a5875d02d620b449084be89df3a442d383ab0f661ad42d58eff09dd02561fe88f316162b243d6876d01ae0c2426780950cb105162168b5d164a1f7204ac145153a2a5c42788f316161fe409188a1116211d41dd8b1f0129234e31489af0a91233e18588c78c860c42293c527021117865aa8d730d2217820cac1950f552306468885e91571f24452c5051dc920066c88800900708cc40187dc9147194c2c043ad83c219a2074c32d0aea0eb205ccb5301d202e40ea48939dba22f243dc8a90e2921d62ff88e490df24d41a7486d91f21ad226cce9109b121a608280fd084d218e44588d089b31ff426c446b96b2375c1e188c4873b15d41ce409b813611aa35ac8bd0dd61ad2299c3c30a65217e1e1866090b7370440448478ab215545b5442396aa2b543b0869f0846076a0f6c4fb03d916ce05685b2896f2d4425b811f080e014c48a48458f5a1db21efc3df1e39210e3bb8dc104c51fde74887f68c472d841f085ed11261aba2a0c5410c451f5603787d490832d8444b836490772d5434f81db0b860aea19ac0af080d06e619a81b88a9f153c5ae426596aa2224132482b84360f92256ce93095920a607e894682b3135c0ac4485890a2f6c244481f8aea04223bfc8af0efd15fe2c788870ea21e5205fc57d066202fc2bf45858b0a2d6a182c0e30609206e12a84bb1ae91c0e28385e1917e221a0e4cd8703911406280888689b31ad4163ce9f1d4d08061008bc906e500565ad8017002a19a426c4255858e22dc2f08703078d09461288255022d149e192831d0a4d206644388a4901b1df43b985e516ad202646886610fe60f0c3d8454f87f2153a400c8b70dc2082a3efc7c910851bd644386e10b1d114e27d84528c832d7c32086f48cbf2b5432f47d580d60fc2296ca090faa1f7a0d7cb5515aa14b20d6c1ad035e251a07dc0fb16a9109645d85a286572d6c195842503a91f961e388868a5b16ec29647b19baa221a29ecb59115a130225cca0509720f5c3f2853c87e70fcc11c446f88de2f042354135964e04d2105c20b116e178438188be826b380409a8b2516c22d6c3ed8cff0f261adc2cc822711761ec43bb41c98f26) (q (ReplayFast.packedGroup 6 0x2b447448b251f8e08ac2688ef11d3e055449a890f02a5055676d813f16b2136c6ea8d7304561adc2cd870b0eee168421684d10ac60c4430887890b4e0eac2b788bd0f66041c19d8815102e204c2a48a070c6104fe5aa8b590e6a213c2b2813f074d04ae5ad8509006210b45ac8b5511120bcc01c857711ca03e400c8f9b022a2b447448b5f164a1dcc6b987f91e3a3bc474f81550a1210b45aa806b08222d7c5ac8b250aee222432588af0ff2158c39e8611025626c40b086df0e2d0586021840b05fa0c5c30d841506e5055649a81610e7a056c2c58101049a091c0aa41619db608ac268890f04aa054a0aac053061d054e7e38b5909b6375435b859b0e161ddc2d085a7075615bc45e87b3020e0402095c4110c45045608a8b5916aa2c9444482f30aee0ff409583a10202225c023824d048e045a095c3e30f560c9418f8896822b04541fe8b5f01f200e45ac8b5511120bcc2bb87730c9622bc3fc85630afa21344298b5b0c420c644d883e50716102c29086390d7628142138b210c5d04563ed8b5a807300e42ae8b25085a0b3c1a5405b8a1221ba01cc12b1de20e8c07c8031085a04545928fc7059e2d4c06f86c91a023c7470081951d122d6c208806b056a14240b081fb011e06d40cb851f09ee120c243849102a608e41f9879b06aa016c0aa8039084105866ea87930d6e2d6426d859b06a23b6c5af84d116aa35cc00c820b1f361c2c3bb88bb0d620eac2b7816109b106565a987db16b505863a584ab19d504ae21682cf164a2d4c06f8b5b0822188a08ac2cf16a6037c4728b5a81f701ec0d940f9859e2c945ae839701f210b45ad860b058200f207cc2cf085a2c945ae854116b2200c5aa88890cb623945ad40b1857e22da036c8d907d100c607c8577164a03e45ad803101f6182c16185ef0aba0652018c0f90aee01b45cb8b5f16b20abc32581b703962c9c1cd81150ff223cc5648b5b0a1203ec3058b0b01f200c412880b112521eb422481e10e661e8418e8a93033a081c1f08497071612f424240b1964e2e5c1fc81bd04362d6432588af07361fe44798ac9161603e43b68609129602c461089ab0f7e119c1c5836d0d721b1c09584c30e5611c454940b196b2192c45788f31592133c39e88f31592138426789e913da1cac35c842880db03e42bb80b116b20abc45781b716be072c593839b022a03ec5ad860b01f200c4340806d022a2d7c07c8b5b055e2c9c5ac88af006203ec30580e706da12fc0c3831c80db0f8c16e8b590c9622bc593839b0ff22b2407c83e507c606f43ad838b13620c7433c816103c20a3c224812100da10a216ec2dd06390b1643e8b0f0e790abe07c8b530aee0942058cb5f01f209445e88b5b022a072c4798ac901f60fa44d48a35124e2254058425196b6045407d80f9164e104430584bf030e0c72058c0df11e62c2c05880df055d02c6201829b016104565ad832901f603e408a81870bfd04565af81b7022a072c5ad825102d62d644798ac904360f3c1e4894b0df22d6432588af0ff203e42c082070af909465938b5b01f6182c07c82cf0c42061c18e4207885a1fac22b86c0822b2b240e5816b022a03ec479889516a6037c5ad8bc90c1603e41038187063904561678115079203ec07c8b5b0c160ca459288970a86117208ac0fb01f22d4c06f8b5b164a182c08a41b796b603ec30580f9059e2c9459381b705860b143f141b796b60b3c593803106322d7c07c84e516a603ec3058b59115e094407180e705e60db41518889097e0e8418e81b70fe909465ad82cf164e0c6407c80fb0c16061c1904115830e045412842c5888611142934299875616b208cc2990231072e59381cb16b50b0e221833c839703ec3058b5f01f22d741cb83f9059e2c94173862116b20bcc43880310d020ca442041bb9aea09520b0cb530c960b0a07dc0f90aee2c9407d80f9085a0d8a07dcb270eba2d6438a8b5b16be03e422589b1074610645908b1f16aa2224565873b0ee618cc5858b5901d61fe407d80f9085a0b145a988af0a1a2d64457864b16aa2224319849702c2072c3a981bb062a06a452683ad07a1143654988f103b60aa409f858088332c2c5aa8acb11121cec3b986330c510eb63f58418858b2d544448acb0e761dcc3198b0b01d61fe432d80fb0822179c47982c50cbe05843a982ed035214341d6842888972d544448acb0e761dcc3198b0b01d61fe432d80fb01f2188419c83fd085a179c47982c508922a4c24b81610ea60c5417681b103520c2432e87a102d60d0c3f584bf16a60e2c225475d81f22d742bb871581f22d6c38a8b5905cf0e5c5928b2711ca03942fe833d05cd1c5607c8b5b16aa22243fc865b164e2392350c21b07fa0e4a318c5650c6623d20deca0b0c6214e40de89b106711a061fc83970c6a0fac073836c8243048431c861881d7034c075441996b21fe445142b58ab20ad420c46758bd20cf40ea466596a619ec14f4195832a2d822a0cb61072e1502280c5010f91196667582d08be7375446245db8e96136205fc6910f2e02fa163c2c70e2912ce2a1823b096513be457879c80af19a402b427f9bbe12ac202888a8477150c33a41e79bda0a046f541cd804a008c2c240cd819603343c4416581a603543c44145803600742c2412396ba0c544694031806203e65928b60817f09fc10940959116) (ReplayFast.packedGroup 6 0x13643498edb16ba193c15f82f307ed166e5aa85c30f9e18b40334599917e1432033c06716a90c465ad8b59019a0594487878905520c422b7c33b1b0e2d5c23e856e836b170c0da459588e203a42d286670559164e35687948aff34040e48d8716ae10042b7c3e90da212c21dacd87117e090c35683b484ff09fc33384b080cf170c033435f96ae229c1af45658392361c5ab8b551ae6141c45f84b0880b11f4202455199fe35cc45f85e1080909fe67f820b04fe2d4a202ccff16a6221c20284568a0307340b285050a01150643585050f9114d63e4844c8a5f198429a850c8473146c11c452d84e608e2293c7e70471146e18787e68a2f125c3f3450d90c6217c3d887f283f321740fc4505839a05143dc42e98eca0ea417444f59bae2d641e182ae895b375430e446587d21982226c4ad11490b9e22684650a2d0b3e7b682cf05ce074c15881cb06b20c82185c42d061513be5ad84f507060dea174c41705d1133e15481db0e8e212a262c52f03b5054e224815289033e3c24044c38bc6210a0a9c75502a5088e11181d885a71ecc45e864f05a616f40e982b103960c843e68765164e3c72174c5c105d112f624788bd0c9e1d9420b887910d63bec02a83a90b82074c15881cb06b20c82255cdc106960a120a6c0cd02ca05320d7c00d035d0c3e2c6830f0675125e0e48793100112067ca848083a33e4c0e843219f260c82248cf731f01123e74987fc83a73e6c0e942c3923a0b0a23cc91d0b5511de2d485aa81d303a43f7447191161fba233c5051dcd112e2c98b5084ef09dc5ad434b88960d2a1dac57f07690f5e22583d6807300e45aa44578dea090a100c20116b505560618154889702c42e444438162362423e85c916ae23443708114885717ec346430593521efa178cf7d1ee63e047ca82f10609054e0a981d688332a2c53f8abe84470b94405421f9b36367410f822288071f642c840b181620cea1dacb571b120ed21f9c4fb09990f5e42d868f05090ed634787e482a71d241da414d9d663ad42db815307ae05345b643e981d2377a0d6c78f0629068e0d681a307810f9e5ac864310a20cc21f1c55b08cd0f863978999045d0f3e2778b52879335cc5aa8e8904ee20e42d28691121d0eb66e08d731baa163c5ac8b550aa21fea1d5c32d0db10e9e3a8811480bf006c00e805e86ab2d640eb87550e9216021a1cb5b0e720762142cdc11ae609546e48b55022a0b4433086fb1b82202433086a5017d083e6f58ded09961cbc432820e84bf16141c6828504bd00de3978660806b198c0a58037006a095a163c31d068502a65ab8dc10b1a038419d82631baa37246ef8b5916aa361c6ba83c706aa3a7c3d9833d1d223a9c05482c686df03e41b788bc805f00bc0f2439d846608c4392438f954e109a140c2810af10de61bc8b6086c7370441c81cd028a16143dc836286e722f435a81cd028a1ee433043579b0e0d5c5ab43638ea20b3219ecdc1067637246c38b5716aa35d41e3833c815302a41b188a886df37040e6814502ca1ee43ec881886c707340b288c886af2d546b985070fc90d5649586fb12560b2c3378795110d0d2e19e834b11821b4408a434b90be0cf66ea8ddf16b2198448988088677163440d43258d5a02fa174cf9b05d101363778757009904b609681da84a7094c0ed430f861e0952190cf9b08f10c7e1fe862086370bf40ce8484860b12040e88304862f37ac3e442dd8b9a0b72188c5810c2212543f54031964e00c2187c6e10f3d0c160e582b085e73bec066886a8163082c37080b085d3074c7c982e9056102365aa80610e6a02342b242e988f2072a173c35905b10b3e7b882ce85bb3c4417442d98e4e16fa167c7271f090b0e77f85ae857f3bfc78b42af8d6e166a005c00b0b35094616c859a849b1adc2cc423980161662103c2d90b31074e7e3859483a33f1c1ab41cb9f8e0e3a0dec0af0a2506ee10d82cf14520f9a0dbc1bd16b906d6444871a81d7032c07541b3940a14b20d7c013060906564348b5882c316cc5ae4155816606ba0a9c1d303a2268442c83d7082904ae215831a82330e745b0411581d21312089c235022503e64368b5a81d30954255403180622c945b0403995a216d2018c031164a178a018c5771de204647448031085a0454347803916b222bc3fc8b5f01f2134478e812b01be196c700858d19fe22246ba81bb0e161de43bb88bb0d622c947e380e916be2d6432588af0ff2204418840e986de3b6c1d58b5b01d224d47cd877f0ade222c2ed412b822a2d6c3058153022a2d6c305812b0a3e06d418e412b964a04645ad856316be00e45ac864b0ff222bc188873d022a00c442a81b3055a0ce4675812b022a1a3c12a88b71aea0afc67f8ad10ee622245af803916b222bc3fc86110e7a192c07c862b11022c7c59086df043a11dc021412b8b1a18443c488e51db603a47cd8ef11d1203e42688f1d02563a7a0a9c153030e0c720a9cb25085a09d2095cfc716b2136c6ea86b70b361c2c3bb85a10b4e0eac2b788bd0f66041c269411996b6179408a860b063200c427383fd085a07ec5ac88890aee0bcc3cd83e30b620c840c081b5032e147c28d8487091e058c08c411580722d6407c8f1d16aa22242bb82f3022a04ac67f8b5b11ca3b6c5aa80191f362d643fc88af16be192c4448773027e35cc1058031085a))))) (q (q (q (ReplayFast.packedGroup 6 0x192c1d28521002200345aa801916ae1d9c0d3868b0d3e06b4553804305fa13ec0e781390ff20e8c1d088ad07fa04ec0ed84110f860ae42b0832b02ae042c0be804d084d073e39f800d16aa004400c81390ff220145af83a516ae1d9c45683fd0646039c3768a3310e61f0c2d88b530c961dec3f0838f16be2d5400c8b530c9604f45ab8767115a1f2c353874309f6073c0218aa705fa14a4101818f0122103a1c7c1cf00e21a2c18a869f0c720e3c2c9440f8a860fd209cc1390e7e0c8c555887716be0ff451987c316a6192c07386ed074a00345aa801100322d5c3b388ad0226073c038868b034e0c5434f8639084d0dae5ab8767115a2acc3a141cf8bf62d7a09cc0110e7e2d7c1d0800d16aa00645ab8767115a180444082a3039e221409c80df07aa17fc2fd84fb00221cfc5af8b530c960e94191836b140e0f0406082fd02fa0104180436b8e7e2d7c5a9864b001a2d54008801916ae22b43b38113074a04ec52d81b309f62d4c1d283230782030417e838502fa1bc455981e3098904e61fe832301261cfc5af83a5001a2d54008801916ae1d9c45683fd064617ec559874302722c9c3e1413996be16fc09c411395661d0a049c38b145a0f92008cb5d072e1dba006c00d01261dbc1d1842a801b003425a8b57115a014426e83230536062c33783a1063a0e8c3cc877d081e1c842858112801b2c9c1fe8323001a00440df80e5081e0dac1f246899b122d5c018872c8d0336245ab80311b8209ca0e5cb250395172659285c883a32c940e845e78bce2d822d9cb250b650ba659282e8897b2c9425e44c3964a130a178cb2505e1074e59281d2859f2c9416742d3964a0b4a1bccb2506f1188e59286228cf72c944204119964a0462080cb2502011176592845c86832c941a04557964a155a269cb2509a500f6592803c86cb2c941b2463b964a18ea281cb250a05178e59285e28cdf2c945b0466d964a1f72332cb250ed109d65928274875f2c941d7452b964a14aa298cb250a610fae2b18b530fe2192c1f5866500de010c17e836687d72d4c3f8864b115e18841f5804301ce0bf41b6806f06cd046e40381bd02361c5a2e4c5c916c10136151804c8cd721ac23d46638062370223dc66b16bd01760c986e700ba076215bc2b7115e2d4c20880df00d62372087c663021d0d3e30580150b9d0a266f58ded08f61bec2ce8289069d19ae77884d11091199e22a88388c7f0ff402645cf810a061c0ea43f7837a095a0e0cb5316b21e045af412f96a62d6431f812f0af9017605d805c813b02741d841b98062070404281b8842b2d7c5a9867b0429040e0078011066e040a199c333063907c65a8800d0026038c351405d80ba2d4a089cb57022607c40ce83f6842b2d645a9873d0429135e24981630099122e2a383970ac6122c3608b5885eb173c17a41518d260f0a02ec15100b90b765ae8edb09a20b720bec4fb087a01f40be807b0a320fd2201cd87117e2d5c1a58402837f06fc07286be845b006c01080230459027e26b818b013e19b2304cb5f062a1c740ed455f96a6340436480b082c3361c485409d813a05821f7c55f0a420bf42b18421085a0fba225c44b128d0f0e6e083c28ac329442ec864b0de5125e3f9866103ce163a165ccff092e18743c980e104c62d4c49582cb0b3a0ab4202ccff080904b64798ac916be18244a583150d5604b42b045ad816a16b2173c5430d360b9c388465f8c9619dc40381bd022d18de5a98b5f0c9617dc3aa840a8c6724a436b44478c32111c4a0462f82a602d431641b38e8206cc0d6462d8f5a1402309c3a513521882291cb590192148a280c61303d111ae1fe821791861c4a038cb5f0c96085c038852084f7150c6c38d73117e37045aa859916ae141c226846b0286345c68a87510e1205b443387c9074e375413d85850b3221ac3498e9e878721ac28085ae822b361c6ba88bf03922d5c6e0833d078604520bdc17b0abd180e219832d0c0518a651a833888832d744658585141619ac2b085530881184649386f68bf7158c58881008bdf1b8c1344037806e1a4a244c26d091100c60188b508bcf2c445af459984162d5c6c385070b31153e38686ee894f0384131876b094e1e7a171cb5d05c6153a093c0c3024d106e67f8b531b821434330847d03cf079c20d449f84aa18742588dc1093e0f1a157c2af049a136c6e080e088cb1d4437d8464805f2d5414d804b005e1bba2f0c38b079d176e5a986c90f823404255820d093f00c46c341159aea04545aa40858a86127a040c0810109172621986ae83a31f340e841b5819e2b540da44038d26100a279c03109e5120607c8e9e88ef11e43758476874f361c1d38b5683a3074434484808b7f2d4c5ab85d901fe0a72075cb0b16b2136c6ea80311b0e2d5c7008d010afe1984349840310d603ac6ba45b383a2120624085b28b6b23ec7788efa880737545ac886b114a07340b284028b67072c158c92d0561049e5ab80b3024d16be43c844d107e21aa19acb5d062a076c2a48005061a0cd22d6c6b9108913ce5ab839509e50d3e274834e8b570edc18440eb8f121cec44480ea8b532d7442888cf0c6d094e35482528b4302bc22543a796aa35cc38141158cc20e9c08a86608b272d5c3e7878e822b14342c98114835b2d5c45c874303590fde3e9857085e7044417642bf9db6) (q (ReplayFast.packedGroup 6 0x72a0fdc0b50a45074e23b8b5a837f0c141cc8b60830b0c2c466418187ae022a06ec0dd0bcd05fe19b81be82ef0fb45a8416f81ce11a20a1c43b164a17b209ac39f164a17c208fc5af16b503fe0fd8b5081ef17f45a840f3826a2d42078c2af09e903b61d285b880fb01f401985190a3e0202074c263089e1092048c44d08f501d65ab8a0714120c541298adb01fd017e014813b02ee18fc08f840716da014c56189a511ae18644ea86450f5900ce244848c805300a41d0873e805300a41cb84308053001c39f400d913211ea003c3dd16a2037c5af8b530c9622bc2ff80e5001a039c1ef83cb07b200cc1ea813b0bd201d45ad80070052039c5ae8b5101be078474f83591efa2d6c1c38cff0f262d7c5a9864b115e13447788e011db61dcc0558dc10c76060c2fd85430bc6040407083f50ab202441a3806f053a0a7c0e5805f09ce137c6b9816f103a082c0c284c3089e22ec2d380f90386193c3b282e90b2e11ec03b85af0f9a3db407484df103a139c14b870119d612641d680c10a12361a074c259015e191467587ad05be0eb42e384ed1b0d017e5a880e701be2d6c5a987730156060c2a183f50202156404885e31baa33fc3c98dc101c22d7474f838716be13447788e011db603b414d80f701e235cc1a98ceb1a2a082c0c2858f01d20b44172844f1176169c07c81c30c9e033443c83ad0f92361c02f87b881db039c5a880df16be2d740f08f7d16b62d4c3b980ab0306150c1fa81010ab202441a3806f053e178c6ea8cff0f2637040708e9f06b20e1c2688ef11c023b6c0208259015e03b4079864519d634541a987ad05be02c417285eb0986113c45d85a70386050c02f84ed085212ca0a1cd870486022c23e80f90c9e1d94066859710f201dc3e487cd120e3db447b85c680532d540c38b570efa00a447587f90bf6178c408857c80532d540c08b5103f6139c028854302020a6c1fa855900820f6c0f283470d2a00a4041858280eb2d6c1ee8b5101be2d4c00680e707be0f64019813b00ea2d546b98773015606147788edb16ba2d7c2688e891c020f745a880df19fe1e4c09d803307b20f7c00680751ae6082c385824d06a2039c5a98b550ee602ac6e0826311761ac40e18e9f1efa1a4c07c864f028600641ac80cd05d211ec43581cd02ca0a9432c414387ba2d4406f8b53115e0f6409d803307be003403a8b550ee6039c2ff8e9f02fe22044038ef11db62d745af84d11d12380467f87931ae6082c385824d06a202ac6e0826311761ac40e180f90c9e1d942cb86931efa07845ab8d870a0e22fc1ac85e3019a16f46ea8aab078611ec1d481d105e23db417787610b9a18cc316842905fa23dc675817d04b6050c1b141cb89c6072a048c3490122072e150853e834f35cc2cc41859b82037c67f820b16a638042f18dd50c3a125c675417f9de23b6c5ae8b5f09a23a247008b5101be33fc3c98d7304161c2c126835101ce2d4c5aa80ab1b82098c45d86b1038603e432787650d260a8c675817f0a0e061400c8b5101be33fc6b98d87117e3bc476d8b5d16be13447448e010f26082c385824d06a2039c5a98b550156370413188bb0d62070c2cb8f7d06b209ec0c185430bc616f423d82591baa0ea417880ed110e0bbc68a891b0b9a0f242ce8362830b33ac1518ef116ba2d7c2688edb1c022d4406f8cff04161e4c3858dc104c622ec07c864f0306150c06682590e9e0b420bfcef116ba2d7c2688edb1c02082c3c9870b1b82098c45d80f90c9e1a4c12683510d62070c7be8b571b12006408940cd9efa380476d80cd16b9044e45f80cd86b2178c1748dd5078611ea055c889051501d65a880e50bd2037c5a988af19fe17fc5af8e0101ce061c5ab8d870392145c05580751176098c6e087f90c0233ac6ba88bf0b2901d67448e0119fe061c0e48d870a4e0d445ae8b5f09a23bc476d80ef03863a7c7448f7d16a62d745af84d11de23b6c07c86930c9e044c0c38b570c9622bc03a8165019a1df43fc85a911d6220c2678b21163e2c3c43e411390d611ec1ac83f305d102ae5a885ff030e361c5ab80df16a6192c4578e0101ce042c055829b0bf6178c3a382810f8d042e5a988af19fe380426d87f90c0219846758d75117e09fc2f18dd481570a6c6e08d8716ae33fc5a98ceb022a022c2838d15055a106c07681850959022e6c38b5708fa12aa03cc7cd00ef16f40e9832103960ac203acb5103f618ec0bf829b0a860404020855904bd00463b2859705d21b2c167400d88620e845a882350bfd001e5a881a716a2037c5a9800716a203940ab873e800f2d7c32585fb16a210fc35984fb01ca0c8c008873f0272013400c83a5063a1fe40038b5716be1f3c3e5813d062a0f0406082fd047e0e141c1838106fe05f403781d9014e2acc10486cf0a32211c0c1808a800f2d4439f801116be037c00681390ff200645ab80e5063a0e9421f86b3115e0c8c00382fd07a206b455380750bb2044c18a4075835a2d5c45786a7053a0c54382810b084e22443a0400796a204f427d838b083a0dc42c484ef02fa13fc1c0830100de01d40ce8835053a01dc03c86cf02ce08a415e8559108e08940558091000d069e0068b5482af08d418e413b874a16e2026cb5f0c9613ec0e780110646010c17e804d01be0f5422f829e809b00440068b5500320dac39f832316be) (ReplayFast.packedGroup 6 0x8ac078835101c21dac45d86b1077e070c240864f05d211ec22687c90b1e33fc20882b90f7e0d5c03582b50dbe01b40a785090cee19e43b2859700f21124479887f163e2c845aa8ad116be192c05388af085a078c25b8039111e197414b85630daa071c3ba817b02e61cdc3f584b8804300d45aa8773015637047448dd516a2029c37d8e01006a35cc0768ef11c0200d46b9822b1baa03c41a886fb01c21dac45d86b1077e070c5af88af16aa1dcc0108323124a24a474f87550f66220444282550c3a19841b986930c9e0ba423d8049058a21aa076c0ed0212198430e825482133bc47448e01045603c41a886fb01c21dac45d86b1077e070c5af80210902193c17480490d263a7a080c39707f21dc40a1810881db3bc47448e01006a35cc11580f106a203843b588bb0d620efc0e18b5515a21d441918b510d2233ac24f86610902193c3b282e90b2e11ec03c844d0f92163c4438cff078e053c06f8d89096e0a8c411408d811a08dc11a866916b502360a3808d06322d6a046c42d125a19b476d8ef1077e3a2470080351ae608ac7be835916be0c8c09480ed0746178c6ea80f106a21bec08085fb011a3704070876b11761ac40e185590a062d445938f1d04aa187433084d90c9e0ba423d8b5b1d3e19a4349804110d60a5c150838c828f178c5ac40399de20efc74480351ae608ac6ea80f106a203843b588bb0d62070c5aa87730ea20c8c67582550c3a198426c864f05d211ec22687c910fe21dc2c7803919fe1b7c205408d806a2d545688b5f0c961dcc0f1832300622c7c3fc888901560a545ab873d1642023433c83030d0e0f0447b8348825324b4269410f84ae2ee413040b78252103201acb5b021e1cfc05b8b53028e2d4414d8b2716a6104421680410316150c01a857700c60c7431140799eda01e20a3c0df16a102de39f810f16a62d441108edb03fa043c5a98b5b0e7e2c9c2088b5101be053c216822d0aba02dc0a3814904d60acc243877500da0d741b08482845b3bc41df873f021e2d4c5938b5116b61f6c7448e0104720d4468080310392361c3f384c311761ac40e1835916ae3df478e828316be1d441918dd5120633ac2bf866109b2193c3b2859700ee1f341d48f6d08f603ac74f4221964e037c5ad857711c907f62f18b58821f1cfc4968b5f021e00c45ab81fd0bc6240a0fec32316be043c1cd83b500622d5c11683950f5a23cc5648221164e2d445ad88e51db63a7c6c3830f0a36136c11c8e011e3a3df477883bf098622ec16a85a3038638046758d870a360c3c26188bb06b2078c3c48ef116be1d441df802116a2029c14d81fd0bc60d547448dd5029e1ecc67f88bd0ade193c33082b083cb078c3c4830f1c023c747788b5f0ea20efc0108b510c3a198407c84bd0c9e1f24174825303ca0122158c2e905571a4c024422d84422d7c5938b51021e2d6c4728edb03c600c474f8d87061e146c5ab82391c023c747be8ef1077e3db41ac84c311760b542d181c30722029c0fe85e300ee3a2448187cd0f661e243284221876a043c3fc8b5f0c9622bc5a880f70052196c4968811056209d2087c54316a2029c5af83b5085a062c1558233115e2d4414d822d0c9608842be80a70d8615dc3608029063a011408743b58bc62d62116c23104590e961cb83f902861b6a1cfc53508f50e6626888de871f00540c381d48533136414c438596be3bc416142a783ae2d6c16f85bb00de251c153820087073ad44988440850f1d143ad8029097d02f65a9864b115a19e42ef81690eb600a43f8401d804a00742608579046602f2111c52b050e12320d0cb5916a62d7c3258169115a07ec021830903420a2a0f2c7db0dd1020e5aa818b16a20a6c1fe84e703ca00bc041822284fb07340a2821304f90e066758b510802247c6c3837f9ae60de6305825886d7158c21a430b86162d62182cedb0cd50b9e49681b5064507fe1b58b5e836b00c41bc8b59036a2d5456485e5010a061c14d860b0cd2096418e82f90ada0b9c230845903fe014c308830485cf2d4459282e6860b08cc5af8509030e023c0198b52836b00c46e08d75045603841268b550d1e3db45a883590bca3a24700835106461cfc0c38085036a178c6ea892d164e3c745af8ef109a233ac12a849f04c622ec3588b5b0c1619a40478259063a2d4c67f8771092e3b6c0e184d90722193c7be830486d722bc32582b086ab101c488435399d60d1a11cc0311b0e08e203cc35900f10d260188b5711661dec3d441f9961e07e2161c4790586134444943478b2212a45ac433796b2375c29942d19ae62d5412a83c705a109f66e087b904fa17ca191cb5116ba24b439f8b5b164e23941cb80e301ca10e4171803c8093243c2888048864308bc3e484bc861722b41aa43058e5201da0ccc0310c16225c34e409d96ba02b42a3839707f2027204cc55d0332026204dc49301350226151808885a712441ac85b2835f15d45a881af0aea2d441cb854702061992168c61d0a5d0b3e00983970a8e15d411a8664857b111c5a841b98aea180a0dacb510aea06e2065c0cb03690ae651a882a8563158c2ae857c855f24b4169429d87922d6a145c63716b10a063048b5c84ff26bc32f4153877a054a13dc30f0835043e0878b5084b300c42e74253880a2d42114c6130ebd00be0178b50844b0ed41ab41cb8812))) (q (ReplayFast.packedGroup 6 0x2d5404b802301b2104409d83a3074207b45ac88ad09f60bdc249858b090a067427f869f1416190c060832b00ca026a011c1ed164e001c5aa8097004e03b45ab8b531166026476d8d871ae608ac25d85271c02141c3858cff117e11c445d82d516a23bc4219877d003e008c2578f6d1e3a009410c81cd16b2375435382ad19d608341a380ef091e070c45e83910c9e1d94086847b089a3a2426a82e5067d04367b682d91efa074204ec0e7172e0a1a04cc32d0aea2d441cb8635023212fc073836d16b1025e04e8b50804f0cb42198b270aea2d44013839702060b6c01e402781da361c5aa8d73045612ec2938e0116ae141c385806f0132025c67f88bf08e222ec16a85a316a2176401386ad000e0cb4675820d01a23a7c5938ef1003e008c2578f6d1e3a009410c8edb01f2070c32783910eca0b647be84fb0686074474482aa812f01bc196841109f6025a04cc32d16a6104427d8096804f03b46c38b551ae608ac25d85271c022d5c283870b19fe22fc23888bb05aa168c74f8007086615d45938b51065a007c01184af1eda3c740128219039a00140ed826509f6370404e859911f20e141c88f7d0b7a009c76d839702060b3c16d8874804f3a7c77880f90c7a3a7c0e68023004a007c0e8847b10d61a4c1a18e88800f03b45ab857516a22d6c1968027023a0e5c1d183a116ba23cc00380df08220ae404c40a3824a043204ccb5b08220cb427d82f715921df404b837b065601bc1c480a31296121455a8208800f009c08e839716ba23cc0768b57000a2d4c45980991592001c593857516a22d6c778801f004a08640e6811d072e3b6c74f80271d1238040768cff0392361c28b812b1b82098c45d87b3117a193c011852706a21c7c0e18f1d0eca105c1d083a3065a129406886ad0d4a33ac04586931efa012421e84fb0b7a0ea42f182f11baa0bbc26685cd075a0a72003c13f004e2b240768b570efa02641c58b53023a0e5c5ae88f307422d6c1968023004a007c2ba843d09f60bdc24d837b0146114c2428b59033a001c08684c8827f076c5ab877d07160e5c5ae83a116b60cb40118025003e15d421e84fb05ee126c1bd8097014601bc229846316b22ad400382b91295043608682bc825703b45ab8005023a0e5c09d853902560e841d18b5b065a15d421e84fb099902662ba8b5b023a0e5c07683a1074604ec1968b57000a026429c812b087a13ec266412b96aa1d9c5aa8889084504a60d38b548133178c5ad843d01da2d5c27d877d023a2b2417b839716ba23cc2498b5716a62d6432588b3072e2d7409d801f000a2d4424684850ac6147c28c819d03421a2c2908291013218140ed824f0d2e057c42b8a930ae22c1c3a0409996ae2d4c4598098823b2c9c2ba8b5116b603645a9843d09f60bdc13a855d16b2124c019823309a5026635d84c8804f009c2ba8b2703e22d441fe8b5b0c42039420f8275013a009401183010fb60cb42ae83eb16b1009e5ad8b2716a21f6c5a9802500460c0419680ed16ae15d4013831d0dfa055c27d82f70132080c20e8b59039e0a7a013c57516b60094196802306020bdc1b380270255045e5ae8b5502aa128413283090f7904266ea8b591b0e2d5c421876b116a1e7a076cb51013a06e45ad408d80a60472027ccff16a61f240f383ac807337042868150806b07dc391402185460a6c3668b5480370924122811680232d440108b530e7e2c9c00887db16b50046010873f125a2c9c5a98b5101be004476d88e516b500465938e01006a35cc0108d01041608ac38584c311763a2400886fb125a178c6ea8dc10c3a1984778824d05aa1ac47be83591e3a1d441df83230386120432782e908f611343e48ceb0b1d004639f8b271c0200d46b980211a02082c115870b098622ec12682d51d121ac45aa892d0bc637545a98f7d15a22d4406f8f1d0ee61d441df801b00622d6c1418b570aca23942cd86611db6120414c8b5500622d5c2838d871ae60c8c778864f002211ec1a9844c80431cfc01085e316b100865a88b5b125a00840208b1f164200d4216808d125a2c9c5ad8b5100420ff45aa8ad103961f6c5af864b0bc6029c457877303c60c8c3cd846b0b621884114804f140e03b401c815b00a61bbc0b381630a2a21fc39e87eb0b02057431840ed80c20c5443b85dc809f0e841d18b5f08d6072c1fe864b0a86029c21685210772158c2fd82fd046608d40ab847f0ec60a5c11e804f02c60d142748032808310b4072802905ae00f201cc3a107460a8c444804108fd00865a88b27011a2d6c49681011db62d7c3258ef1006a35cc11585e31baa03c437d88af1e3a38041ac8f7d16aa1dcc1df81e31d120d445908b1f0042039c43f8877007233ac6e08031027e2d5c6c387890a0e3a7c07682550a36127c2d38cff108624ac0e1841100da0abc3df84f31ed903b61158dd501e20d447788751077e0c8c105870b108622ec35881c308ca1204327834701220ba201cce891c0200d46b9822b0bc6375407883510df603843b588bb0d622c9c5ad808d16a224b47788f1d06b23df45aa8773077e039c33b863519d63b6c12a81c30c3a1984240864f0eca165c03c8039124a1eb474f862f0e5636240f240398646039c046892d16b600d46b985e31baa33ac3a886fb1c022d4459386351db6095430e86611d123c747be83591de2) (q (ReplayFast.packedGroup 6 0x181c08380950a961ab435884d905321dec675864f072234043b285bd068e02440e84023800610f42ba8563004604ec13a402381322d7c5ad841116a60e6c5ac800317ee0e2c0b489030ff210f427d877d1626158c4568b1f00562acc04c8b5f16b610445a98b5900062fdc1c589030ff22c9c196843d0aea13ec3be856300ca025c4568b51004a0c541dc82fd0d9e06742c083f1055201bc47688f702fe0bb40118a4503c20c7429882e1103d00ae5aa888915a2018455c859b07720b2447b871903b606740ca40258c8e2d4a009c3fd0125000e2ba8b5b065a004c5aa8ad1013200ac5a9841116a2037c15c8b5f037e1df4032809716b2001c0128063000616746e08b5116b600ac5a980131a02019c59387da80cf2d7c04c84d11de2019476d8e01012e35cc5aa85991b0e145c0e48843117637541d387c90902193c5a886c91efa3a242268efb11f601f2031c7f90b360f9c41e400396be026426880651db63bc470080971b0e00ac68085170392210c45d8dd50f2603c416a80131ae62d546e0859901de070c1d38b51000e2d6c19685750efa2d4c06f8411037e2b4401286c91efa2d64186890f000601c43a48abb0aea10441968b5101be0ae45af81bf140e23b41dd85530ba202bc06984fb15a23b6c2688ef11c02019c35581a5082a1b540d88e9f0c9220b4418837b00c63e3407c8ded05f2193c3e48897023e117409c8efb0b6a3a240d58417107210a416e810c80e3241c3e484810c9e01c45a88b270fb501c6744807100fa113417a400396a62d44003830d16be026404b8b5516b60cb427d85750efa037c20881bf15a200945ac88ad000602ec0a58ab30fa9000e18680df065a2d7c5ac88ad0a7a201c40287ad000614841e8823f15661f5203ecb5f0132134477880651db6380404b85991b0e145c0e48843117612043278dd50f2603c416a80ef0386105c744844d1df601c42e682dd0752170416982ef164e3c72038ce890a0e375470082cd19d5019e4a5894d07fa0232001cb551416281c18a869f000619342e181d90c36109c0538536804b2d545a98b5f16b222b406880d503d61d1c3a186a70f960c3456d8ae100de13fc0a582fd01760f441488a05141205743918630802715d45ad802b16a60cb427d843d164e00940098017099900fe5ac890309e500ae5ad832d09f615d421e806501322d7c5ac88ad0c96026c09d83a3074200ac3fc89030c2a013419888151026205c2a48a07099a20ea015c09b07420e8c5ad832d09f615d421e84cd0136019c1e68f1d078a086c5ad8b510aea2d645af802b046600fc0268e01012e361c6e0852d1d120d4440383a1074604ec0fd864b1efa0cb427d877d00ca3b6c04c84d11de222b46ea800716aa35cc283822b0976129c30e88bb0d62070c3d6862d11ce3a7c4a587b319d61aac1b98357078e0a94483864f0f9200e43b2847b082e0ea42e082d305de173414e883919fe01c4557856905fa0dc4195806f02fa1a9c487407196be192c4a586ab02221d0c18a88fd0502243c1e085530ad6020418d406796b6026c2ba8b5916be025c01483a1074604ec196877d013201c45058a0700ce15d45ad832d09f610f4266406796aa1a7c55981ac809b10f42ba809e807f00a41fe8217009900ae04d813b16be07ec5ac864b16b615d421e877d01322d4419880a5015a0ff410d802b1576027c0038b5100060444183828d05d6239c0ac877b0a862d5403380210a02063c1fb402b814a2d7c392819d16b2192c198873d013604ec5ad84fb087a026419688ad000e2d4418a840b0782030436f82fd047e00ac010807d0d9e0a340ec85190a3e00fa056c32d16a22c9c03640a596be1c940ce873d16b2026c014813b03f6192c5ad832d09f615d421e877d0132025c4568b51015a026c5ad843d0aea2aec04f8b5f013213447788e0116b63a7c0328edb1b82375404b8cff039218746c380070f26129c45d8b5107fa3a243d983730c9e09cc07481c3013604ec10a8f1d0eca105c1ff821b0aea2d64014832d0f361c940ce864b06621cf40fd84fb087a22b406c80a51d12380406783070222241c17586610a860d64193869300920432052c3150782030417e823f005601f401986cf03b2029428c851f014e097442340d996be1cf45ac864b0d16148420584f111ce17da056c0710e260c5402185f70d76189431c85d903221c642a283130a3e0134090409f95a62b441d5879916a9026e5af81fb16b2192c5ad832d0aea1df404c8097115a2d443f88043013615d411985c88137026c5ad8b51164e036204dc16906120a2c2058215038206340c885d90d76189431c80e706260c7c4a3406581322d6c1968b5f16b222b42ba8b51072e05dc5a9864b0fe205a403285d901360e5c2ba8563075d026e0fd8309081608cc1b240998aea2d741cb80990ac60eba04ccb5b16ba05dc5a98b5f03f615d45ac832d0c960e5c5a887f100ca17640b483f90a8e02b41d8836504661cf41e985210e62040204bcb5b065a2d7c5ac857516a2025c0dc8b5a812f2d741cb817716a6192c3f880650f6a025c1ce8364812f15d421e848a80cb22b45a8845b013a18d2013cdc11baa2d6470082d0800f2d7c5ad8543000d008e5ab88b3024e0a3a003c0070866027c011402596a20ccc06c4023800e10cc0768b570efa2c9c5a8832d000a) (ReplayFast.packedGroup 6 0x157c42188bb0f6622f4327801b08f621ac3498015050900ee28e840b05fa1f3c3c18586805b1d545af8649018a22b44798ac916a60f3c1cd877b0716293438984370d9a022427c81bd05720ffc12584eb00fe097418a81db0c0a219427484e1000a05b402f80c0804f2d541918b5f001215745ac864903be03145ad8b51164e22b40b5809d124a24a43aa851f005a2d6c5a88003164e239476d8ef106462d7c2688e011d1200242ae8dd50b1a03c41a88d7504aa1c2c42188bb0d62070c74f87b316aa05ac3cd85550ab23df478e8011082201b415c83ff007e087c24f829b06e60e0c327801b08f621ac3498027067900b65a9839b0ef600840de8670804b2d44001877d159224b45938b5b16b222b455f816b013a24a4492846d02a607843a481fb16aa0fc45a9860b058d008e494892502d618ac2f084be803f000c004855d16b2158c3be8b5f064626bc00e802516b62d441918b27001215745ac88ad02762d7c4d7892d003a112400f832903ba04ec011402588da20141db402380122f6c01e401f897e02741c584110c5216b200ecb5f125a04ec004855d16b22d6c5938b510c961a0c5ad800902762f6c194832f125a00f200dc003164e3c741ac82e88013000c19180091616380401288bb1d12008c01583510d6210b41ac8e9f0f662d7c2688ef111e63df45938f1d16a2178c2a18b591baa240c29588ad09b61fe41888247070a0074496801a803b3b6c45e864f0eca105c03b83a908f621ac349803b0cc224b428380cb093e09d401483151ae604ec0ab80450a990026004892d003500260018e01004a22ec744802300560d44358842d0a8614ac11985e316b222b41ac8e9f06462d7c2688ef111e63df45ad8b271e3a00445a88edb038600745ad8e01085a150c2958235046e19a42f18dd516b237045938b510076141c0048003085a150c295803b0b1a08d411b8b5b00222d4425d805b126a007c32b8ceb16b62c9c5a880b10ffe33fc496808e8013187433087f31bd608f41208ceb125a00a43cd8047085a000c0088b5b00b614242a1852b1bd6090411e8235046e19a42f18b59164e2d4413a80290f360e8402b802d03e607d41ff83c509ee00242e940479b0e0d5c13d80ff0e1e0a2200ec69309b2193c3b2841700ee0ea423d886b1d663ad40a285b7119616144d084211416190c0c48487033a160400e813110b22184589847507c500ae10382391b8100a607b802904e900565a8829b19d634045ad841101be1b2419188f3159238041a5833708fa361c284806b002a182c0c380b9071e37540ef80a10c3a054c33089290d421674225837506a9009e305838e804b008c5ad8b51004a00c419d84c2804b3704131833b0ffe182c0c3831d085a24b413a40238b1a146c07086631b0d006e5ad8b2716a20e5c09a88e503de09d2009c6790cee054a005cdd51b82154402740078cc20032001c5e300062d5c0038b51087a2d6c00c82e6800f15d45a88b5d072e001c5938102800f2d741cb8b51000e0b8c44b400796ba2d6c1968b27035d000e5ac857516be000c00382330bf5001e001843d0aea158c13a83a107462d6c19684fb099a008c5a88b59164e3c74456801316be2d6c04b80990006002c74f85751b0e3704139877d1efa2c3c58980651db613447788dd5000e38045aa8d730a0e08ac1e3879f094e221c28680e9117603e40e1864f0eca105c00d8e89007211ec1d485c105e20bbc2e68025163e2acc6c383f106be1b7443e8666804b35cc6e08dd51c022d4c67f8ceb009e0d8c41c859d02ca0a9413b401b96be02645ac8b5b0006158c5aa802316a22c9c2ba843d04ea00a4196813b09f60ff409e813909ca16c405e8bb902ae2d4c02386770dde006c012816316a10096246846f05fa10a4064815280472d64456801316be2d445938003087a15d42b1827500522d6c196877d161e2c4c5fb809715662c7c2b8802516aa0d6c01183fd02721394049815716a61454023854e80472d645af8b5b01320194001800b115a004c2c0843d065a2aac55d80970aea1df4559867316262c7c2b883f100de04140128b551b0e009c3e888810f1a05d4593856304ea00a409d8dc1161e3b6c30c83e105f6008c17e8366804b10f42ba856304ea0e841d184fb065a1332009c003087a15d42b1827507420e8c5ad832d09f613345ad8b5f16b2000c21e85750ac6002c13a8097013238044178ded1baa37046c3832d00ca3b6c3be813b00521d1c419819d0d9e0bf45a88b27004e008c77884d11d3e09cc3b588bb0a5a0b542d181c3009a1fac5898877163e01841dc80131b0e009c744869309a238046e082731baa1dac45d8edb01f2193c7be8359092a243c4358efb0b6a105c2de802500aa2c9c78e402587520bc45938f1d05de0d5c3ef402396be13447788d870a5a38041398dd50ed622ec16a85a303863a7c07c864f1e3a1d9420b8b5516b23df45878b13115a2d444408b1f110a0d5c3e4811f08f60ea42e082f105de173443e88391d120ff427280930f4e0ee2005ce011baa025c6c38b5909b6002c0118b51164e15d45ad832d097e00a435e8e8906a2026415c83e516be000c02683a1074604ec78e89030ff210f427d877d1efa158c0328edb09a23bc4456803f1eda0d642668b551ae6166c283860104560f1c10282ed09762fcc0c288ed11ce)))) (q (q (ReplayFast.packedGroup 6 0x1b240038e9f001215746ea832316be13447788f7d1d123c740088e011b8200540ee892901ae177c3b68ceb1a02157c15c83390b1a1c2c42180e90c3a0ca428f8519063a22ec0e187b306e6193c00d847b0702060c0c083f50d26047c13e886a802b007c0038003001215745ac85630efa2d7c19180230eaa005400e85aa802b00242ae8b590eaa37041918ac911e62d4406f8b5b0822009459388e91db63a7c4568dd50ac62d7c2688ef11efa3a2478e8e01005a00242ae8b590eaa2c9c5ad841116a2037c456856316be0c8c4798ac900761b7413485f50bf209c41bb84a30cfe189c3248141062a0f4413781a502ca0af400a8266807700242ae8b590eaa22b42b1877d16be2c9c1918b1f164200ec4798ac90dc617bc2fa850f06ee298c2e28a3b038a252c4a089250eaa099c3c888808077102c3258269113a2d64456877d16be0c8c3aa888108161924185815302ea10ba016cb551ae6141c0a9858d19d6192407082550282102c42180e90dc622ec0e1891f0bb60afc01c802788f6006a012c19b01fa05ac15c40238192031c0cf401f800e3a7c00180090aba2d644568dd50ac61df41918b5f09a23bc45648f7d1d122d6c5938f1d002238045a88b5319fe192c0fd85df0bb21e4c184819f01e2031c403839b0cee0bfc21b8b1f16420d44145873d19d637041be87b50f46232c0ed86d3149a0c546c38d9d0b4e1aac68b83c105960094045824303521ecc01a81d30ace3b6c19040079d3e00242ae8dd517b6158c1918b5f09a23bc47be8e8916b62c9c78e8e0116a2007c0118a7114e6009c3d681d719d624b458f8b210b1a03c41a8803b1c023a2400180090aba37541918023004e163407883510efa29c45908b1f125a29cc0eb87ad003e3a7c5ac88ad0ac62d7c2688ef111e62b247be8b5b164e3c740088b5101be10444748edb005a00c426d87f9036e055430682f31b0e0cec2c388cb0f2a28ec3f388430146169c45d81db03861ecc38388bd06b6193c6ba801b093e001a016c003164e2d6c2088b510efa008c5388027125a23a406f832314e6075c3d6801f001215745ac88ad17b62d7c479802d0ef614040f4813716aa014c14d8419036a1534231831480772d4c67f81a10ef614040f4838b16aa35d402982550e16210c45d86b10f6600ec5aa80030aba2d645af8b530c9622b427c8bdb0ac61df45ad8b2700220c8c5a8803116161fe401f860d07ce2084475858700ea07fc05e84c7101e0ca42a4817110ea01cc336403b9b82187424b869303a600d476d83730c9e006c23d886b023e06d428282250f9100d65ad8b2716a20fe41cb86e50db500b6675858d1b8203845938b5b08222d4449688e91db61b2474f80090aba37545ed877d06462d7c2688ef11efa3a2478e8e011a02157c42180e90c3a22ec0e187b306e6193c00d847b005a000c1918b271e3a3df44968b5b08222d444748edb1de22d7c2688e0119d616346e080e10abe03a40e180090aba375430e8e9f1d12210c45d87b306e6193c00d847b1a021b240ee85631592004443f80db10ee1db40b783a10a3e146418e834d07ea1d34465886b0d260e040c0402d8bd62d546ba81b50805009e496832316be00242ae8b5919d616342b18807115a19240a0857d0046007c74f8dd50efa23cc5648b5b164e38045a8802706462d7c004855d16b233ac2b18807115a19240a0857d004629cc538801f1592141c58f8ab7164200b4004855d16b2201c4568b1f0ac62d7c32481410afa077c19188f315922d6c5938b5101be1044474812d148a0ce451d82b90a3e14640a68669002a0e6c3bd85d7086e1b3404481bd13a21a142d0844b00fe1b0c15d8125066900b65a98cff03420e6c3bd8a4d0716370421b86cd09f2053401287910c32068c30f402796aa35d412a870b108622ec01386c901be10444748edb005a19dc680891f006a00c458585870146048a01ac3e91c023a242c680f106a21ac4778832316be13440e187b31efa2d6c5938f1d1b820dbc0c0858f0c9e1a4c00d804908f61674455402d96b2201c4568b5f0c9205042be877d1592185c4408513163e2c8455b82a302ea10bc099812d11360f442908a4514760ecc24e85a10fda068c2e2402786462d7c3248807016629cc5388ac916a60e6c3bd85d7163e2adc27c8881026605e421783d11136227c1d9857b0fda033c13381a2804b3a7c7008e89001215746ea858d01e20d442d380e106462d7c2688ef11efa2d6c5938f1d16a235cc3ff849f1086125c45d87f70d26074c43d864f074a0c1400d4015964e2d6c2088b5111d23b6c778832316be134474f8e011d1200242ae8dd516b233ac2c680f106a2169c0e186c90a0e201c2b188ad0c9205047be8f1d0abe1c2c42188bb0f6622f4327801b08f621ac34985db1ae600540758dc08047007c00180090aba2d6445685550ac61df45af8ac916b62c9c1918b51157e24b458f8b2102d62494494809d0f361d544728025018a19242be81410046147c28c8027005a104415c803505460a6c0108061016d00d601d800306462d7c004855d16b233ac2c68b5102d62d6c593806d007e370407083ff0d92249449487551c023a246ea80f106a2158c45686490afa3b6c74f855909a23bc47be8f1d00220e0c2d381c3007a1924062877b149a1b340de84eb0526219401a403d9a02) (q (ReplayFast.packedGroup 6 0x647788b5f09a23b6c700820b0f261c2c6e08263117603e43278693049a0d4435881c31efa044a004c92d03ba2d6c2848b2706462d4418e86db0c520e2c20880e701c600a432d85ff16a60a7c33a856310e20be439e806f025e10541004007864623cc5648b5b16a2008405a80b3018600341cb801d001200845af8007002a003456d8ae10646007c5208a3b125a0e5c5a883f90aba2d645ad8b270c42037c5a980bd03fe2f243298034803f00540068397004224a405980b5000e2b84004855d16b222b419188f315922d6c5938b51108a252c06d80d70aee1d143d78b1f006a2d4c10e81fe803b2d54209862d16a6037c20881ba802b0034119892d06c9003601080b319d6163406180b5000e2b6c5708e9f001215746ea8b5906462d7c2688ef11d1238045a88edb002a290451d822f003e1fe40068dc10c5a03845a9855f0ed6037c07488bb03861ecc496801c803f000c0038adb001215745ac8ae1064600545208a3b045e3b6c7008e891baa0084675858d01e20d4474f88ad0ac62d7c2688ef11efa2c9c78e8b51003e1c2c42188bb0f66168c0e18025117a193c3b28417004e1984349886b08f60d641d48076804f15746ea8b590ac6000c0088b510c3a370401883e702aa194c6c3879503fe1004258402580060c8c51d8a410aba2d645ad80111196053446340159db6380474480090aba3754010858d01e20d44494800715b62b845ac88ad0ac60c8c5af84d11de223cc5648f7d164e3c741c9894b022235d412a870b108622ec2d181c3002a00342bb853d0afa2c7c3db87a5043a0f84054833d02c236746e0864f110e0e7c00d400d9db63bc4001832316be13447008e89001215746ea858d01e20d446ba82550e16210c45d85a303863a7c3d98b5516b215542ac8bdb1efa2d6c5938f1d00222d4411987f91b8218741b9864f0eca105c1ac80ff0a86062c03b82e704be0ea419e800c802b3bc4001832316be13447008e89001215746ea8ceb0b1a03c41a88d7504aa1c2c42188bb0b46070c74f87b316aa2d6445685631efa2d6c5938f1d00222d44321864b04f2232c5a98d01123e22f4364864f0eca105c03b83a908f600543fc860d01d5008674f8003001215746ea8b5906462d7c2688ef11d122d6c0088e0116a224b401082330ff237041b28edb004a190c325882511962d4c6808ded01be1e4c12880e106a21dac2d388bb03861ecc00e8cea804b0084004855d16b21fe43aa80011b82001c6ea85631d122d6c7008b510b1a03c40708351004a1edc14880270c3a1ffc3058258804f24b40108233000600242ae8b590ff20d9476d8755163e2d7c19188050612201c21488f705fa1eb40038adb15c2142c74f8dd517b6134477888f315923df47448b5b164e3c740088e0116a21fa445d87b30b460dcc0e1864f003611ec2a181b5004e161443586930cc237ac265822f0e5e219423a892e804b000c004855d16b200843fc8dc10b1a0384496823306ca3b6c3aa8b1f16be0c8c4028309100e10a447b82fd0f5a001c570850b1d3e37545ed84d11de23df47448b5b164e3c740088e0116a20cec084861d01d222ec0e187b306e6193c00d847b0a860094349886b0b0a009e0c4807b07e900966ea8dc1067618745ac8661067a083c30d872e804324b4001800715b62b8474f80090aba2d644568dd50ac63bc45af832311e62b247448b5b002238045a88b1f156233ac2c680f106a2007c010870b108600c426d860d07ce22ec46587b30b460b0c01281ff043a194c51d894a804b3bc47be8e8916b62c9c78e83231c022d445a98d010d921044474856f1db6198434982bf10d6009a010cb5116be00242b1855d000e0c8c5ac8ab119d6007c2c68aad163e24b474f84d11de23a247008dc101c2210c07488bb0f660094324853d0f6e361c01680090ac615745af8b590c9214f40ce88ad0afa050419189af000e2b6c570850b0efa23cc5648b510cee175c0de8881004204cc0ba852107a2293417e8b6d0ab6121454f88651526063c087402d96a6340420086c901be06040e9801c804b3a7c7448e01000600242ae8dc116a20c8c5ac88ad000e33ac2c680e116be158c00f884311761ecc0748dd50c3a2c7c4968adb15c213447788f7d164e3c7401280e701ca037c5a981fb0e7a1c940ff830903ae10a43db87a508a2000447b8d871b3a293433d825b04a609ec0a6822f1db61f240e984bc804b2d6c4968b51164e239476d8e011d1200242ae8dd5064633ac2c680f106a23a7c5af84d11de21ecc01285a3038500965ad892d16a22c9c4728edb1b82001c5588b1f15b62b842858e9f001215745ac88ad1baa158c1918b5f09a23bc47be8e891e3a380400e864b03f61cf4392826d03fe0c24214812d0f6e0bf451d8339067612140a6822f0a3e146430e8081117a198432786930092006a00fc33b0abe1edc392401d96b62d4459388e51db6370474f80090aba37545ed832316be13447788f7d1d123c747008b531a02157c36484110c3a0dcc327801b08f6188c1d08381002b370422b81810d26150408f4007925a001c00180090aba2d6445685630efa2d7c19188f315922d6c5938b51003e037c20888e9004a005458587f90c1a0f9c1ca812303b6067c3d6870701ae03d43b6860f11d62c8433e401580062c9c5ad801f08222d444748edb01be) (ReplayFast.packedGroup 6 0x2d6c6c385091b122d44000831900062c9c5af87db16a6178c5ac864b085a0ff431083a107460c8c11487130022282c00a83ef032e07cc02b4005800600c45ab877d164e2d6c5a880010fb62d4c18c83fd085a00144968b5f001202f400b8ad1111200341ca873b022e1494273800e801b00045ad8b5107fa000c593892d00121fe400b88890cb616c41918b5f09a2001476d8ef101e638043ed8cff0062361c28b81c9098622ec2d181c31d3e136c7be8f1d1eda0e4403c8765001a03e433085e3003237542b240198002139c07f842d16a20ff42a1829b031608ec26b846e802f000c1918b5b00020c645af84d1000a3b6c77880f31c022c9c5a887db19fe00c46c385170392130c45d83fd125a00245ab80bd0b46070c74f8b53085a3df478e801116aa0144273800f1eda0e4403c8765001a03e408580e7031600bc259400f8ff20c8c1cd803116ae1df40088395061210a40cf82fd0a1600cc24a84590a7500262f18b58800b24b40028b5916b60b042168b2716a200043ed8b5300622d5c459877d11ca19b407380ab07f500161cb8231068100065ad8003164e3c741918e011d123df40008f6d085a3a7c2f18b59001e22bc002803104721fe45ab8d8706a2146c3bb88bb0d621ecc5af87d706220e141c880790eca003445e8edb058224b40044005803637040028d73045603845ad80171db60b044968008800b007400d8dc1000a006476d8cff0f26038400b401d803637045ad8d8704e6005c76d82c1125a002200dc33b003633fc00c8d7304a9006e5ad8509085a2d441058d73010a061c3058669063a075417c86ff01f6195c0588cea80332d6c1a78b50801f10b45ad8b2716a22d4c68080df08221e4c49688e91db6188c1d0801900060c8c000842d125a2d7c2688ef1164e2d4c5a88b5b082223a476d8e011d12178c6ea8d010f2603c41a88b591d3e3db47be8f1d00621fe45ab8d87039222b4481851709860c4445d85a70f66070c00740199b82038400b820b06fe072200bc00306462d7c2688ef10bc6375474f80011eda3df47448b5b164e3c7470084c301d2187445d81c30f660e441b98006801f22f41c88007800e00361cc8b5e800f1d9403c40019d3e0004003892d00132d6c5938b510cf6003c43a400780020b045ad400596b62d44160819880033a2470080070d022d5c0188dc100060c8c5af800d002e098c45d87b301d200245ad85091b1213447788f7d164e3c740088b511db6070c1ac842d0bc6150c6ea861d06e6193c3b2841700ee0ea423d80011d12366c6ce85a50d1e084c1088b55000a01243cb8036800300640c3860b04b20c7400083290baa0be43aa86ff08b2121407d8033056e088c5a9856301be104402e40199d122d546b98039078d005e6c4830e801b178c5ac40098012178c5ac4009800e2d5c0048b5b16a210b417340099c023a24003868906a21a045ab80311b82362400180b319d60c3c13188bb0d6224a406180b516b614241918b5f09a23bc44798ac900222d440048233001a2d4c67f8e9f0f660064061800312522d7c05a80b3001a3a7c0088b5b15920c8c479800716ae14245a9801705be33fc00482330b7618647008e890d120d4434080311b823624675830f04c622ec35881dd09a23bc45938f1d03d624b41b28edb0386006c5af864b078e11f46b98d1704b6061c36986c5063a10b406e401b8a1a1a4c15f80cc8033161415382c305ee195c221847d0a5e1a4c43d864f125a000c5938f1d1d121a4c0038b5700622d6c1b280cc801b00241198323159224a42dd861911e6104c5a886a1000e02cc3c381dd018602d45ab8b5b0a122d7c06f8411001a192c3bd813705be1b8c00c81eb03262d7c5ad8323125a06ec11483a300b217a400a81da8033000c0088b5b15920c8c479800716ae14240048233001a005c7008681006237046c480b3061e098c45d8e890b7602d449480c31d3e1ecc16f86e316be192c03584110c322d44350868906a21ac42688ef11efa2c9c78e858506ea0a9c16185cb05fa0bdc02181d9106e209c0258dd51bda35cc16883c70d26221c43d87c90c9e20e4233847b125a006a00bc0b3016a24a406185a504260bdc153400d96a224a419186a1125a38045a886c9000633ac0038d8908022d5c0188d010302037c744868906a21a046e0830f04c622ec35881dd06462d7c2688ef11efa2d6c5938f1d00220d943108edb07460c740e184d90bd2061c3278d73003100260018323159224a42dd861911e6104c5a886a11c023a24003868906a21a045ab80311b823624675830f04c622ec35881dd16be13447788f7d16b62c9c78e8011125a002400b8445030e155c6b98edb03860034364801d00060c8c5ad8b5f16a224a4350892d001a037c1148e011d12001c34483510d022d5c0188dc11b1202cc187826311761ac477884d111e62b2420985bb0c32002422281dd002e155c76d81c3030e35cc1e38197018602d42848b271e3a004416f8e9f0dc61ecc00a88cb017e22f4286864f0d26033200ecd01050a13643278019803611ec2268455075a13f410940158d160dac320400d800e36240018ceb16ae2d7c5a8892906461a844798ac9082616ec30c8009030e35cc1e38031088a077449680170aae0c3c6e08e8916b62c9c78e80111c0233fc74f800d0a1a0c94142400d96ba))) (q (ReplayFast.packedGroup 4 0x384700801304c622ec0058003164e2d6c5a8800107fa1884009832306322d7c11487db16a61c4c0028dc119fe380419b800d19d62d6c0018b2716a200041fe8621001e2d546b987db000a3704700801319fe004414286ad017e143400488be801b04a4028829b04fe00345af8b530c962d5c0b4877d1b0e33fc19185070c5e143401187e1163e2c8456d8ceb08fa021c2cf825b0f8a06cc2ad8a9d03f1003608a8cea80173a7c0018f7d164e2d6c5a8800107fa18841d085b106460c645af82290fb62d4c38984d11de23b6c67f8793000a3704070802b070e3c74700822701de070c25e880d085a178c2a181cb16b23754004800b00a2139c14d818b001a09fc5ab8ceb0dde058c23982e5002a18bc3f082a5120e1d6200acceb000a178c6ea8dc100062c9c5ad8b5100021f6c67f80111c0235d40418225062d002e00285e3164e2d6c5a880010fb63804005400f87420e8c5ad800f16a1004e1d083a3164e2d6c5a880010fb633fc0e4820b1ae6003e0c38698801733ac005400d96b60de45a840098006178c5ac842d16a200044068b2716b60ff431083a106460c645af82290fb62d4c3898d891b0e1794004800d0a122d4c5ac864b02d21eec3da802300d218bc00985630b16046c1b489350ca9003614f80130fc221dc1bc84228013) (q (ReplayFast.packedGroup 2 0x2d62001cedb001233ac00280191ae63df4001400596a200041fe8b5b164e15cc2d840039d3e00142f18dd51eda000c1918b5f09a23bc45938b5b16a200043ed8cff0f2637040708b531e3a3804105826301d2187445d81c3092e0e4407c8006801324b45ad8b5100022c9c1fe87db0c4233fc3c980051b82) (ReplayFast.packedGroup 1 0x1cfc4968b2716b62d440008003072e0ff400286208007000c496800580022d6c5a885e30082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000840000060000800000010000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000840000060000800000010000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840000060000800000010000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 156, 187, 205, 206, 230, 235, 251] 0x8000840000060000800000010000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
